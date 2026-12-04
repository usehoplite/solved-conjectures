#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>

using namespace std;

// Build an explicit B-cov-irred two-sided co-bipartite digraph!
// Take two copies of D7_bip (n=14):
//   Copy 0: u0=0, M0={1,2,3}, B0={4,5,6}. Non-edges: (0, M0) and (m_i, b_i).
//   In Copy 0, K1_0 = {0, 4, 5, 6}, K2_0 = {1, 2, 3}.
//   Copy 1: u1=7, M1={8,9,10}, B1={11,12,13}.
//   Put u1, B1 in K2 (so K2 = {1,2,3, 7,11,12,13}) and M1 in K1 (so K1 = {0,4,5,6, 8,9,10})!!
//   Then EVERY non-edge goes between K1 and K2 -> CO-BIPARTITE (7+7 = 14)!!
//   To keep bcov=0 and u0, u1 BOTH in T, compose with a 3rd copy or orient cross edges!
//   Wait: with 3 copies (n=21) in a cyclic blowup C3[D7_bip]:
//     Copy 0: K1_0={0,4,5,6}, K2_0={1,2,3}
//     Copy 1: K2_1={7,11,12,13}, K1_1={8,9,10}
//     Copy 2: K1_2={14,18,19,20}, K2_2={15,16,17}
//   Then K1 = K1_0 u K1_1 u K1_2 (size 11), K2 = K2_0 u K2_1 u K2_2 (size 10) -> CO-BIPARTITE!!
//   AND u0, u2 in T cap K1, u1 in T cap K2 -> TWO-SIDED T, B-COVERED-IRREDUCIBLE!!
static vector<uint32_t> make_d7_bip() {
    vector<uint32_t> out(7, 0);
    // 0 = u, {1,2,3} = M (C3), {4,5,6} = B (C3)
    out[1]|=(1u<<2); out[2]|=(1u<<3); out[3]|=(1u<<1);
    out[4]|=(1u<<5); out[5]|=(1u<<6); out[6]|=(1u<<4);
    for (int b = 4; b <= 6; ++b) out[b] |= (1u << 0);
    // m_{i-1} -> b_i, b_i -> m_{i+1}, m_i non-adj b_i
    for (int i = 0; i < 3; ++i) {
        out[1 + (i+2)%3] |= (1u << (4+i));
        out[4+i] |= (1u << (1 + (i+1)%3));
    }
    return out;
}

static void eval_cobip(const string& name, int n, int k1_mask, const vector<uint32_t>& g) {
    auto info = analyze_alpha2(n, g);
    int t1 = 0, t2 = 0;
    for (int i = 0; i < n; ++i) if (!info.is_sok[i]) {
        if ((k1_mask >> i) & 1u) t1++; else t2++;
    }
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> n2(n, 0);
    for (int i = 0; i < n; ++i) {
        uint32_t reach = (1u << i) | g[i], o = g[i];
        while (o) { int j = __builtin_ctz(o); reach |= g[j]; o &= o - 1; }
        n2[i] = reach;
    }
    vector<vector<double>> M_qsok, M_full;
    int non_sok_qks = 0;
    for (int u = 0; u < n; ++u) {
        if (info.B[u] == 0) {
            vector<double> row(n, 0.0);
            uint32_t cov = (1u << u) | g[u];
            for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) row[x] = 1.0;
            M_qsok.push_back(row); M_full.push_back(move(row));
        }
        uint32_t mu = info.M[u];
        while (mu) {
            int v = __builtin_ctz(mu); mu &= mu - 1;
            if (v <= u) continue;
            if ((n2[u] | n2[v]) == full) {
                vector<double> row(n, 0.0);
                uint32_t cov = (1u << u) | g[u] | (1u << v) | g[v];
                for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) row[x] = 1.0;
                if (info.is_sok[u] || info.is_sok[v]) M_qsok.push_back(row);
                else non_sok_qks++;
                M_full.push_back(move(row));
            }
        }
    }
    auto qlp = solve_minimax_lp(M_qsok, n);
    auto vlp = solve_vsok_lp(n, g, info);
    cout << name << " (n=" << n << "): bcov=" << info.num_bcov
         << " t1=" << t1 << " t2=" << t2 << " non_sok_qks=" << non_sok_qks
         << " vsok=" << fixed << setprecision(6) << vlp.val
         << " qsok=" << qlp.val << endl;
}

int main() {
    auto d7 = make_d7_bip();
    // 1. C3[D7_bip] (n=21), co-bipartite with two-sided T!
    {
        int n = 21;
        vector<uint32_t> g(n, 0);
        for (int c = 0; c < 3; ++c)
            for (int i = 0; i < 7; ++i) g[7*c + i] |= (d7[i] << (7*c));
        // Cyclic: copy 0 -> copy 1 -> copy 2 -> copy 0
        for (int c = 0; c < 3; ++c) {
            int nxt = (c + 1) % 3;
            for (int i = 0; i < 7; ++i)
                for (int j = 0; j < 7; ++j) g[7*c + i] |= (1u << (7*nxt + j));
        }
        int k1_mask = 0;
        // Copy 0: {0,4,5,6} in K1; Copy 1: {8,9,10} in K1; Copy 2: {14,18,19,20} in K1
        for (int x : {0,4,5,6, 8,9,10, 14,18,19,20}) k1_mask |= (1u << x);
        eval_cobip("C3[D7_bip] two-sided", n, k1_mask, g);
    }

    // 2. Build a 14-vertex two-sided co-bipartite graph (G13_irred-like with M(u) = T5!)
    // Also run SA on n=12, 14, 16 starting from two-sided planted seeds with K1, K2 cliques!
    // Planted n=14: K1={0..6}, K2={7..13}.
    //   0 in T cap K1: M(0)={7,8,9} (C3), B(0)={1,2,3} (C3 in K1), b_i non-adj m_i!
    //   10 in T cap K2: M(10)={4,5,6} (C3 in K1), B(10)={11,12,13} (C3 in K2), b'_i non-adj m'_i!
    //   WAIT: That's ONLY 14 vertices, and EVERY vertex has its own slot!
    mt19937 rng(98765);
    double min_qsok = 1.0, min_vsok = 1.0;
    int twosided_irred = 0, qsok_fails = 0, vsok_fails = 0;

    for (int rep = 0; rep < 80; ++rep) {
        int n = 14, k1 = 7;
        vector<uint32_t> g(n, 0);
        // Copy 0 on {0, 1,2,3 (B0 in K1), 7,8,9 (M0 in K2)}
        int map0[7] = {0, 7, 8, 9, 1, 2, 3};
        int map1[7] = {10, 4, 5, 6, 11, 12, 13};
        vector<uint32_t> ne(n, 0);
        auto place_d7 = [&](int mp[7]) {
            for (int i = 0; i < 7; ++i)
                for (int j = 0; j < 7; ++j) {
                    if ((d7[i] >> j) & 1u) g[mp[i]] |= (1u << mp[j]);
                    if (i != j && !((d7[i] >> j) & 1u) && !((d7[j] >> i) & 1u)) {
                        ne[mp[i]] |= (1u << mp[j]);
                    }
                }
        };
        place_d7(map0);
        place_d7(map1);
        // Orient all other edges randomly (respecting K1={0..6}, K2={7..13} cliques!)
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                if ((ne[i] >> j) & 1u) continue;
                if (((g[i] >> j) & 1u) || ((g[j] >> i) & 1u)) continue;
                bool same = ((i < k1) == (j < k1));
                int r = same ? (1 + rng() % 3) : (rng() % 4);
                if (r == 1) g[j] |= (1u << i);
                else if (r == 2) g[i] |= (1u << j);
                else if (r == 3) { g[i] |= (1u << j); g[j] |= (1u << i); }
            }

        auto eval = [&](const vector<uint32_t>& gr) -> double {
            auto info = analyze_alpha2(n, gr);
            int t1 = 0, t2 = 0;
            for (int i = 0; i < k1; ++i) if (!info.is_sok[i]) t1++;
            for (int i = k1; i < n; ++i) if (!info.is_sok[i]) t2++;
            if (info.num_bcov > 0) return 5.0 + 0.5 * info.num_bcov - 0.2 * (t1 > 0) - 0.2 * (t2 > 0);
            if (t1 == 0 || t2 == 0) return 2.0 - 0.5 * (t1 > 0) - 0.5 * (t2 > 0);
            twosided_irred++;

            uint32_t full = (1u << n) - 1u;
            vector<uint32_t> n2(n, 0);
            for (int i = 0; i < n; ++i) {
                uint32_t reach = (1u << i) | gr[i], o = gr[i];
                while (o) { int j = __builtin_ctz(o); reach |= gr[j]; o &= o - 1; }
                n2[i] = reach;
            }
            vector<vector<double>> M_qsok;
            for (int u = 0; u < n; ++u) {
                if (info.B[u] == 0) {
                    vector<double> row(n, 0.0);
                    uint32_t cov = (1u << u) | gr[u];
                    for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) row[x] = 1.0;
                    M_qsok.push_back(move(row));
                }
                uint32_t mu = info.M[u];
                while (mu) {
                    int v = __builtin_ctz(mu); mu &= mu - 1;
                    if (v <= u) continue;
                    if (!info.is_sok[u] && !info.is_sok[v]) continue;
                    if ((n2[u] | n2[v]) == full) {
                        vector<double> row(n, 0.0);
                        uint32_t cov = (1u << u) | gr[u] | (1u << v) | gr[v];
                        for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) row[x] = 1.0;
                        M_qsok.push_back(move(row));
                    }
                }
            }
            auto qlp = solve_minimax_lp(M_qsok, n);
            auto vlp = solve_vsok_lp(n, gr, info);
            if (qlp.val < min_qsok) {
                min_qsok = qlp.val;
                cout << "[2SIDED Q_Sok MIN] t1=" << t1 << " t2=" << t2
                     << " qsok=" << fixed << setprecision(6) << qlp.val
                     << " vsok=" << vlp.val << endl;
            }
            if (vlp.val < min_vsok) {
                min_vsok = vlp.val;
                cout << "[2SIDED V_Sok MIN] t1=" << t1 << " t2=" << t2
                     << " vsok=" << fixed << setprecision(6) << vlp.val
                     << " qsok=" << qlp.val << endl;
            }
            if (qlp.val < 0.5 - 1e-7) qsok_fails++;
            if (vlp.val < 0.5 - 1e-7) vsok_fails++;
            return (rep % 2 == 0) ? qlp.val : vlp.val;
        };

        double cs = eval(g);
        for (int st = 0; st < 600; ++st) {
            int i = rng() % n, j = rng() % n;
            if (i == j) continue;
            if (i > j) swap(i, j);
            bool same = ((i < k1) == (j < k1));
            uint32_t oi = g[i], oj = g[j];
            int ns = same ? (1 + rng() % 3) : (rng() % 4);
            g[i] = (g[i] & ~(1u << j)) | (((ns >> 1) & 1u) << j);
            g[j] = (g[j] & ~(1u << i)) | ((ns & 1u) << i);
            double nsv = eval(g);
            double temp = 0.04 * pow(0.02, (double)st / 600.0);
            if (nsv <= cs || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cs - nsv) / temp)) {
                cs = nsv;
            } else { g[i] = oi; g[j] = oj; }
        }
    }
    cout << "=== Explicit Two-Sided Co-Bipartite Summary ===" << endl;
    cout << "twosided_irred=" << twosided_irred << " qsok_fails=" << qsok_fails << " vsok_fails=" << vsok_fails << endl;
    cout << "min_qsok=" << fixed << setprecision(8) << min_qsok << " min_vsok=" << min_vsok << endl;
    return 0;
}
