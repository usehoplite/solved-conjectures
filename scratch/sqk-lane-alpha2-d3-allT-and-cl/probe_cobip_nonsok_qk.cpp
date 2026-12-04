#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>

using namespace std;

// Explicitly construct co-bipartite digraphs with a non-S_ok QK {u, v} (u in T cap K1, v in T cap K2)!
// Plant u = 0 in K1, v = k1 in K2, with u non-adjacent to v!
// Make M(u) = {k1, k1+1, k1+2} (C3 in K2), M(v) = {0, 1, 2} (C3 in K1)!
// For u in T: need 3 blockers b0,b1,b2 in B(u) (put them in K1: {3,4,5}) with m_{i-1} -> b_i!
// For {u, v} to be a QK: v must reach B(u)={3,4,5} in <= 2 steps, AND u must reach B(v)={k1+3,k1+4,k1+5} in <= 2 steps!
// Wait: if {u, v} is a QK, then v in M_QK(u)! Can u STILL be in T?!
// YES! Because M(u) = {v, m1, m2} is a C3, and if ONLY v is in M_QK(u) (not m1, m2!), then v misses m2 (in C3: v -> m1 -> m2 -> v),
// so M_QK(u) = {v} does NOT cover m2 => LP on M(u) is 0 < 1/2 => u NOT in S_ok!!
// Symmetrically, M_QK(v) = {u} does NOT cover 2 => v NOT in S_ok!!
// Total vertices: K1 = {0,1,2, 3,4,5} (6), K2 = {6,7,8, 9,10,11} (6) => n = 12!!
int main() {
    mt19937 rng(778899);
    int n = 12, k1 = 6;
    int found_nonsok = 0, found_irred_nonsok = 0, qsok_fails = 0, vsok_fails = 0;
    double min_qsok = 1.0, min_vsok = 1.0;

    for (int rep = 0; rep < 100; ++rep) {
        vector<uint32_t> g(n, 0);
        // K1={0..5}, K2={6..11}.
        // C3 on {0,1,2}: 0->1->2->0; C3 on {6,7,8}: 6->7->8->6.
        // Non-edges: 0-{6,7,8}, 6-{0,1,2}.
        for (int i = 0; i < k1; ++i)
            for (int j = i + 1; j < k1; ++j) {
                if (rng() & 1) g[i] |= (1u << j); else g[j] |= (1u << i);
            }
        for (int i = k1; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                if (rng() & 1) g[i] |= (1u << j); else g[j] |= (1u << i);
            }
        // Force C3s
        g[0] = (g[0] & ~7u) | (1u<<1); g[1] = (g[1] & ~7u) | (1u<<2); g[2] = (g[2] & ~7u) | (1u<<0);
        g[6] = (g[6] & ~(7u<<6)) | (1u<<7); g[7] = (g[7] & ~(7u<<6)) | (1u<<8); g[8] = (g[8] & ~(7u<<6)) | (1u<<6);
        // Cross edges except 0-{6,7,8} and 6-{0,1,2}
        for (int i = 0; i < k1; ++i)
            for (int j = k1; j < n; ++j) {
                if (i == 0 && j >= 6 && j <= 8) continue;
                if (j == 6 && i >= 0 && i <= 2) continue;
                int r = rng() % 3;
                if (r == 1) g[i] |= (1u << j);
                else if (r == 2) g[j] |= (1u << i);
            }
        // Plant blockers: {3,4,5} -> 0, and {9,10,11} -> 6
        for (int b = 3; b <= 5; ++b) { g[0] &= ~(1u<<b); g[b] |= (1u<<0); }
        for (int b = 9; b <= 11; ++b) { g[6] &= ~(1u<<b); g[b] |= (1u<<6); }

        auto eval = [&](const vector<uint32_t>& gr) -> double {
            auto info = analyze_alpha2(n, gr);
            uint32_t full = (1u << n) - 1u;
            vector<uint32_t> n2(n, 0);
            for (int i = 0; i < n; ++i) {
                uint32_t reach = (1u << i) | gr[i], o = gr[i];
                while (o) { int j = __builtin_ctz(o); reach |= gr[j]; o &= o - 1; }
                n2[i] = reach;
            }
            vector<vector<double>> M_qsok;
            int nsqk = 0;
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
                    if ((n2[u] | n2[v]) == full) {
                        if (info.is_sok[u] || info.is_sok[v]) {
                            vector<double> row(n, 0.0);
                            uint32_t cov = (1u << u) | gr[u] | (1u << v) | gr[v];
                            for (int x = 0; x < n; ++x) if ((cov >> x) & 1u) row[x] = 1.0;
                            M_qsok.push_back(move(row));
                        } else nsqk++;
                    }
                }
            }
            auto qlp = solve_minimax_lp(M_qsok, n);
            if (nsqk > 0) {
                found_nonsok++;
                if (info.num_bcov == 0) found_irred_nonsok++;
                if (qlp.val < min_qsok) {
                    min_qsok = qlp.val;
                    auto vlp = solve_vsok_lp(n, gr, info);
                    cout << "[NONSOK_QK NEW MIN] bcov=" << info.num_bcov << " |T|=" << info.num_T
                         << " nsqk=" << nsqk << " qsok=" << fixed << setprecision(6) << qlp.val
                         << " vsok=" << vlp.val << endl;
                }
                if (qlp.val < 0.5 - 1e-7) {
                    qsok_fails++;
                    cout << "!!! Q_SOK COUNTEREXAMPLE FOUND! bcov=" << info.num_bcov << " qsok=" << qlp.val << endl;
                    for (int a = 0; a < n; ++a) {
                        cout << "  " << a << " ->";
                        for (int b = 0; b < n; ++b) if ((gr[a] >> b) & 1u) cout << " " << b;
                        cout << endl;
                    }
                }
            }
            if (info.num_bcov == 0) {
                auto vlp = solve_vsok_lp(n, gr, info);
                if (vlp.val < min_vsok) min_vsok = vlp.val;
                if (vlp.val < 0.5 - 1e-7) vsok_fails++;
            }
            return qlp.val + 0.1 * info.num_bcov - 0.15 * min(nsqk, 2) - 0.03 * info.num_T;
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
    cout << "=== Co-Bipartite Non-S_ok QK Summary ===" << endl;
    cout << "found_nonsok=" << found_nonsok << " found_irred_nonsok=" << found_irred_nonsok
         << " qsok_fails=" << qsok_fails << " vsok_fails=" << vsok_fails << endl;
    cout << "min_qsok=" << fixed << setprecision(8) << min_qsok << " min_vsok=" << min_vsok << endl;
    return 0;
}
