#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>

using namespace std;

static bool is_valid_d3_alpha2(int n, const vector<uint32_t>& out) {
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> M(n, 0);
    for (int i = 0; i < n; ++i) {
        uint32_t adj = (1u << i) | out[i];
        for (int j = 0; j < n; ++j) if ((out[j] >> i) & 1u) adj |= (1u << j);
        M[i] = full ^ adj;
        if (__builtin_popcount(M[i]) > 3) return false;
    }
    for (int i = 0; i < n; ++i) {
        uint32_t mi = M[i];
        while (mi) {
            int j = __builtin_ctz(mi);
            mi &= mi - 1;
            if (j <= i) continue;
            if (M[i] & M[j]) return false;
        }
    }
    return true;
}

// Build 16-vertex 2-layer B(u0) <= T graph:
// 0 = u0
// 1,2,3 = M(u0) (C3: 1->2->3->1)
// 4,5,6 = B(u0) (C3: 4->5->6->4), with m_{i-1} -> b_i, b_i -> m_{i+1}, b_i non-adj m_i
// For each b_i (i=0,1,2): M(b_i) = {m_i, p_i, q_i} (C3: m_i -> p_i -> q_i -> m_i)
//   p_0=7, q_0=8; p_1=9, q_1=10; p_2=11, q_2=12.
// Blockers of b_i: C = {13, 14, 15} (C3: 13->14->15->13).
// For each b_i: c_0=13 has q_i -> 13, 13 -> p_i, 13 non-adj m_i? Wait: deg_bar(m_i) already 2 ({0, b_i}), so 13 can be non-adj m_i!
// Wait: if 13 is non-adj to m_0, m_1, m_2, then deg_bar(13) = 3!
// For c_1=14: m_i -> 14, 14 -> q_i, 14 non-adj p_i (deg_bar(14) = 3)!
// For c_2=15: p_i -> 15, 15 -> m_i, 15 non-adj q_i (deg_bar(15) = 3)!
// Check triangle-free in D_bar:
//   non-edges: (0, m_i), (b_i, m_i), (b_i, p_i), (b_i, q_i), (13, m_i), (14, p_i), (15, q_i).
//   Every non-edge goes between {0, b_0, b_1, b_2, 13, 14, 15} and {m_i, p_i, q_i} -> BIPARTITE -> TRIANGLE-FREE!!
//   Check max deg in D_bar:
//     0: 3 (m0,m1,m2)
//     b_i: 3 (m_i,p_i,q_i)
//     13,14,15: 3 each
//     m_i: 3 (0, b_i, 13)
//     p_i: 2 (b_i, 14)
//     q_i: 2 (b_i, 15)
//   EVERY DEGREE <= 3!!
static vector<uint32_t> make_2layer_16() {
    int n = 16;
    vector<uint32_t> out(n, 0);
    auto set_arc = [&](int u, int v) { out[u] |= (1u << v); };
    // Non-edge mask
    vector<uint32_t> ne(n, 0);
    auto add_ne = [&](int u, int v) { ne[u] |= (1u << v); ne[v] |= (1u << u); };
    for (int i = 0; i < 3; ++i) {
        int mi = 1 + i, bi = 4 + i, pi = 7 + 2*i, qi = 8 + 2*i;
        add_ne(0, mi);
        add_ne(bi, mi); add_ne(bi, pi); add_ne(bi, qi);
        add_ne(13, mi); add_ne(14, pi); add_ne(15, qi);
    }
    // C3 on M(u0)={1,2,3}
    set_arc(1,2); set_arc(2,3); set_arc(3,1);
    // C3 on B(u0)={4,5,6}
    set_arc(4,5); set_arc(5,6); set_arc(6,4);
    // C3 on C={13,14,15}
    set_arc(13,14); set_arc(14,15); set_arc(15,13);
    // C3 on M(b_i) = {m_i, p_i, q_i}
    for (int i = 0; i < 3; ++i) {
        int mi = 1 + i, pi = 7 + 2*i, qi = 8 + 2*i;
        set_arc(mi, pi); set_arc(pi, qi); set_arc(qi, mi);
    }
    // B(u0) -> 0, C -> B(u0), C -> 0
    for (int i = 0; i < 3; ++i) {
        set_arc(4+i, 0);
        set_arc(13+i, 0);
        for (int j = 0; j < 3; ++j) set_arc(13+i, 4+j);
    }
    // M(u0) <-> B(u0): m_{i-1} -> b_i, b_i -> m_{i+1}
    for (int i = 0; i < 3; ++i) {
        set_arc(1 + (i+2)%3, 4+i);
        set_arc(4+i, 1 + (i+1)%3);
    }
    // M(b_i) <-> C:
    //   13: q_i -> 13, 13 -> p_i (non-adj m_i)
    //   14: m_i -> 14, 14 -> q_i (non-adj p_i)
    //   15: p_i -> 15, 15 -> m_i (non-adj q_i)
    for (int i = 0; i < 3; ++i) {
        int mi = 1 + i, pi = 7 + 2*i, qi = 8 + 2*i;
        set_arc(qi, 13); set_arc(13, pi);
        set_arc(mi, 14); set_arc(14, qi);
        set_arc(pi, 15); set_arc(15, mi);
    }
    // Remaining pairs:
    // 0 -> {p_i, q_i} (so N^+(0) = {p_i, q_i}!), and b_j (j!=i) -> {p_i, q_i} (so no vertex in N^+(0) beats B(u0)!)
    // Also C must beat nothing in N^+(b_j) that breaks C in B(b_j):
    // Since b_j -> {p_i, q_i} for j!=i, we need {p_i, q_i} NOT to beat C?
    // Wait: q_i -> 13 and p_i -> 15! So if b_j -> q_i, then b_j -> q_i -> 13!
    // Instead, make {p_i, q_i} -> 0 (wait: then 0 has N^+(0) = empty, still fine!) AND {p_i, q_i} -> b_j?
    // Let's test! If {p_i, q_i} -> 0 AND {p_i, q_i} -> b_j (j!=i), then N^+(b_j) does NOT contain {p_i, q_i}!
    for (int i = 0; i < 3; ++i) {
        int pi = 7 + 2*i, qi = 8 + 2*i;
        set_arc(pi, 0); set_arc(qi, 0);
        for (int j = 0; j < 3; ++j) if (j != i) {
            set_arc(pi, 4+j); set_arc(qi, 4+j);
        }
    }
    // Orient remaining edges among {p_i, q_i, m_j} arbitrarily (lower index -> higher)
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            if ((ne[i] >> j) & 1u) continue;
            if (((out[i] >> j) & 1u) || ((out[j] >> i) & 1u)) continue;
            set_arc(i, j);
        }
    return out;
}

int main() {
    auto g = make_2layer_16();
    int n = (int)g.size();
    auto info = analyze_alpha2(n, g);
    auto lp = solve_vsok_lp(n, g, info);
    cout << "2-layer n=16: valid_d3=" << is_valid_d3_alpha2(n, g)
         << " bcov=" << info.num_bcov << " |T|=" << info.num_T
         << " vsok_lp=" << fixed << setprecision(6) << lp.val << endl;
    uint32_t Tmask = 0;
    cout << "  T = {";
    for (int i = 0; i < n; ++i) if (!info.is_sok[i]) { cout << i << " "; Tmask |= (1u << i); }
    cout << "}" << endl;
    cout << "  bcov = {";
    for (int i = 0; i < n; ++i) if (info.is_bcov[i]) cout << i << " ";
    cout << "}" << endl;
    for (int u = 0; u < n; ++u) if (!info.is_sok[u]) {
        cout << "  u=" << u << " B(u)={";
        for (int b = 0; b < n; ++b) if ((info.B[u] >> b) & 1u) cout << b << " ";
        cout << "} all_in_T=" << ((info.B[u] & Tmask) == info.B[u]) << endl;
    }

    // Run SA from this 2-layer n=16 graph (and also with 1..3 extra vertices!)
    mt19937 rng(314159);
    double best_lp = 1.0;
    int cnt_B_in_T = 0, cnt_irred_Tge4 = 0;
    for (int rep = 0; rep < 60; ++rep) {
        vector<uint32_t> cur = g;
        auto eval = [&](const vector<uint32_t>& gr, Alpha2Info& inf, double& lpv) -> double {
            inf = analyze_alpha2(n, gr);
            if (inf.num_bcov > 0) { lpv = 1.0; return 5.0 + inf.num_bcov; }
            auto r = solve_vsok_lp(n, gr, inf);
            lpv = r.val;
            if (inf.num_T >= 4) cnt_irred_Tge4++;
            uint32_t tm = 0;
            for (int u = 0; u < n; ++u) if (!inf.is_sok[u]) tm |= (1u << u);
            bool has_bit = false;
            for (int u = 0; u < n; ++u) if (!inf.is_sok[u]) {
                if ((inf.B[u] & tm) == inf.B[u] && inf.B[u] != 0) { has_bit = true; cnt_B_in_T++; }
            }
            if (lpv < best_lp) {
                best_lp = lpv;
                cout << "[2LAYER NEW MIN] |T|=" << inf.num_T << " has_B_in_T=" << has_bit
                     << " lp=" << fixed << setprecision(6) << lpv << endl;
            }
            return lpv - (rep % 2 == 0 ? 0.01 * inf.num_T : 0.0) - (has_bit ? 0.02 : 0.0);
        };
        Alpha2Info ci; double clp = 1.0;
        double cs = eval(cur, ci, clp);
        for (int st = 0; st < 800; ++st) {
            int i = rng() % n, j = rng() % n;
            if (i == j) continue;
            if (i > j) swap(i, j);
            uint32_t oi = cur[i], oj = cur[j];
            int ns = rng() % 4;
            cur[i] = (cur[i] & ~(1u << j)) | (((ns >> 1) & 1u) << j);
            cur[j] = (cur[j] & ~(1u << i)) | ((ns & 1u) << i);
            if (ns == 0 && !is_valid_d3_alpha2(n, cur)) { cur[i] = oi; cur[j] = oj; continue; }
            Alpha2Info ni; double nlp = 1.0;
            double nsv = eval(cur, ni, nlp);
            double temp = 0.03 * pow(0.02, (double)st / 800.0);
            if (nsv <= cs || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cs - nsv) / temp)) {
                cs = nsv; ci = ni; clp = nlp;
            } else { cur[i] = oi; cur[j] = oj; }
        }
    }
    cout << "2-layer SA done: best_lp=" << fixed << setprecision(8) << best_lp
         << " cnt_irred_Tge4=" << cnt_irred_Tge4 << " cnt_B_in_T=" << cnt_B_in_T << endl;
    return 0;
}
