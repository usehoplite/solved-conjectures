#include <bits/stdc++.h>
using namespace std;

// Bitmask digraph up to n=32
struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    uint32_t Nplus(uint32_t S) const {
        uint32_t res = 0;
        for (uint32_t m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    uint32_t Nminus(uint32_t S) const {
        uint32_t res = 0;
        for (uint32_t m = S; m; m &= m - 1) res |= in[__builtin_ctz(m)];
        return res;
    }
    bool is_source_free(uint32_t sub) const {
        for (uint32_t m = sub; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((in[v] & sub) == 0) return false;
        }
        return true;
    }
    bool is_indep(uint32_t Q) const {
        return (Nplus(Q) & Q) == 0;
    }
    bool is_qk(uint32_t Q) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        if (!is_indep(Q)) return false;
        uint32_t d1 = Q | Nplus(Q);
        uint32_t d2 = d1 | Nplus(d1);
        return (d2 & all) == all;
    }
    bool is_ok(uint32_t K, uint32_t sub) const {
        if ((K & ~sub) != 0) return false;
        if (!is_indep(K)) return false;
        return ((K | Nplus(K)) & sub) == sub;
    }
};

// Exact out-kernel finder on induced subdigraph (works for any OKP subdigraph of size <= 20)
// For bipartite (2-colorable) or acyclic, we can find an OK fast:
// General backtracking OK finder on sub
bool find_ok_bt(const Digraph& D, uint32_t sub, uint32_t rem, uint32_t& K) {
    if (rem == 0) return true;
    // First, any source in rem MUST be in K (wait: in rem = sub \ N^+[K], a vertex with no in-neighbor in rem MUST be in K!)
    while (true) {
        uint32_t forced = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) forced |= (1u << v);
        }
        if (!forced) break;
        if (!D.is_indep(K | forced)) return false;
        K |= forced;
        rem &= ~(forced | D.Nplus(forced));
        if (rem == 0) return true;
    }
    // Branch on a vertex in rem with minimum in-degree in rem
    int best = -1, best_d = 100;
    for (uint32_t m = rem; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        int d = __builtin_popcount(D.in[v] & rem);
        if (d < best_d) { best_d = d; best = v; }
    }
    // Try putting best in K
    if ((D.out[best] & K) == 0 && (D.in[best] & K) == 0) {
        uint32_t K2 = K | (1u << best);
        uint32_t rem2 = rem & ~((1u << best) | D.out[best]);
        if (find_ok_bt(D, sub, rem2, K2)) { K = K2; return true; }
    }
    // Otherwise best must be dominated by some in-neighbor u in rem
    uint32_t cands = D.in[best] & rem;
    for (uint32_t m = cands; m; m &= m - 1) {
        int u = __builtin_ctz(m);
        if ((D.out[u] & K) == 0 && (D.in[u] & K) == 0) {
            uint32_t K2 = K | (1u << u);
            uint32_t rem2 = rem & ~((1u << u) | D.out[u]);
            if (find_ok_bt(D, sub, rem2, K2)) { K = K2; return true; }
        }
    }
    return false;
}

uint32_t get_ok(const Digraph& D, uint32_t sub) {
    uint32_t K = 0;
    bool ok = find_ok_bt(D, sub, sub, K);
    assert(ok && D.is_ok(K, sub));
    return K;
}

// Our new 12-line Case-1 2-OKP + Independent Set construction
pair<uint32_t, uint32_t> construct_2okp_IS(const Digraph& D, uint32_t A1, uint32_t A2, uint32_t I) {
    uint32_t H = A1 | A2;
    uint32_t X = A2 & ~D.Nplus(A1);
    uint32_t tA1 = A1 | X;
    uint32_t tA2 = A2 & ~X;
    uint32_t U = tA1 & ~D.Nplus(tA2);
    // R1 = {r in I : N^-(r) cap (U u tA2) = empty}
    uint32_t R1 = 0;
    for (uint32_t m = I; m; m &= m - 1) {
        int r = __builtin_ctz(m);
        if ((D.in[r] & (U | tA2)) == 0) R1 |= (1u << r);
    }
    uint32_t UR1 = U & ~D.Nplus(R1);
    uint32_t KU = get_ok(D, UR1);
    uint32_t WR1 = tA2 & ~(D.Nplus(R1) | D.Nplus(KU));
    uint32_t KW = get_ok(D, WR1);
    uint32_t Q1 = R1 | KU | KW;

    uint32_t B1ss = tA1 & ~KU;
    uint32_t Y0ss = tA2 & ~D.Nplus(B1ss);
    uint32_t R2 = 0;
    for (uint32_t m = I & ~R1; m; m &= m - 1) {
        int r = __builtin_ctz(m);
        if ((D.in[r] & (Y0ss | B1ss)) == 0) R2 |= (1u << r);
    }
    uint32_t Y0p = Y0ss & ~D.Nplus(R2);
    uint32_t KY0 = get_ok(D, Y0p);
    uint32_t B1p = B1ss & ~(D.Nplus(R2) | D.Nplus(KY0));
    uint32_t KB1 = get_ok(D, B1p);
    uint32_t Q2 = R2 | KY0 | KB1;
    return {Q1, Q2};
}

// Generate random 2-OKP + IS digraph (A1, A2 are 2-colorable or acyclic, I is independent)
Digraph gen_2okp_IS(mt19937& rng, int n1, int n2, int nI, bool acyclic_parts, double p, bool force_H_sf, bool force_sink_free) {
    int n = n1 + n2 + nI;
    Digraph D(n);
    uniform_real_distribution<double> U01(0.0, 1.0);
    // Split A1 into two parts if bipartite, or topological order if acyclic
    int c1a = n1 / 2, c2a = n2 / 2;
    auto in_A1 = [&](int v){ return v < n1; };
    auto in_A2 = [&](int v){ return v >= n1 && v < n1 + n2; };
    auto in_I  = [&](int v){ return v >= n1 + n2; };
    for (int u = 0; u < n; u++) {
        for (int v = 0; v < n; v++) {
            if (u == v) continue;
            if (in_I(u) && in_I(v)) continue;
            if (in_A1(u) && in_A1(v)) {
                if (acyclic_parts && u > v) continue;
                if (!acyclic_parts && ((u < c1a) == (v < c1a))) continue;
            }
            if (in_A2(u) && in_A2(v)) {
                if (acyclic_parts && u > v) continue;
                if (!acyclic_parts && ((u - n1 < c2a) == (v - n1 < c2a))) continue;
            }
            if (U01(rng) < p) D.add_arc(u, v);
        }
    }
    uint32_t H = ((1u << (n1 + n2)) - 1u);
    uint32_t all = ((1u << n) - 1u);
    // Ensure source-free in H if requested, else in D
    for (int v = 0; v < n; v++) {
        if (force_H_sf && v < n1 + n2) {
            if ((D.in[v] & H) == 0) {
                vector<int> cands;
                for (int u = 0; u < n1 + n2; u++) {
                    if (u == v) continue;
                    if (in_A1(u) && in_A1(v)) {
                        if (acyclic_parts && u > v) continue;
                        if (!acyclic_parts && ((u < c1a) == (v < c1a))) continue;
                    }
                    if (in_A2(u) && in_A2(v)) {
                        if (acyclic_parts && u > v) continue;
                        if (!acyclic_parts && ((u - n1 < c2a) == (v - n1 < c2a))) continue;
                    }
                    cands.push_back(u);
                }
                if (!cands.empty()) D.add_arc(cands[rng() % cands.size()], v);
            }
        }
        if ((D.in[v] & all) == 0) {
            vector<int> cands;
            for (int u = 0; u < n; u++) {
                if (u == v) continue;
                if (in_I(u) && in_I(v)) continue;
                if (in_A1(u) && in_A1(v)) {
                    if (acyclic_parts && u > v) continue;
                    if (!acyclic_parts && ((u < c1a) == (v < c1a))) continue;
                }
                if (in_A2(u) && in_A2(v)) {
                    if (acyclic_parts && u > v) continue;
                    if (!acyclic_parts && ((u - n1 < c2a) == (v - n1 < c2a))) continue;
                }
                cands.push_back(u);
            }
            if (!cands.empty()) D.add_arc(cands[rng() % cands.size()], v);
        }
        if (force_sink_free && (D.out[v] & all) == 0) {
            vector<int> cands;
            for (int w = 0; w < n; w++) {
                if (w == v) continue;
                if (in_I(v) && in_I(w)) continue;
                if (in_A1(v) && in_A1(w)) {
                    if (acyclic_parts && v > w) continue;
                    if (!acyclic_parts && ((v < c1a) == (w < c1a))) continue;
                }
                if (in_A2(v) && in_A2(w)) {
                    if (acyclic_parts && v > w) continue;
                    if (!acyclic_parts && ((v - n1 < c2a) == (w - n1 < c2a))) continue;
                }
                cands.push_back(w);
            }
            if (!cands.empty()) D.add_arc(v, cands[rng() % cands.size()]);
        }
    }
    return D;
}

int main() {
    mt19937 rng(20261204);
    // PART 1: Verify Case-1 2-OKP + Independent Set (both 5-colorable and 2-acyclic+IS)
    int c1_tested = 0, c1_fail = 0;
    for (int trial = 0; trial < 30000; trial++) {
        int n1 = 2 + rng() % 5;
        int n2 = 2 + rng() % 5;
        int nI = 1 + rng() % 5;
        bool acyc = (trial % 2 == 0);
        double p = 0.15 + 0.55 * (rng() % 100) / 100.0;
        Digraph D = gen_2okp_IS(rng, n1, n2, nI, acyc, p, true, false);
        uint32_t A1 = (1u << n1) - 1u;
        uint32_t A2 = ((1u << n2) - 1u) << n1;
        uint32_t I  = ((1u << nI) - 1u) << (n1 + n2);
        uint32_t all = (1u << (n1 + n2 + nI)) - 1u;
        if (!D.is_source_free(all) || !D.is_source_free(A1 | A2)) continue;
        c1_tested++;
        auto [Q1, Q2] = construct_2okp_IS(D, A1, A2, I);
        bool ok = ((Q1 & Q2) == 0) && D.is_qk(Q1) && D.is_qk(Q2);
        if (!ok) {
            c1_fail++;
            cout << "CASE-1 FAIL! n=" << D.n << " Q1_qk=" << D.is_qk(Q1) << " Q2_qk=" << D.is_qk(Q2)
                 << " disj=" << ((Q1 & Q2) == 0) << "\n";
            break;
        }
    }
    cout << "[PART 1: Case-1 2-OKP + IS] tested=" << c1_tested << " fail=" << c1_fail << "\n";

    // PART 2: Test Case-2 2-OKP + 1v (D - {r} HAS sources) with our Q1*, Q2** in BOTH orientations!
    int c2_sf_tested = 0, c2_sf_q1_ok = 0, c2_sf_both_disj = 0, c2_sf_either_small = 0;
    int c2_sb_tested = 0, c2_sb_both_disj = 0, c2_sb_either_small = 0;
    for (int trial = 0; trial < 50000; trial++) {
        int n1 = 2 + rng() % 5;
        int n2 = 2 + rng() % 5;
        bool acyc = (trial % 2 == 0);
        double p = 0.1 + 0.5 * (rng() % 100) / 100.0;
        bool sf = (trial < 25000);
        Digraph D = gen_2okp_IS(rng, n1, n2, 1, acyc, p, false, sf);
        uint32_t A1 = (1u << n1) - 1u;
        uint32_t A2 = ((1u << n2) - 1u) << n1;
        uint32_t I  = 1u << (n1 + n2);
        uint32_t all = (1u << (n1 + n2 + 1)) - 1u;
        if (!D.is_source_free(all)) continue;
        if (D.is_source_free(A1 | A2)) continue; // only Case 2
        auto [Q1a, Q2a] = construct_2okp_IS(D, A1, A2, I);
        auto [Q1b, Q2b] = construct_2okp_IS(D, A2, A1, I);
        assert(D.is_qk(Q1a) && D.is_qk(Q1b));
        bool disj_a = ((Q1a & Q2a) == 0) && D.is_qk(Q1a) && D.is_qk(Q2a);
        bool disj_b = ((Q1b & Q2b) == 0) && D.is_qk(Q1b) && D.is_qk(Q2b);
        int lim = D.n / 2;
        bool small_ok = (__builtin_popcount(Q1a) <= lim) || (__builtin_popcount(Q1b) <= lim)
                     || (D.is_qk(Q2a) && __builtin_popcount(Q2a) <= lim)
                     || (D.is_qk(Q2b) && __builtin_popcount(Q2b) <= lim);
        if (sf) {
            c2_sf_tested++;
            if (disj_a || disj_b) c2_sf_both_disj++;
            if (small_ok) c2_sf_either_small++;
        } else {
            c2_sb_tested++;
            if (disj_a || disj_b) c2_sb_both_disj++;
            if (small_ok) c2_sb_either_small++;
        }
    }
    cout << "[PART 2: Case-2 2-OKP + 1v (Q1*,Q2** both oris)]\n";
    cout << "  sink-free:    tested=" << c2_sf_tested << " disj_ok=" << c2_sf_both_disj
         << " small_ok=" << c2_sf_either_small << " miss=" << (c2_sf_tested - c2_sf_either_small) << "\n";
    cout << "  sink-bearing: tested=" << c2_sb_tested << " disj_ok=" << c2_sb_both_disj
         << " small_ok=" << c2_sb_either_small << " miss=" << (c2_sb_tested - c2_sb_either_small) << "\n";

    // PART 3: On random 5-colorable digraphs, how often is at least one D - C_i source-free?
    int c5_tested = 0, c5_has_sf = 0, c5_all_case2 = 0;
    for (int trial = 0; trial < 20000; trial++) {
        int n = 6 + rng() % 11;
        Digraph D(n);
        int col[32];
        for (int i = 0; i < n; i++) col[i] = i % 5;
        double p = 0.15 + 0.55 * (rng() % 100) / 100.0;
        uniform_real_distribution<double> U01(0.0, 1.0);
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (col[u] != col[v] && U01(rng) < p) D.add_arc(u, v);
        uint32_t all = (1u << n) - 1u;
        for (int v = 0; v < n; v++) {
            if ((D.in[v] & all) == 0) {
                vector<int> cands;
                for (int u = 0; u < n; u++) if (col[u] != col[v]) cands.push_back(u);
                D.add_arc(cands[rng() % cands.size()], v);
            }
        }
        c5_tested++;
        bool found_sf = false;
        for (int c = 0; c < 5; c++) {
            uint32_t C = 0;
            for (int i = 0; i < n; i++) if (col[i] == c) C |= (1u << i);
            if (D.is_source_free(all & ~C)) { found_sf = true; break; }
        }
        if (found_sf) c5_has_sf++;
        else c5_all_case2++;
    }
    cout << "[PART 3: Random 5-colorable] tested=" << c5_tested << " has_SF_color=" << c5_has_sf
         << " all_5_Case2=" << c5_all_case2 << "\n";
    return 0;
}
