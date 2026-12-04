#include <bits/stdc++.h>
using namespace std;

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
    bool is_indep(uint32_t Q) const { return (Nplus(Q) & Q) == 0; }
    bool is_qk(uint32_t Q, uint32_t sub) const {
        if ((Q & ~sub) != 0) return false;
        if (!is_indep(Q)) return false;
        uint32_t d1 = Q | (Nplus(Q) & sub);
        uint32_t d2 = d1 | (Nplus(d1) & sub);
        return (d2 & sub) == sub;
    }
    bool is_qk(uint32_t Q) const {
        return is_qk(Q, (n == 32 ? ~0u : ((1u << n) - 1u)));
    }
    bool is_ok(uint32_t K, uint32_t sub) const {
        if ((K & ~sub) != 0) return false;
        if (!is_indep(K)) return false;
        return ((K | Nplus(K)) & sub) == sub;
    }
};

bool find_ok_bt(const Digraph& D, uint32_t sub, uint32_t rem, uint32_t& K) {
    if (rem == 0) return true;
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
    int best = -1, best_d = 100;
    for (uint32_t m = rem; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        int d = __builtin_popcount(D.in[v] & rem);
        if (d < best_d) { best_d = d; best = v; }
    }
    if ((D.out[best] & K) == 0 && (D.in[best] & K) == 0) {
        uint32_t K2 = K | (1u << best);
        uint32_t rem2 = rem & ~((1u << best) | D.out[best]);
        if (find_ok_bt(D, sub, rem2, K2)) { K = K2; return true; }
    }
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

pair<uint32_t, uint32_t> construct_2okp_IS(const Digraph& D, uint32_t A1, uint32_t A2, uint32_t I) {
    uint32_t X = A2 & ~D.Nplus(A1);
    uint32_t tA1 = A1 | X;
    uint32_t tA2 = A2 & ~X;
    uint32_t U = tA1 & ~D.Nplus(tA2);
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

// Theorem 4 peeling on H0 = D - N^+[r], returning whether EITHER P1 or P2 closes SQK!
bool check_thm4_both_P(const Digraph& D, uint32_t A1, uint32_t A2, int r) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t H = all & ~((1u << r) | D.out[r]);
    uint32_t K = 0, I_src = 0;
    while (H) {
        uint32_t srcs = 0;
        for (uint32_t m = H; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & H) == 0) srcs |= (1u << v);
        }
        if (!srcs) break;
        // Pick isolated sources first
        uint32_t iso = 0;
        for (uint32_t m = srcs; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.out[v] & H) == 0) iso |= (1u << v);
        }
        if (iso) {
            I_src |= iso;
            H &= ~iso;
        } else {
            int s = __builtin_ctz(srcs);
            K |= (1u << s);
            H &= ~((1u << s) | D.out[s]);
        }
    }
    // Now H is source-free 2-OKP! Get P1, P2 via Lane 104 Thm 2 on (A1&H, A2&H)
    uint32_t P1 = 0, P2 = 0;
    if (H) {
        auto pr = construct_2okp_IS(D, A1 & H, A2 & H, 0);
        P1 = pr.first; P2 = pr.second;
    }
    int lim = D.n / 2;
    for (uint32_t P : {P1, P2}) {
        // Candidate 1: {r} u K u P (if no arcs from K u P to r)
        uint32_t c1 = (1u << r) | K | P;
        if (D.is_qk(c1) && __builtin_popcount(c1) <= lim) return true;
        // Candidate 2: K u P u I_src (no r)
        uint32_t c2 = K | P | I_src;
        if (D.is_qk(c2) && __builtin_popcount(c2) <= lim) return true;
    }
    return false;
}

Digraph gen_2okp_IS(mt19937& rng, int n1, int n2, int nI, bool acyclic_parts, double p, bool force_sink_free) {
    int n = n1 + n2 + nI;
    Digraph D(n);
    uniform_real_distribution<double> U01(0.0, 1.0);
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
    uint32_t all = (1u << n) - 1u;
    for (int v = 0; v < n; v++) {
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
    mt19937 rng(987654321);
    // PART 1: Find Case-2 2-OKP + 1v misses of both-ori construct_2okp_IS, and check Thm4(P1,P2)
    int sb_tested = 0, sb_miss = 0, sb_miss_thm4_closed = 0, printed = 0;
    int sf_tested = 0, sf_miss = 0;
    for (int trial = 0; trial < 200000; trial++) {
        int n1 = 2 + rng() % 5;
        int n2 = 2 + rng() % 5;
        bool acyc = (trial % 2 == 0);
        double p = 0.08 + 0.45 * (rng() % 100) / 100.0;
        bool sf = (trial < 100000);
        Digraph D = gen_2okp_IS(rng, n1, n2, 1, acyc, p, sf);
        uint32_t A1 = (1u << n1) - 1u;
        uint32_t A2 = ((1u << n2) - 1u) << n1;
        int r = n1 + n2;
        uint32_t I = 1u << r;
        uint32_t all = (1u << (r + 1)) - 1u;
        if (!D.is_source_free(all)) continue;
        if (D.is_source_free(A1 | A2)) continue;
        auto [Q1a, Q2a] = construct_2okp_IS(D, A1, A2, I);
        auto [Q1b, Q2b] = construct_2okp_IS(D, A2, A1, I);
        int lim = D.n / 2;
        bool ok = (__builtin_popcount(Q1a) <= lim) || (__builtin_popcount(Q1b) <= lim)
               || (D.is_qk(Q2a) && __builtin_popcount(Q2a) <= lim)
               || (D.is_qk(Q2b) && __builtin_popcount(Q2b) <= lim);
        if (sf) {
            sf_tested++;
            if (!ok) sf_miss++;
        } else {
            sb_tested++;
            if (!ok) {
                sb_miss++;
                bool t4 = check_thm4_both_P(D, A1, A2, r) || check_thm4_both_P(D, A2, A1, r);
                if (t4) sb_miss_thm4_closed++;
                if (printed < 5) {
                    printed++;
                    cout << "SB MISS #" << printed << ": n=" << D.n << " n1=" << n1 << " n2=" << n2
                         << " acyc=" << acyc << " |Q1a|=" << __builtin_popcount(Q1a)
                         << " |Q1b|=" << __builtin_popcount(Q1b)
                         << " d+(r)=" << __builtin_popcount(D.out[r])
                         << " d-(r)=" << __builtin_popcount(D.in[r])
                         << " thm4_closed=" << t4 << "\n";
                    // Count sinks and S_r
                    int sinks = 0, sr = 0, sr_sinks = 0;
                    for (int v = 0; v < D.n; v++) {
                        if (D.out[v] == 0) sinks++;
                        if (v != r && (D.in[v] & (all & ~I)) == 0) {
                            sr++;
                            if (D.out[v] == 0) sr_sinks++;
                        }
                    }
                    cout << "   sinks=" << sinks << " |S_r|=" << sr << " |S_r cap Z|=" << sr_sinks << "\n";
                }
            }
        }
    }
    cout << "[Case-2 2-OKP+1v] SF: tested=" << sf_tested << " miss=" << sf_miss
         << " | SB: tested=" << sb_tested << " miss=" << sb_miss
         << " thm4_closed=" << sb_miss_thm4_closed << "\n";

    // PART 2: Test ALL-Case-2 5-colorable digraphs with construct_2okp_IS across all 5*6=30 (I, A1, A2) choices!
    int c5_allc2 = 0, c5_30_ok = 0, c5_30_miss = 0, c5_30_disj = 0;
    for (int trial = 0; trial < 50000; trial++) {
        int n = 6 + rng() % 11;
        Digraph D(n);
        int col[32];
        for (int i = 0; i < n; i++) col[i] = i % 5;
        double p = 0.1 + 0.45 * (rng() % 100) / 100.0;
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
        uint32_t C[5] = {0,0,0,0,0};
        for (int i = 0; i < n; i++) C[col[i]] |= (1u << i);
        bool has_sf = false;
        for (int c = 0; c < 5; c++) if (D.is_source_free(all & ~C[c])) has_sf = true;
        if (has_sf) continue;
        c5_allc2++;
        int lim = n / 2;
        bool ok = false, disj = false;
        for (int c = 0; c < 5 && (!ok || !disj); c++) {
            vector<int> rem;
            for (int j = 0; j < 5; j++) if (j != c) rem.push_back(j);
            int pairs[3][2] = {{0,1},{0,2},{0,3}};
            for (int pi = 0; pi < 3; pi++) {
                uint32_t A1 = C[rem[pairs[pi][0]]] | C[rem[pairs[pi][1]]];
                uint32_t A2 = (all & ~C[c]) & ~A1;
                for (int sw = 0; sw < 2; sw++) {
                    auto [Q1, Q2] = construct_2okp_IS(D, sw ? A2 : A1, sw ? A1 : A2, C[c]);
                    if (D.is_qk(Q1) && __builtin_popcount(Q1) <= lim) ok = true;
                    if (D.is_qk(Q2) && __builtin_popcount(Q2) <= lim) ok = true;
                    if ((Q1 & Q2) == 0 && D.is_qk(Q1) && D.is_qk(Q2)) { disj = true; ok = true; }
                }
            }
        }
        if (ok) c5_30_ok++; else c5_30_miss++;
        if (disj) c5_30_disj++;
    }
    cout << "[All-Case-2 5-colorable] tested=" << c5_allc2 << " 30-choice_small_ok=" << c5_30_ok
         << " miss=" << c5_30_miss << " 30-choice_disj_ok=" << c5_30_disj << "\n";
    return 0;
}
