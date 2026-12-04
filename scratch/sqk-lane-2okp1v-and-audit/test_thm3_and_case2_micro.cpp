#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_source_free(uint32_t mask) const {
        for (int v = 0; v < n; ++v)
            if ((mask & (1u << v)) && (in[v] & mask) == 0) return false;
        return true;
    }
    uint32_t out_of(uint32_t S, uint32_t mask) const {
        uint32_t res = 0;
        for (uint32_t m = S; m; m &= m - 1) res |= (out[__builtin_ctz(m)] & mask);
        return res;
    }
    bool is_indep(uint32_t S) const {
        for (uint32_t m = S; m; m &= m - 1) if (out[__builtin_ctz(m)] & S) return false;
        return true;
    }
    bool is_qk(uint32_t Q, uint32_t mask) const {
        if ((Q & ~mask) != 0) return false;
        if (!is_indep(Q)) return false;
        uint32_t d1 = Q | out_of(Q, mask);
        uint32_t d2 = d1 | out_of(d1, mask);
        return (d2 & mask) == mask;
    }
    bool find_ok_rec(uint32_t rem, uint32_t chosen, uint32_t &res) const {
        if (rem == 0) { res = chosen; return true; }
        uint32_t forced = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((in[v] & rem) == 0) forced |= (1u << v);
        }
        if (forced) {
            for (uint32_t m = forced; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if ((out[v] & (forced | chosen)) || (in[v] & chosen)) return false;
            }
            uint32_t cov = forced | out_of(forced, rem);
            return find_ok_rec(rem & ~cov, chosen | forced, res);
        }
        int best = -1, best_deg = 100;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            int d = __builtin_popcount(in[v] & rem);
            if (d < best_deg) { best_deg = d; best = v; }
        }
        uint32_t cands = (1u << best) | (in[best] & rem);
        for (uint32_t m = cands; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            if ((out[u] & chosen) || (in[u] & chosen)) continue;
            uint32_t cov = (1u << u) | (out[u] & rem);
            if (find_ok_rec(rem & ~cov, chosen | (1u << u), res)) return true;
        }
        return false;
    }
    uint32_t find_ok(uint32_t mask) const {
        uint32_t res = 0;
        if (!find_ok_rec(mask, 0, res)) { cerr << "find_ok failed!\n"; exit(1); }
        return res;
    }

    // Constructive Case 1 Theorem 3: returns disjoint QK pair (Qa, Qb) of D
    // Also works for Case 2 except the micro-subcase!
    // Returns true if it produced a valid QK of size <= floor(n/2)
    bool solve_2okp_plus_1v(uint32_t A1, uint32_t A2, int r, int &tag) const {
        uint32_t all = (1u << n) - 1;
        uint32_t d0 = A1 | A2;
        uint32_t rbit = 1u << r;
        int lim = n / 2;

        // Shift on D0
        uint32_t X = A2 & ~out_of(A1, d0);
        uint32_t tA1 = A1 | X;
        uint32_t tA2 = A2 & ~X;

        uint32_t U = tA1 & ~out_of(tA2, d0);
        uint32_t KU = find_ok(U);
        uint32_t Wp = tA2 & ~out_of(KU, d0);
        uint32_t KWp = find_ok(Wp);
        uint32_t Q1 = KU | KWp;

        uint32_t B1 = tA1 & ~KU;
        uint32_t Y = tA2 & ~KWp;
        uint32_t Y0 = Y & ~out_of(B1, d0);
        uint32_t KY0 = find_ok(Y0);
        uint32_t B1p = B1 & ~out_of(KY0, d0);
        uint32_t KB1p = find_ok(B1p);
        uint32_t Q2 = KY0 | KB1p;

        bool q1_valid = is_qk(Q1, all);
        bool q2_valid = is_qk(Q2, all);

        if (q1_valid && __builtin_popcount(Q1) <= lim) { tag = 1; return true; }
        if (q2_valid && __builtin_popcount(Q2) <= lim) { tag = 2; return true; }

        // Subcase 1c: Q1 does NOT 2-dominate r
        uint32_t d1_Q1 = Q1 | out_of(Q1, all);
        uint32_t d2_Q1 = d1_Q1 | out_of(d1_Q1, all);
        if (!(d2_Q1 & rbit)) {
            uint32_t Ur = U & ~out[r];
            uint32_t KUr = find_ok(Ur);
            uint32_t Wpr = tA2 & ~(out[r] | out_of(KUr, d0));
            uint32_t KWpr = find_ok(Wpr);
            uint32_t Q1s = rbit | KUr | KWpr;

            uint32_t B1s = tA1 & ~KUr;
            uint32_t Ys = tA2 & ~KWpr;
            uint32_t Y0s = Ys & ~out_of(B1s, d0);
            uint32_t KY0s = find_ok(Y0s);
            uint32_t B1sp = B1s & ~out_of(KY0s, d0);
            uint32_t KB1sp = find_ok(B1sp);
            uint32_t Q2ss = KY0s | KB1sp;

            if (!is_qk(Q1s, all) || !is_qk(Q2ss, all) || (Q1s & Q2ss) != 0) {
                cerr << "BUG IN SUBCASE 1c!\n"; exit(1);
            }
            tag = 3;
            return (__builtin_popcount(Q1s) <= lim || __builtin_popcount(Q2ss) <= lim);
        }

        // Now Q1 IS a valid QK of D and |Q1| >= lim + 1!
        // Check if N^-(r) & (B1 | Y0) == 0 -> Subcase 1b / 2a
        if ((in[r] & (B1 | Y0)) == 0) {
            uint32_t Y0r = Y0 & ~out[r];
            uint32_t KY0r = find_ok(Y0r);
            uint32_t B1r = B1 & ~(out[r] | out_of(KY0r, d0));
            uint32_t KB1r = find_ok(B1r);
            uint32_t Qs = rbit | KY0r | KB1r;
            if (!is_qk(Qs, all) || (Qs & Q1) != 0) {
                cerr << "BUG IN SUBCASE 1b/2a!\n"; exit(1);
            }
            tag = 4;
            return (__builtin_popcount(Qs) <= lim);
        }

        // Check Q2 u {r}
        if ((Q2 & (in[r] | out[r])) == 0) {
            uint32_t Q2r = Q2 | rbit;
            if (is_qk(Q2r, all) && __builtin_popcount(Q2r) <= lim) {
                tag = 5;
                return true;
            }
        }

        // Micro-subcase reached!
        tag = 99;
        return false;
    }
};

Digraph gen_2okp_plus_1v(int n, bool four_col, bool digons, double p, mt19937 &rng, uint32_t &A1, uint32_t &A2) {
    int m = n - 1;
    Digraph D(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    int split = m / 2;
    if (!four_col) {
        A1 = (1u << split) - 1;
        A2 = ((1u << m) - 1) & ~A1;
        for (int u = 0; u < m; ++u) {
            for (int v = u + 1; v < m; ++v) {
                bool same1 = (u < split && v < split);
                bool same2 = (u >= split && v >= split);
                if (same1 || same2) {
                    if (U(rng) < p) D.add_arc(u, v);
                } else {
                    if (digons) {
                        if (U(rng) < p) D.add_arc(u, v);
                        if (U(rng) < p) D.add_arc(v, u);
                    } else {
                        if (U(rng) < p) {
                            if (U(rng) < 0.5) D.add_arc(u, v);
                            else D.add_arc(v, u);
                        }
                    }
                }
            }
        }
    } else {
        vector<int> col(m);
        for (int i = 0; i < m; ++i) col[i] = (i * 4) / m;
        A1 = 0; A2 = 0;
        for (int i = 0; i < m; ++i) {
            if (col[i] < 2) A1 |= (1u << i);
            else A2 |= (1u << i);
        }
        for (int u = 0; u < m; ++u) {
            for (int v = u + 1; v < m; ++v) {
                if (col[u] == col[v]) continue;
                if (digons) {
                    if (U(rng) < p) D.add_arc(u, v);
                    if (U(rng) < p) D.add_arc(v, u);
                } else {
                    if (U(rng) < p) {
                        if (U(rng) < 0.5) D.add_arc(u, v);
                        else D.add_arc(v, u);
                    }
                }
            }
        }
    }
    int r = m;
    for (int u = 0; u < m; ++u) {
        if (digons) {
            if (U(rng) < p) D.add_arc(u, r);
            if (U(rng) < p) D.add_arc(r, u);
        } else {
            if (U(rng) < p) {
                if (U(rng) < 0.5) D.add_arc(u, r);
                else D.add_arc(r, u);
            }
        }
    }
    return D;
}

int main() {
    mt19937 rng(777);
    uniform_real_distribution<double> U(0.0, 1.0);
    long long c1_total = 0, c1_fail = 0;
    long long c2_total = 0, c2_micro_single = 0, c2_micro_both = 0;
    long long tags_c1[100] = {0}, tags_c2[100] = {0};

    for (int trial = 0; trial < 100000; ++trial) {
        int n = 6 + (trial % 9); // n = 6..14
        bool four_col = (trial % 2 == 0);
        bool digons = ((trial / 2) % 2 == 0);
        double p = 0.15 + 0.55 * U(rng);
        uint32_t A1, A2;
        Digraph D = gen_2okp_plus_1v(n, four_col, digons, p, rng, A1, A2);
        uint32_t all = (1u << n) - 1;
        uint32_t d0 = A1 | A2;
        if (!D.is_source_free(all)) continue;
        int r = n - 1;
        int tag = 0;
        bool ok1 = D.solve_2okp_plus_1v(A1, A2, r, tag);
        if (D.is_source_free(d0)) {
            ++c1_total;
            tags_c1[tag]++;
            if (!ok1) ++c1_fail;
        } else {
            ++c2_total;
            tags_c2[tag]++;
            if (!ok1) {
                ++c2_micro_single;
                int tag2 = 0;
                bool ok2 = D.solve_2okp_plus_1v(A2, A1, r, tag2);
                if (!ok2) ++c2_micro_both;
            }
        }
    }
    cout << "Case 1 (D-r SF) total=" << c1_total << " FAILS=" << c1_fail
         << " (tags: Q1=" << tags_c1[1] << " Q2=" << tags_c1[2]
         << " 1c=" << tags_c1[3] << " 1b=" << tags_c1[4] << " Q2r=" << tags_c1[5] << ")\n";
    cout << "Case 2 (D-r has sources) total=" << c2_total
         << " micro_single=" << c2_micro_single << " micro_both=" << c2_micro_both
         << " (tags: Q1=" << tags_c2[1] << " Q2=" << tags_c2[2]
         << " 1c=" << tags_c2[3] << " 2a=" << tags_c2[4] << " Q2r=" << tags_c2[5]
         << " micro=" << tags_c2[99] << ")\n";
    return 0;
}
