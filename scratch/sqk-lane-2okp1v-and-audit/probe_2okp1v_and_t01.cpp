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
        for (int v = 0; v < n; ++v) {
            if ((mask & (1u << v)) && (in[v] & mask) == 0) return false;
        }
        return true;
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t res = S;
        uint32_t m = S;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            res |= out[u];
        }
        return res;
    }
    bool is_indep(uint32_t S) const {
        uint32_t m = S;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if (out[u] & S) return false;
        }
        return true;
    }
    bool is_qk(uint32_t Q, uint32_t mask) const {
        if ((Q & ~mask) != 0) return false;
        if (!is_indep(Q)) return false;
        uint32_t d1 = Q;
        uint32_t m = Q;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            d1 |= (out[u] & mask);
        }
        uint32_t d2 = d1;
        m = d1;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            d2 |= (out[u] & mask);
        }
        return (d2 & mask) == mask;
    }
    bool find_ok_rec(uint32_t rem, uint32_t chosen, uint32_t &res) const {
        if (rem == 0) {
            res = chosen;
            return true;
        }
        uint32_t forced = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((in[v] & rem) == 0) forced |= (1u << v);
        }
        if (forced) {
            for (uint32_t m = forced; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if (out[v] & (forced | chosen)) return false;
                if (in[v] & chosen) return false;
            }
            uint32_t cov = forced;
            for (uint32_t m = forced; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                cov |= (out[v] & rem);
            }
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
        if (!find_ok_rec(mask, 0, res)) {
            cerr << "ERROR: find_ok failed on non-OKP mask!\n";
            exit(1);
        }
        return res;
    }
    pair<uint32_t, uint32_t> thm2_pair(uint32_t A1, uint32_t A2) const {
        uint32_t mask = A1 | A2;
        uint32_t outA1 = 0;
        for (uint32_t m = A1; m; m &= m - 1) outA1 |= (out[__builtin_ctz(m)] & mask);
        uint32_t X = A2 & ~outA1;
        uint32_t tA1 = A1 | X;
        uint32_t tA2 = A2 & ~X;

        uint32_t out_tA2 = 0;
        for (uint32_t m = tA2; m; m &= m - 1) out_tA2 |= (out[__builtin_ctz(m)] & mask);
        uint32_t U = tA1 & ~out_tA2;
        uint32_t KU = find_ok(U);
        uint32_t out_KU = 0;
        for (uint32_t m = KU; m; m &= m - 1) out_KU |= (out[__builtin_ctz(m)] & mask);
        uint32_t Wp = tA2 & ~out_KU;
        uint32_t KWp = find_ok(Wp);
        uint32_t Q1 = KU | KWp;

        uint32_t B1 = tA1 & ~KU;
        uint32_t Y = tA2 & ~KWp;
        uint32_t out_B1 = 0;
        for (uint32_t m = B1; m; m &= m - 1) out_B1 |= (out[__builtin_ctz(m)] & mask);
        uint32_t Y0 = Y & ~out_B1;
        uint32_t KY0 = find_ok(Y0);
        uint32_t out_KY0 = 0;
        for (uint32_t m = KY0; m; m &= m - 1) out_KY0 |= (out[__builtin_ctz(m)] & mask);
        uint32_t B1p = B1 & ~out_KY0;
        uint32_t KB1p = find_ok(B1p);
        uint32_t Q2 = KY0 | KB1p;
        return {Q1, Q2};
    }
    bool has_small_qk_rec(uint32_t mask, int limit, int target, uint32_t chosen, uint32_t cand, uint32_t &bestQ) const {
        if (__builtin_popcount(chosen) > limit) return false;
        if (is_qk(chosen, mask)) {
            if (target < 0 || (closed_out(chosen) & (1u << target))) {
                bestQ = chosen;
                return true;
            }
        }
        if (__builtin_popcount(chosen) == limit) return false;
        uint32_t d1 = chosen;
        for (uint32_t m = chosen; m; m &= m - 1) d1 |= (out[__builtin_ctz(m)] & mask);
        uint32_t d2 = d1;
        for (uint32_t m = d1; m; m &= m - 1) d2 |= (out[__builtin_ctz(m)] & mask);
        uint32_t uncov = mask & ~d2;
        uint32_t branch_set = 0;
        if (uncov) {
            int best_cnt = 100;
            for (uint32_t m = uncov; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                uint32_t in1 = in[v] & mask;
                uint32_t in2 = (1u << v) | in1;
                for (uint32_t m2 = in1; m2; m2 &= m2 - 1) in2 |= (in[__builtin_ctz(m2)] & mask);
                in2 &= cand;
                int c = __builtin_popcount(in2);
                if (c < best_cnt) { best_cnt = c; branch_set = in2; }
            }
        } else if (target >= 0 && !(d1 & (1u << target))) {
            branch_set = ((1u << target) | (in[target] & mask)) & cand;
        }
        uint32_t cur_cand = cand;
        while (branch_set) {
            int u = __builtin_ctz(branch_set);
            branch_set &= branch_set - 1;
            cur_cand &= ~(1u << u);
            uint32_t next_cand = cur_cand & ~(out[u] | in[u]);
            if (has_small_qk_rec(mask, limit, target, chosen | (1u << u), next_cand, bestQ)) return true;
        }
        return false;
    }
    bool has_small_qk(uint32_t mask, int limit, int target = -1) const {
        uint32_t bestQ = 0;
        return has_small_qk_rec(mask, limit, target, 0, mask, bestQ);
    }
};

Digraph gen_2okp(int n, bool four_col, bool allow_digons, double p, mt19937 &rng, uint32_t &A1, uint32_t &A2) {
    Digraph D(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    int split = n / 2;
    A1 = (1u << split) - 1;
    A2 = ((1u << n) - 1) & ~A1;
    if (!four_col) {
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                bool same1 = (u < split && v < split);
                bool same2 = (u >= split && v >= split);
                if (same1 || same2) {
                    if (U(rng) < p) D.add_arc(u, v);
                } else {
                    if (allow_digons) {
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
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = (i * 4) / n;
        A1 = 0; A2 = 0;
        for (int i = 0; i < n; ++i) {
            if (col[i] < 2) A1 |= (1u << i);
            else A2 |= (1u << i);
        }
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (col[u] == col[v]) continue;
                if (allow_digons) {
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
    return D;
}

int main() {
    mt19937 rng(42);
    uniform_real_distribution<double> U(0.0, 1.0);

    long long t01_tested = 0, t01_exact_fail = 0;
    long long t01_thm2_single_fail = 0, t01_thm2_both_orient_fail = 0;
    long long t01_subcase_hit = 0;

    for (int trial = 0; trial < 15000; ++trial) {
        int n = 5 + (trial % 8);
        bool four_col = (trial % 2 == 0);
        bool digons = ((trial / 2) % 2 == 0);
        double p = 0.2 + 0.5 * U(rng);
        uint32_t A1, A2;
        Digraph D = gen_2okp(n, four_col, digons, p, rng, A1, A2);
        uint32_t all = (1u << n) - 1;
        if (!D.is_source_free(all)) continue;

        auto [Q1, Q2] = D.thm2_pair(A1, A2);
        auto [Q1b, Q2b] = D.thm2_pair(A2, A1);
        int lim = n / 2;

        for (int t = 0; t < n; ++t) {
            ++t01_tested;
            uint32_t tbit = 1u << t;
            bool ok_single = ((D.closed_out(Q1) & tbit) && __builtin_popcount(Q1) <= lim) ||
                             ((D.closed_out(Q2) & tbit) && __builtin_popcount(Q2) <= lim);
            bool ok_both = ok_single ||
                           ((D.closed_out(Q1b) & tbit) && __builtin_popcount(Q1b) <= lim) ||
                           ((D.closed_out(Q2b) & tbit) && __builtin_popcount(Q2b) <= lim);
            if (!ok_single) {
                ++t01_thm2_single_fail;
                uint32_t smallQ = (__builtin_popcount(Q1) <= lim) ? Q1 : Q2;
                if (!(D.closed_out(smallQ) & tbit) && (D.out[t] & smallQ)) {
                    ++t01_subcase_hit;
                }
            }
            if (!ok_both) {
                ++t01_thm2_both_orient_fail;
                if (!D.has_small_qk(all, lim, t)) {
                    ++t01_exact_fail;
                    cout << "T01-SQK EXACT FAIL! n=" << n << " t=" << t << "\n";
                }
            }
        }
    }
    cout << "[PART 1: 2-OKP T01-SQK]\n";
    cout << "  (D, t) tested: " << t01_tested << "\n";
    cout << "  Thm2(A1,A2) single-pair fail: " << t01_thm2_single_fail
         << " (subcase N+(t)&smallQ!=0: " << t01_subcase_hit << ")\n";
    cout << "  Thm2(A1,A2)+Thm2(A2,A1) both fail: " << t01_thm2_both_orient_fail << "\n";
    cout << "  EXACT T01-SQK fails: " << t01_exact_fail << "\n\n";

    long long c1_total = 0, c1_thm2_fail = 0, c1_both_fail = 0, c1_exact_fail = 0;
    long long c2_total = 0, c2_r_plus_dr_fail = 0, c2_exact_fail = 0;

    for (int trial = 0; trial < 25000; ++trial) {
        int n = 6 + (trial % 8);
        bool four_col = (trial % 2 == 0);
        bool digons = ((trial / 2) % 2 == 0);
        double p = 0.2 + 0.5 * U(rng);
        uint32_t A1, A2;
        Digraph D = gen_2okp(n - 1, four_col, digons, p, rng, A1, A2);
        D.n = n;
        D.out.push_back(0);
        D.in.push_back(0);
        int r = n - 1;
        for (int u = 0; u < n - 1; ++u) {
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
        uint32_t all = (1u << n) - 1;
        uint32_t d0_mask = (1u << (n - 1)) - 1;
        if (!D.is_source_free(all)) continue;
        int lim = n / 2;

        if (D.is_source_free(d0_mask)) {
            ++c1_total;
            auto [Q1, Q2] = D.thm2_pair(A1, A2);
            auto [Q1b, Q2b] = D.thm2_pair(A2, A1);
            auto check_pair = [&](uint32_t Qa, uint32_t Qb) -> bool {
                for (uint32_t Q : {Qa, Qb}) {
                    if (D.is_qk(Q, all) && __builtin_popcount(Q) <= lim) return true;
                    uint32_t Qr = Q | (1u << r);
                    if (D.is_qk(Qr, all) && __builtin_popcount(Qr) <= lim) return true;
                }
                return false;
            };
            bool ok1 = check_pair(Q1, Q2);
            bool ok2 = ok1 || check_pair(Q1b, Q2b);
            if (!ok1) ++c1_thm2_fail;
            if (!ok2) {
                ++c1_both_fail;
                if (!D.has_small_qk(all, lim)) {
                    ++c1_exact_fail;
                    cout << "CASE 1 EXACT FAIL! n=" << n << "\n";
                }
            }
        } else {
            ++c2_total;
            if (!D.has_small_qk(all, lim)) {
                ++c2_exact_fail;
                cout << "CASE 2 EXACT FAIL! n=" << n << "\n";
            }
            uint32_t bestQ = 0;
            uint32_t cand = all & ~(D.out[r] | D.in[r] | (1u << r));
            if (!D.has_small_qk_rec(all, lim, -1, 1u << r, cand, bestQ)) ++c2_r_plus_dr_fail;
        }
    }
    cout << "[PART 2: 2-OKP + 1v Integral SQK]\n";
    cout << "  Case 1 (D-r SF) total: " << c1_total << "\n";
    cout << "    Thm2(A1,A2) + {Q, Q u r} fail: " << c1_thm2_fail << "\n";
    cout << "    Both Thm2(A1,A2) & Thm2(A2,A1) fail: " << c1_both_fail << "\n";
    cout << "    Case 1 EXACT SQK fails: " << c1_exact_fail << "\n";
    cout << "  Case 2 (D-r has sources) total: " << c2_total << "\n";
    cout << "    No QK of size <= floor(n/2) containing r: " << c2_r_plus_dr_fail << "\n";
    cout << "    Case 2 EXACT SQK fails: " << c2_exact_fail << "\n";
    return 0;
}
