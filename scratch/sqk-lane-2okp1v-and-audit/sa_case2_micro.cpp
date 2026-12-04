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
    void flip_arc(int u, int v) {
        if (u == v) return;
        out[u] ^= (1u << v);
        in[v] ^= (1u << u);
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
    bool solve_one_orient(uint32_t A1, uint32_t A2, int r) const {
        uint32_t all = (1u << n) - 1;
        uint32_t d0 = A1 | A2;
        uint32_t rbit = 1u << r;
        int lim = n / 2;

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

        if (is_qk(Q1, all) && __builtin_popcount(Q1) <= lim) return true;
        if (is_qk(Q2, all) && __builtin_popcount(Q2) <= lim) return true;
        if ((Q2 & (in[r] | out[r])) == 0 && is_qk(Q2 | rbit, all) && __builtin_popcount(Q2 | rbit) <= lim) return true;

        // Check Q1s / Q2ss if Q1 doesn't 2-dom r
        uint32_t d1_Q1 = Q1 | out_of(Q1, all);
        uint32_t d2_Q1 = d1_Q1 | out_of(d1_Q1, all);
        if (!(d2_Q1 & rbit)) return true; // proved!

        // Possibility 1 & 2 on M1 = (Y0 | B1) \ N+(r)
        uint32_t Y0r = Y0 & ~out[r];
        uint32_t KY0r = find_ok(Y0r);
        uint32_t B1r = B1 & ~(out[r] | out_of(KY0r, d0));
        uint32_t KB1r = find_ok(B1r);
        uint32_t K = KY0r | KB1r;
        if ((K & in[r]) == 0) {
            if (is_qk(K | rbit, all) && __builtin_popcount(K | rbit) <= lim) return true;
        } else {
            if (is_qk(K, all) && __builtin_popcount(K) <= lim) return true;
        }
        return false;
    }
    void print_arcs() const {
        for (int u = 0; u < n; ++u) {
            cout << "  " << u << " -> {";
            bool first = true;
            for (int v = 0; v < n; ++v) if (out[u] & (1u << v)) {
                if (!first) cout << ",";
                cout << v;
                first = false;
            }
            cout << "}\n";
        }
    }
};

int main() {
    mt19937 rng(999);
    uniform_real_distribution<double> U(0.0, 1.0);
    long long tested = 0, single_fail = 0, both_fail = 0;
    bool printed = false;

    for (int n : {6, 7, 8, 9, 10, 11, 12}) {
        int m = n - 1, r = m, split = m / 2;
        uint32_t A1 = (1u << split) - 1;
        uint32_t A2 = ((1u << m) - 1) & ~A1;
        uint32_t all = (1u << n) - 1;
        uint32_t d0 = A1 | A2;
        for (int trial = 0; trial < 50000; ++trial) {
            Digraph D(n);
            bool digons = (trial % 2 == 0);
            double p = 0.15 + 0.4 * U(rng);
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
                        } else if (U(rng) < p) {
                            if (U(rng) < 0.5) D.add_arc(u, v);
                            else D.add_arc(v, u);
                        }
                    }
                }
            }
            // Force vertex 0 to be a source of D0 (so r -> 0, and no in-arcs to 0 from D0)
            for (int u = 0; u < m; ++u) {
                if (D.out[u] & 1u) { D.out[u] &= ~1u; D.in[0] &= ~(1u << u); }
            }
            D.add_arc(r, 0);
            for (int u = 0; u < m; ++u) {
                if (u == 0) continue;
                if (digons) {
                    if (U(rng) < p) D.add_arc(u, r);
                    if (U(rng) < p) D.add_arc(r, u);
                } else if (U(rng) < p) {
                    if (U(rng) < 0.5) D.add_arc(u, r);
                    else D.add_arc(r, u);
                }
            }
            if (!D.is_source_free(all)) continue;
            if (D.is_source_free(d0)) continue;
            ++tested;
            bool ok1 = D.solve_one_orient(A1, A2, r);
            if (!ok1) {
                ++single_fail;
                bool ok2 = D.solve_one_orient(A2, A1, r);
                if (!ok2) {
                    ++both_fail;
                    if (!printed) {
                        printed = true;
                        cout << "BOTH ORIENT FAIL WITNESS (n=" << n << ", digons=" << digons << "):\n";
                        D.print_arcs();
                    }
                }
            }
        }
    }
    cout << "Forced-Case-2 tested=" << tested << " single_fail=" << single_fail << " both_fail=" << both_fail << "\n";
    return 0;
}
