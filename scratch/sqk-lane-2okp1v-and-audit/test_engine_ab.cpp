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
    pair<uint32_t, uint32_t> thm2_pair(uint32_t A1, uint32_t A2) const {
        uint32_t mask = A1 | A2;
        if (mask == 0) return {0, 0};
        uint32_t X = A2 & ~out_of(A1, mask);
        uint32_t tA1 = A1 | X, tA2 = A2 & ~X;
        uint32_t U = tA1 & ~out_of(tA2, mask);
        uint32_t KU = find_ok(U);
        uint32_t Wp = tA2 & ~out_of(KU, mask);
        uint32_t KWp = find_ok(Wp);
        uint32_t Q1 = KU | KWp;
        uint32_t B1 = tA1 & ~KU, Y = tA2 & ~KWp;
        uint32_t Y0 = Y & ~out_of(B1, mask);
        uint32_t KY0 = find_ok(Y0);
        uint32_t B1p = B1 & ~out_of(KY0, mask);
        uint32_t KB1p = find_ok(B1p);
        uint32_t Q2 = KY0 | KB1p;
        return {Q1, Q2};
    }
    // Engine B at vertex r (requires D - N^+[r] to be 2-OKP with parts A1, A2)
    bool engine_b(uint32_t A1, uint32_t A2, int r, bool require_t01) const {
        uint32_t all = (1u << n) - 1;
        uint32_t rbit = 1u << r;
        int lim = n / 2;
        if ((out[r] & all) == 0) return false; // d^+(r) == 0

        uint32_t H = all & ~(rbit | out[r]);
        uint32_t K = 0;
        uint32_t I0 = 0;
        bool first_iter = true;
        while (true) {
            uint32_t iso = 0;
            for (uint32_t m = H; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if ((in[v] & H) == 0 && (out[v] & H) == 0) iso |= (1u << v);
            }
            if (first_iter) { I0 = iso; first_iter = false; }
            H &= ~iso;
            int src = -1;
            for (uint32_t m = H; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if ((in[v] & H) == 0) { src = v; break; }
            }
            if (src < 0) break;
            K |= (1u << src);
            H &= ~((1u << src) | (out[src] & H));
        }
        auto [P1, P2] = thm2_pair(A1 & H, A2 & H);
        uint32_t P = (__builtin_popcount(P1) <= __builtin_popcount(P2)) ? P1 : P2;
        for (uint32_t Pcand : {P, P1, P2}) {
            uint32_t KP = K | Pcand;
            if ((KP & in[r]) == 0) {
                uint32_t Q = KP | rbit;
                if (is_qk(Q, all) && __builtin_popcount(Q) <= lim) {
                    if (!require_t01 || ((Q | out_of(Q, all)) & rbit)) return true;
                }
            } else {
                uint32_t Q = KP | I0;
                if (is_qk(Q, all) && __builtin_popcount(Q) <= lim) {
                    if (!require_t01 || ((Q | out_of(Q, all)) & rbit)) return true;
                }
            }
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
    mt19937 rng(314159);
    uniform_real_distribution<double> U(0.0, 1.0);

    // 1. Test Thm2 + Engine B on 2-OKP T01-SQK
    long long t01_tot = 0, t01_ab_fail = 0;
    bool printed_t01 = false;
    for (int trial = 0; trial < 30000; ++trial) {
        int n = 5 + (trial % 8);
        int split = n / 2;
        uint32_t A1 = (1u << split) - 1, A2 = ((1u << n) - 1) & ~A1;
        uint32_t all = (1u << n) - 1;
        Digraph D(n);
        bool digons = (trial % 2 == 0);
        double p = 0.15 + 0.55 * U(rng);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) {
                bool s1 = (u < split && v < split), s2 = (u >= split && v >= split);
                if (s1 || s2) { if (U(rng) < p) D.add_arc(u, v); }
                else if (digons) {
                    if (U(rng) < p) D.add_arc(u, v);
                    if (U(rng) < p) D.add_arc(v, u);
                } else if (U(rng) < p) {
                    if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                }
            }
        if (!D.is_source_free(all)) continue;
        auto [Q1, Q2] = D.thm2_pair(A1, A2);
        int lim = n / 2;
        for (int t = 0; t < n; ++t) {
            ++t01_tot;
            uint32_t tb = 1u << t;
            bool ok = (((Q1 | D.out_of(Q1, all)) & tb) && __builtin_popcount(Q1) <= lim) ||
                      (((Q2 | D.out_of(Q2, all)) & tb) && __builtin_popcount(Q2) <= lim);
            if (!ok) ok = D.engine_b(A1, A2, t, true);
            if (!ok) {
                ++t01_ab_fail;
                if (!printed_t01) {
                    printed_t01 = true;
                    cout << "T01-SQK Engine A+B FAIL (n=" << n << " t=" << t << " d+(t)=" << __builtin_popcount(D.out[t]) << "):\n";
                    D.print_arcs();
                }
            }
        }
    }
    cout << "2-OKP T01-SQK: tested=" << t01_tot << " Engine(A+B) fails=" << t01_ab_fail << "\n";

    // 2. Test Engine A + Engine B on Forced-Case-2 2-OKP + 1v
    long long c2_tot = 0, c2_b_fail = 0, c2_ab_fail = 0;
    for (int trial = 0; trial < 100000; ++trial) {
        int n = 6 + (trial % 7);
        int m = n - 1, r = m, split = m / 2;
        uint32_t A1 = (1u << split) - 1, A2 = ((1u << m) - 1) & ~A1;
        uint32_t all = (1u << n) - 1, d0 = A1 | A2;
        Digraph D(n);
        bool digons = (trial % 2 == 0);
        double p = 0.15 + 0.45 * U(rng);
        for (int u = 0; u < m; ++u)
            for (int v = u + 1; v < m; ++v) {
                bool s1 = (u < split && v < split), s2 = (u >= split && v >= split);
                if (s1 || s2) { if (U(rng) < p) D.add_arc(u, v); }
                else if (digons) {
                    if (U(rng) < p) D.add_arc(u, v);
                    if (U(rng) < p) D.add_arc(v, u);
                } else if (U(rng) < p) {
                    if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                }
            }
        for (int u = 0; u < m; ++u) if (D.out[u] & 1u) { D.out[u] &= ~1u; D.in[0] &= ~(1u << u); }
        D.add_arc(r, 0);
        for (int u = 1; u < m; ++u) {
            if (digons) {
                if (U(rng) < p) D.add_arc(u, r);
                if (U(rng) < p) D.add_arc(r, u);
            } else if (U(rng) < p) {
                if (U(rng) < 0.5) D.add_arc(u, r); else D.add_arc(r, u);
            }
        }
        if (!D.is_source_free(all) || D.is_source_free(d0)) continue;
        ++c2_tot;
        bool okB = D.engine_b(A1, A2, r, false);
        if (!okB) {
            ++c2_b_fail;
            // Check Engine A (both orientations)
            auto [Q1, Q2] = D.thm2_pair(A1, A2);
            int lim = n / 2;
            bool okA = (D.is_qk(Q1, all) && __builtin_popcount(Q1) <= lim) ||
                       (D.is_qk(Q2, all) && __builtin_popcount(Q2) <= lim);
            if (!okA) ++c2_ab_fail;
        }
    }
    cout << "Case-2 2-OKP+1v: tested=" << c2_tot << " EngineB_fail=" << c2_b_fail << " Engine(A+B)_fail=" << c2_ab_fail << "\n";
    return 0;
}
