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
    bool is_sink_free(uint32_t mask) const {
        for (int v = 0; v < n; ++v)
            if ((mask & (1u << v)) && (out[v] & mask) == 0) return false;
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
    void print_mask(const char *name, uint32_t m) const {
        cout << name << "={";
        bool first = true;
        for (int i = 0; i < n; ++i) if (m & (1u << i)) {
            if (!first) cout << ",";
            cout << i;
            first = false;
        }
        cout << "}";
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
    mt19937 rng(42);
    uniform_real_distribution<double> U(0.0, 1.0);

    // Find smallest T01-SQK where both Thm2(A1,A2) and Thm2(A2,A1) fail
    cout << "=== Smallest T01-SQK Thm2-both-orient fail ===\n";
    bool found_t01 = false;
    for (int n = 5; n <= 9 && !found_t01; ++n) {
        int split = n / 2;
        uint32_t A1 = (1u << split) - 1, A2 = ((1u << n) - 1) & ~A1;
        uint32_t all = (1u << n) - 1;
        int lim = n / 2;
        for (int trial = 0; trial < 50000 && !found_t01; ++trial) {
            Digraph D(n);
            double p = 0.2 + 0.5 * U(rng);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    bool s1 = (u < split && v < split), s2 = (u >= split && v >= split);
                    if (s1 || s2) { if (U(rng) < p) D.add_arc(u, v); }
                    else if (U(rng) < p) {
                        if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                }
            if (!D.is_source_free(all)) continue;
            auto [Q1, Q2] = D.thm2_pair(A1, A2);
            auto [Q1b, Q2b] = D.thm2_pair(A2, A1);
            for (int t = 0; t < n; ++t) {
                uint32_t tb = 1u << t;
                bool ok = (((Q1 | D.out_of(Q1, all)) & tb) && __builtin_popcount(Q1) <= lim) ||
                          (((Q2 | D.out_of(Q2, all)) & tb) && __builtin_popcount(Q2) <= lim) ||
                          (((Q1b | D.out_of(Q1b, all)) & tb) && __builtin_popcount(Q1b) <= lim) ||
                          (((Q2b | D.out_of(Q2b, all)) & tb) && __builtin_popcount(Q2b) <= lim);
                if (!ok) {
                    found_t01 = true;
                    cout << "n=" << n << " t=" << t << " lim=" << lim << " ";
                    D.print_mask("A1", A1); cout << " "; D.print_mask("A2", A2); cout << "\n";
                    D.print_mask("  Q1", Q1); cout << " "; D.print_mask("Q2", Q2); cout << "\n";
                    D.print_mask("  Q1b", Q1b); cout << " "; D.print_mask("Q2b", Q2b); cout << "\n";
                    D.print_arcs();
                    // List ALL T01-QKs of size <= lim
                    cout << "  Valid T01-QKs of size <= " << lim << ":";
                    for (uint32_t mask = 1; mask < (1u << n); ++mask) {
                        if (__builtin_popcount(mask) <= lim && D.is_qk(mask, all) && ((mask | D.out_of(mask, all)) & tb)) {
                            cout << " "; D.print_mask("", mask);
                        }
                    }
                    cout << "\n";
                    break;
                }
            }
        }
    }

    // Also test a NEW idea for T01-SQK:
    // What if we shift t to be in A1, and force t into Q1 OR force an in-neighbor u of t into Q1?!
    // Wait: what if we delete N^+[t] vs apply Thm2 to D - {t} (if D - {t} is SF, we get Thm3 for D = (D-t) u {t}!!)?
    // WAIT A SECOND!! TEST THAT RIGHT NOW!!
    // In D = A1 u A2, if D - {t} is source-free:
    //   Apply Thm2 to D - {t} -> disjoint QKs Q1, Q2 of D - {t} with N^+[Q1] u N^+[Q2] = V \ {t}!
    //   Wait: if Q1 does NOT 1-dom t, and Q2 does NOT 1-dom t, we need t in N^+[Q] (1-dom, not 2-dom)!
    return 0;
}
