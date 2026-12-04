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
    bool has_2disj_cover() const {
        uint32_t all = (1u << n) - 1;
        vector<pair<uint32_t, uint32_t>> qks;
        for (uint32_t m = 1; m < (1u << n); ++m) {
            if (is_qk(m, all)) qks.push_back({m, m | out_of(m, all)});
        }
        for (size_t i = 0; i < qks.size(); ++i)
            for (size_t j = i + 1; j < qks.size(); ++j)
                if ((qks[i].first & qks[j].first) == 0 && ((qks[i].second | qks[j].second) == all))
                    return true;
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
    mt19937 rng(2026);
    uniform_real_distribution<double> U(0.0, 1.0);
    long long tested = 0, no_2disj = 0;
    for (int n : {6, 7, 8, 9}) {
        int m = n - 1, r = m, split = m / 2;
        uint32_t all = (1u << n) - 1;
        for (int trial = 0; trial < 3000; ++trial) {
            Digraph D(n);
            bool digons = (trial % 2 == 0);
            double p = 0.2 + 0.5 * U(rng);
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
            for (int u = 0; u < m; ++u) {
                if (digons) {
                    if (U(rng) < p) D.add_arc(u, r);
                    if (U(rng) < p) D.add_arc(r, u);
                } else if (U(rng) < p) {
                    if (U(rng) < 0.5) D.add_arc(u, r); else D.add_arc(r, u);
                }
            }
            if (!D.is_source_free(all)) continue;
            ++tested;
            if (!D.has_2disj_cover()) {
                ++no_2disj;
                if (no_2disj <= 2) {
                    cout << "NO 2-DISJOINT-QK N+-COVER (n=" << n << ", digons=" << digons << ", sf_d0=" << D.is_source_free((1u<<m)-1) << "):\n";
                    D.print_arcs();
                }
            }
        }
    }
    cout << "2-OKP + 1v tested=" << tested << " no_2disj_cover=" << no_2disj << "\n";
    return 0;
}
