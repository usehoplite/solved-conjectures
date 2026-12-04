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
        for (int v = 0; v < n; ++v) {
            if ((mask & (1u << v)) && (in[v] & mask) == 0) return false;
        }
        return true;
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t res = S;
        for (uint32_t m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    bool is_indep(uint32_t S) const {
        for (uint32_t m = S; m; m &= m - 1) if (out[__builtin_ctz(m)] & S) return false;
        return true;
    }
    bool is_qk(uint32_t Q, uint32_t mask) const {
        if ((Q & ~mask) != 0) return false;
        if (!is_indep(Q)) return false;
        uint32_t d1 = Q;
        for (uint32_t m = Q; m; m &= m - 1) d1 |= (out[__builtin_ctz(m)] & mask);
        uint32_t d2 = d1;
        for (uint32_t m = d1; m; m &= m - 1) d2 |= (out[__builtin_ctz(m)] & mask);
        return (d2 & mask) == mask;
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
    int min_qk_size(uint32_t mask, int target = -1, uint32_t *outQ = nullptr) const {
        int n_mask = __builtin_popcount(mask);
        for (int lim = 1; lim <= n_mask; ++lim) {
            uint32_t Q = 0;
            if (has_small_qk_rec(mask, lim, target, 0, mask, Q)) {
                if (outQ) *outQ = Q;
                return lim;
            }
        }
        return n_mask + 1;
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
    mt19937 rng(12345);
    uniform_real_distribution<double> U(0.0, 1.0);

    cout << "=== SA 1: 2-OKP T01-SQK (2-acyclic & 4-colorable, ori & digons) ===\n";
    long long sa1_evals = 0, sa1_ce = 0;
    int sa1_max_diff = -10;
    for (int n : {5, 6, 7, 8, 9, 10, 11, 12}) {
        for (int mode = 0; mode < 4; ++mode) {
            bool four_col = (mode & 1);
            bool digons = (mode & 2);
            int split = n / 2;
            vector<int> col(n);
            for (int i = 0; i < n; ++i) col[i] = (i * 4) / n;
            vector<pair<int,int>> allowed;
            for (int u = 0; u < n; ++u) {
                for (int v = 0; v < n; ++v) {
                    if (u == v) continue;
                    if (!four_col) {
                        bool same1 = (u < split && v < split);
                        bool same2 = (u >= split && v >= split);
                        if ((same1 || same2) && u > v) continue;
                        allowed.push_back({u, v});
                    } else {
                        if (col[u] == col[v]) continue;
                        allowed.push_back({u, v});
                    }
                }
            }
            uint32_t all = (1u << n) - 1;
            int lim = n / 2;
            for (int rep = 0; rep < 15; ++rep) {
                Digraph D(n);
                for (auto [u, v] : allowed) {
                    if (!digons && (D.out[v] & (1u << u))) continue;
                    if (U(rng) < 0.35) D.add_arc(u, v);
                }
                for (int v = 0; v < n; ++v) {
                    if (D.in[v] == 0) {
                        vector<int> cands;
                        for (auto [u, w] : allowed) if (w == v && (digons || !(D.out[v] & (1u << u)))) cands.push_back(u);
                        if (!cands.empty()) D.add_arc(cands[rng() % cands.size()], v);
                    }
                }
                if (!D.is_source_free(all)) continue;
                auto eval = [&](const Digraph &G) -> int {
                    ++sa1_evals;
                    int worst = -100;
                    for (int t = 0; t < n; ++t) {
                        int sz = G.min_qk_size(all, t);
                        worst = max(worst, sz - lim);
                    }
                    return worst;
                };
                int cur = eval(D);
                if (cur > sa1_max_diff) sa1_max_diff = cur;
                if (cur > 0) {
                    ++sa1_ce;
                    cout << "FOUND T01-SQK CE! n=" << n << " mode=" << mode << " diff=" << cur << "\n";
                    D.print_arcs();
                    return 0;
                }
                for (int step = 0; step < 300; ++step) {
                    auto [u, v] = allowed[rng() % allowed.size()];
                    bool had_uv = (D.out[u] & (1u << v)) != 0;
                    bool had_vu = (D.out[v] & (1u << u)) != 0;
                    if (!digons && !had_uv && had_vu) continue;
                    D.flip_arc(u, v);
                    if (!D.is_source_free(all)) { D.flip_arc(u, v); continue; }
                    int nxt = eval(D);
                    if (nxt > sa1_max_diff) sa1_max_diff = nxt;
                    if (nxt > 0) {
                        ++sa1_ce;
                        cout << "FOUND T01-SQK CE! n=" << n << " mode=" << mode << " diff=" << nxt << "\n";
                        D.print_arcs();
                        return 0;
                    }
                    if (nxt >= cur || U(rng) < 0.08) cur = nxt;
                    else D.flip_arc(u, v);
                }
            }
        }
    }
    cout << "SA 1 done: evals=" << sa1_evals << " max(min_t01_qk - floor(n/2))=" << sa1_max_diff << " CEs=" << sa1_ce << "\n\n";

    cout << "=== SA 2: 2-OKP + 1v Integral SQK (2-acyclic+1v & 4-col+1v, ori & digons) ===\n";
    long long sa2_evals = 0, sa2_ce = 0;
    int sa2_max_diff = -10;
    for (int n : {6, 7, 8, 9, 10, 11, 12, 13}) {
        for (int mode = 0; mode < 4; ++mode) {
            bool four_col = (mode & 1);
            bool digons = (mode & 2);
            int m = n - 1;
            int split = m / 2;
            vector<int> col(m);
            for (int i = 0; i < m; ++i) col[i] = (i * 4) / m;
            vector<pair<int,int>> allowed;
            for (int u = 0; u < n; ++u) {
                for (int v = 0; v < n; ++v) {
                    if (u == v) continue;
                    if (u < m && v < m) {
                        if (!four_col) {
                            bool same1 = (u < split && v < split);
                            bool same2 = (u >= split && v >= split);
                            if ((same1 || same2) && u > v) continue;
                        } else {
                            if (col[u] == col[v]) continue;
                        }
                    }
                    allowed.push_back({u, v});
                }
            }
            uint32_t all = (1u << n) - 1;
            int lim = n / 2;
            for (int rep = 0; rep < 15; ++rep) {
                Digraph D(n);
                for (auto [u, v] : allowed) {
                    if (!digons && (D.out[v] & (1u << u))) continue;
                    if (U(rng) < 0.35) D.add_arc(u, v);
                }
                for (int v = 0; v < n; ++v) {
                    if (D.in[v] == 0) {
                        vector<int> cands;
                        for (auto [u, w] : allowed) if (w == v && (digons || !(D.out[v] & (1u << u)))) cands.push_back(u);
                        if (!cands.empty()) D.add_arc(cands[rng() % cands.size()], v);
                    }
                }
                if (!D.is_source_free(all)) continue;
                auto eval = [&](const Digraph &G) -> int {
                    ++sa2_evals;
                    return G.min_qk_size(all) - lim;
                };
                int cur = eval(D);
                if (cur > sa2_max_diff) sa2_max_diff = cur;
                if (cur > 0) {
                    ++sa2_ce;
                    cout << "FOUND 2-OKP+1v SQK CE! n=" << n << " mode=" << mode << " diff=" << cur << "\n";
                    D.print_arcs();
                    return 0;
                }
                for (int step = 0; step < 400; ++step) {
                    auto [u, v] = allowed[rng() % allowed.size()];
                    bool had_uv = (D.out[u] & (1u << v)) != 0;
                    bool had_vu = (D.out[v] & (1u << u)) != 0;
                    if (!digons && !had_uv && had_vu) continue;
                    D.flip_arc(u, v);
                    if (!D.is_source_free(all)) { D.flip_arc(u, v); continue; }
                    int nxt = eval(D);
                    if (nxt > sa2_max_diff) sa2_max_diff = nxt;
                    if (nxt > 0) {
                        ++sa2_ce;
                        cout << "FOUND 2-OKP+1v SQK CE! n=" << n << " mode=" << mode << " diff=" << nxt << "\n";
                        D.print_arcs();
                        return 0;
                    }
                    if (nxt >= cur || U(rng) < 0.08) cur = nxt;
                    else D.flip_arc(u, v);
                }
            }
        }
    }
    cout << "SA 2 done: evals=" << sa2_evals << " max(min_qk - floor(n/2))=" << sa2_max_diff << " CEs=" << sa2_ce << "\n";
    return 0;
}
