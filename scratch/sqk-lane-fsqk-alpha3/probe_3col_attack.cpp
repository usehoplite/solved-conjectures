#include "sqk_common.hpp"
#include <iomanip>
#include <unordered_set>

// Two-stage attack on F12_allcol:
// Stage A: Find F12_fixed failures (disj(F12_fixed) == 0) on n=9..15 with various partition sizes,
//          then check if adding cross-part arcs can kill all alternative 3-colorings while keeping disj(F12_fixed) == 0!
// Stage B: Direct SA minimizing disj(F12_allcol) across diverse partition sizes (unbalanced & balanced).

std::vector<u64> all_3col_classes(const Digraph& D, int& num_colorings, int limit_col = 200) {
    int n = D.n;
    std::vector<u64> adj(n, 0);
    for (int u = 0; u < n; ++u) adj[u] = D.out[u] | D.in[u];
    std::unordered_set<u64> classes;
    num_colorings = 0;
    std::vector<int> ord(n);
    std::iota(ord.begin(), ord.end(), 0);
    std::sort(ord.begin(), ord.end(), [&](int a, int b) {
        return __builtin_popcountll(adj[a]) > __builtin_popcountll(adj[b]);
    });
    u64 C[3] = {0, 0, 0};
    auto dfs = [&](auto&& self, int idx, int used) -> void {
        if (num_colorings >= limit_col) return;
        if (idx == n) {
            ++num_colorings;
            for (int c = 0; c < 3; ++c) if (C[c]) classes.insert(C[c]);
            return;
        }
        int u = ord[idx];
        int max_c = std::min(2, used);
        for (int c = 0; c <= max_c; ++c) {
            if ((adj[u] & C[c]) == 0) {
                C[c] |= (1ULL << u);
                self(self, idx + 1, std::max(used, c + 1));
                C[c] &= ~(1ULL << u);
            }
        }
    };
    dfs(dfs, 0, 0);
    return std::vector<u64>(classes.begin(), classes.end());
}

std::vector<u64> compute_f12(const Digraph& D, const std::vector<u64>& classes) {
    u64 full = D.all_mask();
    std::unordered_set<u64> qset;
    for (u64 I : classes) {
        for (u64 k : D.kernels_induced(full & ~I)) qset.insert(k);
        u64 rest = full & ~D.closed_out(I);
        for (u64 k : D.kernels_induced(rest)) qset.insert(k | (I & ~D.out_of_set(k)));
    }
    return std::vector<u64>(qset.begin(), qset.end());
}

int main() {
    std::cout << std::fixed << std::setprecision(6);
    std::mt19937_64 rng(271828182ULL);

    std::vector<std::vector<int>> shapes = {
        {3,3,3}, {2,3,4}, {3,3,4}, {2,4,4}, {3,4,4}, {4,4,4},
        {3,4,5}, {4,4,5}, {4,5,5}, {5,5,5}
    };

    for (auto& sh : shapes) {
        int n = sh[0] + sh[1] + sh[2];
        std::vector<int> part;
        u64 fixed_cls[3] = {0, 0, 0};
        for (int c = 0; c < 3; ++c)
            for (int k = 0; k < sh[c]; ++k) {
                fixed_cls[c] |= (1ULL << part.size());
                part.push_back(c);
            }
        std::vector<u64> fcls = {fixed_cls[0], fixed_cls[1], fixed_cls[2]};

        int fixed_nodisj = 0, all_nodisj = 0, min_disj_all = 1e9, min_col_on_fixed_fail = 1e9;
        int total_eval = 0;
        Digraph best_all_ex(n);
        bool found_all_fail = false;

        int restarts = (n <= 12) ? 80 : 40;
        int steps = (n <= 12) ? 400 : 250;

        for (int r = 0; r < restarts; ++r) {
            // Start from medium density 0.4..0.85, oriented or with digons
            double p_edge = 0.40 + 0.50 * ((r % 6) / 5.0);
            double p_dig = (r % 5 == 0) ? 0.1 : 0.0;
            std::uniform_real_distribution<double> U(0.0, 1.0);
            Digraph D(n);
            for (int att = 0; att < 200; ++att) {
                D = Digraph(n);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (part[u] == part[v]) continue;
                        if (U(rng) < p_edge) {
                            if (U(rng) < p_dig) { D.add_arc(u, v); D.add_arc(v, u); }
                            else if (U(rng) < 0.5) D.add_arc(u, v);
                            else D.add_arc(v, u);
                        }
                    }
                if (D.source_free()) break;
            }
            if (!D.source_free()) continue;

            // Minimize: 10 * disj(F12_fixed) + num_colorings (jointly pushing both to 0 and 1!)
            auto eval_state = [&](const Digraph& G, int& df, int& nc, int& da) -> double {
                auto f_fix = compute_f12(G, fcls);
                df = count_disjoint_pairs(f_fix);
                nc = 0;
                auto acls = all_3col_classes(G, nc, 40);
                if (df == 0) {
                    auto f_all = compute_f12(G, acls);
                    da = count_disjoint_pairs(f_all);
                } else {
                    da = df;
                }
                // Joint energy to minimize
                return 5.0 * df + 0.4 * (nc - 1) + 20.0 * (df == 0 ? da : 0);
            };

            int df, nc, da;
            double cur_E = eval_state(D, df, nc, da);
            ++total_eval;

            for (int st = 0; st < steps; ++st) {
                int u = rng() % n, v = rng() % n;
                if (part[u] == part[v]) continue;
                bool hu = D.has_arc(u, v), hv = D.has_arc(v, u);
                int mode = rng() % (p_dig > 0 ? 4 : 3);
                D.remove_arc(u, v); D.remove_arc(v, u);
                if (mode == 1) D.add_arc(u, v);
                else if (mode == 2) D.add_arc(v, u);
                else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }

                if (!D.source_free()) {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (hu) D.add_arc(u, v);
                    if (hv) D.add_arc(v, u);
                    continue;
                }
                int df2, nc2, da2;
                double nxt_E = eval_state(D, df2, nc2, da2);
                ++total_eval;

                if (df2 == 0) {
                    ++fixed_nodisj;
                    if (nc2 < min_col_on_fixed_fail) min_col_on_fixed_fail = nc2;
                    if (da2 < min_disj_all) { min_disj_all = da2; best_all_ex = D; }
                    if (da2 == 0) {
                        ++all_nodisj;
                        found_all_fail = true;
                        int nc3 = 0;
                        auto acls3 = all_3col_classes(D, nc3, 200);
                        auto fall3 = compute_f12(D, acls3);
                        double val3 = solve_fsqk_val(n, fall3);
                        std::cout << "!!! F12_ALLCOL FAIL shape=(" << sh[0] << "," << sh[1] << "," << sh[2]
                                  << ") nc=" << nc3 << " |F12|=" << fall3.size() << " val=" << val3
                                  << " edges=" << D.edge_list_str() << "\n";
                        break;
                    }
                }
                double temp = 2.0 * std::pow(0.02, (double)st / steps);
                if (nxt_E <= cur_E || U(rng) < std::exp((cur_E - nxt_E) / temp)) {
                    cur_E = nxt_E;
                } else {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (hu) D.add_arc(u, v);
                    if (hv) D.add_arc(v, u);
                }
            }
            if (found_all_fail) break;
        }
        std::cout << "[shape=(" << sh[0] << "," << sh[1] << "," << sh[2] << ") n=" << n << "] evals=" << total_eval
                  << " fixed_fail=" << fixed_nodisj << " min_col_on_fixfail=" << (min_col_on_fixed_fail < 1e8 ? min_col_on_fixed_fail : -1)
                  << " min_disj_all=" << (min_disj_all < 1e8 ? min_disj_all : -1)
                  << " all_fail=" << all_nodisj << "\n";
    }
    return 0;
}
