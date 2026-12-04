#include "sqk_common.hpp"
#include <iomanip>
#include <unordered_set>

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
    auto dfs = [&](auto&& self, int idx, int used_colors) -> void {
        if (num_colorings >= limit_col) return;
        if (idx == n) {
            ++num_colorings;
            for (int c = 0; c < 3; ++c) if (C[c]) classes.insert(C[c]);
            return;
        }
        int u = ord[idx];
        int max_c = std::min(2, used_colors);
        for (int c = 0; c <= max_c; ++c) {
            if ((adj[u] & C[c]) == 0) {
                C[c] |= (1ULL << u);
                self(self, idx + 1, std::max(used_colors, c + 1));
                C[c] &= ~(1ULL << u);
            }
        }
    };
    dfs(dfs, 0, 0);
    return std::vector<u64>(classes.begin(), classes.end());
}

std::vector<u64> compute_f12_allcol(const Digraph& D, const std::vector<u64>& classes) {
    u64 full = D.all_mask();
    std::unordered_set<u64> qset;
    for (u64 I : classes) {
        auto k1 = D.kernels_induced(full & ~I);
        for (u64 k : k1) qset.insert(k);
        u64 rest = full & ~D.closed_out(I);
        auto k2 = D.kernels_induced(rest);
        for (u64 k : k2) {
            u64 q = k | (I & ~D.out_of_set(k));
            qset.insert(q);
        }
    }
    return std::vector<u64>(qset.begin(), qset.end());
}

Digraph random_3col_sf(const std::vector<int>& part, double p_edge, double p_digon, std::mt19937_64& rng) {
    int n = (int)part.size();
    std::uniform_real_distribution<double> U(0.0, 1.0);
    for (int attempt = 0; attempt < 200; ++attempt) {
        Digraph D(n);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) {
                if (part[u] == part[v]) continue;
                if (U(rng) < p_edge) {
                    if (U(rng) < p_digon) { D.add_arc(u, v); D.add_arc(v, u); }
                    else if (U(rng) < 0.5) D.add_arc(u, v);
                    else D.add_arc(v, u);
                }
            }
        if (D.source_free()) return D;
    }
    return Digraph(n);
}

int main() {
    std::cout << std::fixed << std::setprecision(6);
    std::mt19937_64 rng(314159265ULL);

    for (int n : {9, 10, 11, 12, 13, 14, 15}) {
        std::vector<int> part(n);
        for (int i = 0; i < n; ++i) part[i] = i % 3;

        int total_eval = 0, unique_eval = 0, nodisj_all = 0, viol_all = 0;
        double max_val_all = 0.0;
        int restarts = (n <= 12) ? 80 : 40;
        int steps = (n <= 12) ? 250 : 120;

        for (int r = 0; r < restarts; ++r) {
            double p_edge = 0.70 + 0.30 * ((r % 4) / 3.0);
            double p_dig = (r % 4 == 0) ? 0.1 : 0.0;
            Digraph D = random_3col_sf(part, p_edge, p_dig, rng);
            if (!D.source_free()) continue;

            int num_col = 0;
            auto cls = all_3col_classes(D, num_col, 30);
            if (num_col > 20) continue;
            auto f12 = compute_f12_allcol(D, cls);
            int disj = count_disjoint_pairs(f12);
            double val = (disj > 0) ? 0.5 : solve_fsqk_val(n, f12);
            double cur_obj = (disj == 0 ? 2.0 + val : 1.0 / (1.0 + disj)) + (num_col == 1 ? 0.05 : 0.0);
            ++total_eval;
            if (num_col == 1) ++unique_eval;
            if (disj == 0) {
                ++nodisj_all;
                if (val > max_val_all) max_val_all = val;
                if (val > 0.5 + 1e-7) {
                    ++viol_all;
                    std::cout << "F12_ALLCOL VIOLATION n=" << n << " num_col=" << num_col
                              << " |F12|=" << f12.size() << " val=" << val
                              << " edges=" << D.edge_list_str() << "\n";
                }
            }

            for (int st = 0; st < steps; ++st) {
                int u = rng() % n, v = rng() % n;
                if (part[u] == part[v]) continue;
                bool had_uv = D.has_arc(u, v), had_vu = D.has_arc(v, u);
                int mode = rng() % (p_dig > 0 ? 4 : 3);
                D.remove_arc(u, v); D.remove_arc(v, u);
                if (mode == 1) D.add_arc(u, v);
                else if (mode == 2) D.add_arc(v, u);
                else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }

                if (!D.source_free()) {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (had_uv) D.add_arc(u, v);
                    if (had_vu) D.add_arc(v, u);
                    continue;
                }
                int nc2 = 0;
                auto cls2 = all_3col_classes(D, nc2, 10);
                if (nc2 >= 10) {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (had_uv) D.add_arc(u, v);
                    if (had_vu) D.add_arc(v, u);
                    continue;
                }
                auto f2 = compute_f12_allcol(D, cls2);
                int disj2 = count_disjoint_pairs(f2);
                double val2 = (disj2 > 0) ? 0.5 : solve_fsqk_val(n, f2);
                double nxt_obj = (disj2 == 0 ? 2.0 + val2 : 1.0 / (1.0 + disj2)) + (nc2 == 1 ? 0.05 : 0.0);
                ++total_eval;
                if (nc2 == 1) ++unique_eval;

                if (disj2 == 0) {
                    ++nodisj_all;
                    if (val2 > max_val_all) max_val_all = val2;
                    if (val2 > 0.5 + 1e-7) {
                        ++viol_all;
                        std::cout << "F12_ALLCOL VIOLATION n=" << n << " num_col=" << nc2
                                  << " |F12|=" << f2.size() << " val=" << val2
                                  << " edges=" << D.edge_list_str() << "\n";
                    } else {
                        std::cout << "F12_ALLCOL NODISJ (val<=1/2) n=" << n << " num_col=" << nc2
                                  << " |F12|=" << f2.size() << " val=" << val2
                                  << " edges=" << D.edge_list_str() << "\n";
                    }
                }
                double temp = 0.05 * std::pow(0.05, (double)st / steps);
                if (nxt_obj >= cur_obj || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((nxt_obj - cur_obj) / temp)) {
                    cur_obj = nxt_obj;
                } else {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (had_uv) D.add_arc(u, v);
                    if (had_vu) D.add_arc(v, u);
                }
            }
        }
        std::cout << "[3col SA n=" << n << "] evals=" << total_eval << " unique=" << unique_eval
                  << " nodisj(F12_allcol)=" << nodisj_all << " viol=" << viol_all
                  << " max_val(nodisj)=" << max_val_all << "\n";
    }
    return 0;
}
