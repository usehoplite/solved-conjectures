#include "sqk_common.hpp"
#include <iomanip>

// Actively minimize disj(Q(D)) on source-free alpha(D) <= 3 digraphs (n = 5..12)
// to test whether ANY alpha(D) <= 3 source-free digraph has 0 disjoint QKs!
Digraph random_alpha3_sf(int n, double p_digon, double p_nonedge, std::mt19937_64& rng) {
    std::uniform_real_distribution<double> U(0.0, 1.0);
    Digraph D(n);
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v) {
            if (U(rng) < 0.5) D.add_arc(u, v);
            else D.add_arc(v, u);
        }
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            if (U(rng) < p_digon) { D.add_arc(u, v); D.add_arc(v, u); }
    std::vector<std::pair<int,int>> pairs;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            pairs.push_back({u, v});
    std::shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [u, v] : pairs) {
        if (U(rng) < p_nonedge) {
            bool hu = D.has_arc(u, v), hv = D.has_arc(v, u);
            D.remove_arc(u, v); D.remove_arc(v, u);
            if (!D.source_free() || !D.alpha_le(3)) {
                if (hu) D.add_arc(u, v);
                if (hv) D.add_arc(v, u);
            }
        }
    }
    return D;
}

int main() {
    std::cout << std::fixed << std::setprecision(6);
    std::mt19937_64 rng(42424242ULL);

    for (int n : {5, 6, 7, 8, 9, 10, 11, 12}) {
        int min_disj = 1e9, nodisj_cnt = 0, total_eval = 0, viol = 0;
        double best_val_nodisj = 0.0;
        Digraph best_ex(n);
        int restarts = (n <= 9) ? 150 : 80;
        int steps = (n <= 9) ? 600 : 350;

        for (int r = 0; r < restarts; ++r) {
            double p_dig = (r % 3 == 0) ? 0.15 : 0.0;
            double p_ne  = 0.30 + 0.65 * ((r % 5) / 4.0);
            Digraph D = random_alpha3_sf(n, p_dig, p_ne, rng);
            if (!D.source_free() || !D.alpha_le(3)) continue;

            auto qks = D.all_qks(3);
            int cur_d = count_disjoint_pairs(qks);
            ++total_eval;
            if (cur_d < min_disj) { min_disj = cur_d; best_ex = D; }
            if (cur_d == 0) {
                ++nodisj_cnt;
                double v = solve_fsqk_val(n, qks);
                if (v > best_val_nodisj) best_val_nodisj = v;
                if (v > 0.5 + 1e-7) ++viol;
            }

            for (int st = 0; st < steps; ++st) {
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) ++v;
                bool hu = D.has_arc(u, v), hv = D.has_arc(v, u);
                int mode = rng() % (p_dig > 0 ? 4 : 3);
                D.remove_arc(u, v); D.remove_arc(v, u);
                if (mode == 1) D.add_arc(u, v);
                else if (mode == 2) D.add_arc(v, u);
                else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }

                if (!D.source_free() || !D.alpha_le(3)) {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (hu) D.add_arc(u, v);
                    if (hv) D.add_arc(v, u);
                    continue;
                }
                auto q2 = D.all_qks(3);
                int nxt_d = count_disjoint_pairs(q2);
                ++total_eval;
                if (nxt_d < min_disj) { min_disj = nxt_d; best_ex = D; }
                if (nxt_d == 0) {
                    ++nodisj_cnt;
                    double v = solve_fsqk_val(n, q2);
                    if (v > best_val_nodisj) best_val_nodisj = v;
                    if (v > 0.5 + 1e-7) {
                        ++viol;
                        std::cout << "VIOLATION n=" << n << " val=" << v << " edges=" << D.edge_list_str() << "\n";
                    }
                }
                double temp = 1.5 * std::pow(0.03, (double)st / steps);
                if (nxt_d <= cur_d || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((cur_d - nxt_d) / temp)) {
                    cur_d = nxt_d;
                } else {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (hu) D.add_arc(u, v);
                    if (hv) D.add_arc(v, u);
                }
            }
        }
        auto qx = best_ex.all_qks(3);
        std::cout << "[alpha<=3 min-disj n=" << n << "] evals=" << total_eval
                  << " min_disj=" << min_disj << " nodisj_hits=" << nodisj_cnt
                  << " best_val_nodisj=" << best_val_nodisj << " viol=" << viol
                  << " (best |Q|=" << qx.size() << " val=" << solve_fsqk_val(n, qx) << ")\n";
        if (min_disj == 0) {
            std::cout << "  WITNESS n=" << n << " alpha=" << best_ex.alpha()
                      << " edges=" << best_ex.edge_list_str() << "\n";
        }
    }
    return 0;
}
