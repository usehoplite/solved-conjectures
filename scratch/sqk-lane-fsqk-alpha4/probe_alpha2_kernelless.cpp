#include "sqk_common.hpp"
#include <iomanip>

int main() {
    std::mt19937_64 rng(777333);
    std::cout << "=== Target 3: Kernel-less alpha(H)=2 on H+ (n=5..12) ===\n";
    int total_evals = 0;
    int violations = 0;
    int nodisj_hits = 0;

    for (int digons = 0; digons <= 1; ++digons) {
        for (int n = 5; n <= 12; ++n) {
            double max_val = 0.0;
            int min_disj = 1e9;
            Digraph best_H;
            bool has_best = false;
            int trials = (n <= 9) ? 30 : 20;
            int steps = (n <= 9) ? 1000 : 700;
            for (int trial = 0; trial < trials; ++trial) {
                Digraph H(n);
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        int r = rng() % 5;
                        if (r < 2) H.add_arc(u, v);
                        else if (r < 4) H.add_arc(v, u);
                        else if (digons && (rng() % 2 == 0)) { H.add_arc(u, v); H.add_arc(v, u); }
                    }
                }
                auto eval = [&](const Digraph& G, double& out_val, int& out_disj) -> double {
                    if (!G.is_source_free()) return -1e6;
                    int al = G.alpha();
                    if (al != 2) return -1e4 * std::abs(al - 2);
                    if (G.has_kernel()) return -500.0;
                    auto qks = G.all_qks(2);
                    if (qks.empty()) return -1e5;
                    out_disj = count_disjoint_pairs_hplus(G, qks);
                    out_val = val_fsqk_hplus(G, qks);
                    return out_val - 0.02 * std::log(1.0 + out_disj);
                };

                double cur_v = 0.0; int cur_d = 1000;
                double cur = eval(H, cur_v, cur_d);
                for (int step = 0; step < steps; ++step) {
                    ++total_evals;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool had_uv = H.has_arc(u, v);
                    bool had_vu = H.has_arc(v, u);
                    int move = rng() % 3;
                    if (move == 0) {
                        if (had_uv) H.rem_arc(u, v); else H.add_arc(u, v);
                        if (!digons && H.has_arc(u, v) && H.has_arc(v, u)) H.rem_arc(v, u);
                    } else if (move == 1) {
                        if (had_uv) { H.rem_arc(u, v); H.add_arc(v, u); }
                        else if (had_vu) { H.rem_arc(v, u); H.add_arc(u, v); }
                        else H.add_arc(u, v);
                    } else {
                        H.rem_arc(u, v); H.rem_arc(v, u);
                    }
                    double nxt_v = 0.0; int nxt_d = 1000;
                    double nxt = eval(H, nxt_v, nxt_d);
                    double temp = 0.12 * (1.0 - (double)step / steps) + 0.005;
                    if (nxt >= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((nxt - cur) / temp)) {
                        cur = nxt; cur_v = nxt_v; cur_d = nxt_d;
                        if (cur > -100.0) {
                            if (cur_v > max_val + 1e-6 || (std::abs(cur_v - max_val) < 1e-6 && cur_d < min_disj)) {
                                max_val = cur_v;
                                min_disj = std::min(min_disj, cur_d);
                                best_H = H;
                                has_best = true;
                            }
                            if (cur_d < min_disj) min_disj = cur_d;
                            if (cur_d == 0) ++nodisj_hits;
                            if (cur_v > 0.5 + 1e-6) {
                                ++violations;
                                std::cout << "VIOLATION H+! val=" << cur_v << " ";
                                H.print_arcs();
                                std::cout << "\n";
                            }
                        }
                    } else {
                        if (had_uv) H.add_arc(u, v); else H.rem_arc(u, v);
                        if (had_vu) H.add_arc(v, u); else H.rem_arc(v, u);
                    }
                }
            }
            std::cout << "digons=" << digons << " n=" << n << " max_val=" << std::fixed << std::setprecision(4)
                      << max_val << " min_disj_H+=" << min_disj;
            if (has_best && (min_disj == 0 || max_val > 0.49)) {
                auto qks = best_H.all_qks(2);
                int kings = 0;
                for (uint32_t q : qks) if (__builtin_popcount(q) == 1) ++kings;
                std::cout << " (|Q|=" << qks.size() << " kings=" << kings << ") ";
                best_H.print_arcs();
            }
            std::cout << "\n";
        }
    }
    std::cout << "Total evals=" << total_evals << " violations=" << violations << " nodisj_hits=" << nodisj_hits << "\n";
    return 0;
}
