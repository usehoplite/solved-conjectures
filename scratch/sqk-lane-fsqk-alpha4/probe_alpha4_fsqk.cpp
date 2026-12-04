#include "sqk_common.hpp"
#include <iomanip>

int main() {
    std::mt19937_64 rng(991122);
    std::cout << "=== Target 2: SA on alpha(D)<=4 sf digraphs (n=6..13) ===\n";
    int total_evals = 0;
    int violations = 0;
    int nodisj_hits = 0;

    for (int digons = 0; digons <= 1; ++digons) {
        for (int n = 6; n <= 13; ++n) {
            double max_val = 0.0;
            int min_disj = 1e9;
            int trials = (n <= 10) ? 25 : 15;
            int steps = (n <= 10) ? 1000 : 600;
            for (int trial = 0; trial < trials; ++trial) {
                Digraph D(n);
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        int r = rng() % 3;
                        if (r == 0) D.add_arc(u, v);
                        else if (r == 1) D.add_arc(v, u);
                        else if (digons && (rng() % 4 == 0)) { D.add_arc(u, v); D.add_arc(v, u); }
                    }
                }
                auto eval = [&](const Digraph& G, double& out_val, int& out_disj) -> double {
                    if (!G.is_source_free()) return -1e6;
                    int al = G.alpha();
                    if (al > 4) return -1e4 * (al - 4);
                    auto qks = G.all_qks(4);
                    if (qks.empty()) return -1e5;
                    out_disj = G.count_disjoint_pairs(qks);
                    out_val = (out_disj > 0 && qks.size() > 25) ? 0.5 : val_fsqk(G, qks);
                    if (out_disj == 0) out_val = val_fsqk(G, qks);
                    return out_val - 0.03 * std::log(1.0 + out_disj);
                };

                double cur_v = 0.0; int cur_d = 1000;
                double cur = eval(D, cur_v, cur_d);
                for (int step = 0; step < steps; ++step) {
                    ++total_evals;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool had_uv = D.has_arc(u, v);
                    bool had_vu = D.has_arc(v, u);
                    if (had_uv) D.rem_arc(u, v); else D.add_arc(u, v);
                    if (!digons && D.has_arc(u, v) && D.has_arc(v, u)) D.rem_arc(v, u);

                    double nxt_v = 0.0; int nxt_d = 1000;
                    double nxt = eval(D, nxt_v, nxt_d);
                    double temp = 0.15 * (1.0 - (double)step / steps) + 0.005;
                    if (nxt >= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((nxt - cur) / temp)) {
                        cur = nxt; cur_v = nxt_v; cur_d = nxt_d;
                        if (cur > -100.0) {
                            if (cur_v > max_val) max_val = cur_v;
                            if (cur_d < min_disj) min_disj = cur_d;
                            if (cur_d == 0) {
                                ++nodisj_hits;
                                auto qks = D.all_qks(4);
                                double vf = val_fsqk(D, qks);
                                if (vf > max_val) max_val = vf;
                                std::cout << "ALPHA<=4 0-DISJ! digons=" << digons << " n=" << n
                                          << " alpha=" << D.alpha() << " |Q|=" << qks.size()
                                          << " val=" << std::fixed << std::setprecision(5) << vf << " ";
                                D.print_arcs();
                                std::cout << "\n";
                            }
                            if (cur_v > 0.5 + 1e-6) {
                                ++violations;
                                std::cout << "VIOLATION! val=" << cur_v << " ";
                                D.print_arcs();
                                std::cout << "\n";
                            }
                        }
                    } else {
                        if (had_uv) D.add_arc(u, v); else D.rem_arc(u, v);
                        if (had_vu) D.add_arc(v, u); else D.rem_arc(v, u);
                    }
                }
            }
            std::cout << "digons=" << digons << " n=" << n << " max_val=" << std::fixed << std::setprecision(4)
                      << max_val << " min_disj=" << min_disj << "\n";
        }
    }
    std::cout << "Total evals=" << total_evals << " violations=" << violations << " nodisj_hits=" << nodisj_hits << "\n";
    return 0;
}
