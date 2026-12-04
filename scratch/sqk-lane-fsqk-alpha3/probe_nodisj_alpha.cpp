#include "sqk_common.hpp"
#include <iomanip>

int main() {
    std::mt19937_64 rng(1234567);
    std::uniform_real_distribution<double> U(0.0, 1.0);
    for (int n : {7, 8, 9, 10}) {
        int min_alpha = 99, found = 0;
        Digraph best(n);
        for (int r = 0; r < 300; ++r) {
            Digraph D(n);
            double p = 0.25 + 0.55 * ((r % 5) / 4.0);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (U(rng) < p) {
                        if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                    }
            if (!D.source_free()) continue;
            auto qks = D.all_qks();
            int cur_d = count_disjoint_pairs(qks);
            int cur_a = D.alpha();
            double cur_E = 5.0 * cur_d + (cur_d == 0 ? 1.0 * cur_a : 0.2 * cur_a);
            for (int st = 0; st < 600; ++st) {
                if (cur_d == 0) {
                    ++found;
                    if (cur_a < min_alpha) { min_alpha = cur_a; best = D; }
                }
                int u = rng() % n, v = rng() % (n - 1); if (v >= u) ++v;
                bool hu = D.has_arc(u, v), hv = D.has_arc(v, u);
                int mode = rng() % 3;
                D.remove_arc(u, v); D.remove_arc(v, u);
                if (mode == 1) D.add_arc(u, v); else if (mode == 2) D.add_arc(v, u);
                if (!D.source_free()) {
                    D.remove_arc(u,v); D.remove_arc(v,u);
                    if(hu) D.add_arc(u,v); if(hv) D.add_arc(v,u);
                    continue;
                }
                int nd = count_disjoint_pairs(D.all_qks());
                int na = D.alpha();
                double nxt_E = 5.0 * nd + (nd == 0 ? 1.0 * na : 0.2 * na);
                double temp = 1.5 * std::pow(0.02, (double)st / 600.0);
                if (nxt_E <= cur_E || U(rng) < std::exp((cur_E - nxt_E) / temp)) {
                    cur_d = nd; cur_a = na; cur_E = nxt_E;
                } else {
                    D.remove_arc(u,v); D.remove_arc(v,u);
                    if(hu) D.add_arc(u,v); if(hv) D.add_arc(v,u);
                }
            }
        }
        std::cout << "n=" << n << " found_nodisj=" << found << " min_alpha=" << min_alpha;
        if (found) {
            auto qx = best.all_qks();
            std::cout << " |Q|=" << qx.size() << " val=" << solve_fsqk_val(n, qx)
                      << " edges=" << best.edge_list_str();
        }
        std::cout << "\n";
    }
}
