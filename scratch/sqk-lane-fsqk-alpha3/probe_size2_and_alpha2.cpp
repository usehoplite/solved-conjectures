#include "sqk_common.hpp"
#include <iomanip>

// Test 1: Can ANY source-free digraph (arbitrary alpha, n=6..12) have a size-2 QK {0, 1}
//         such that EVERY QK of D intersects {0, 1} (i.e. 0 QKs disjoint from {0, 1})?
// Note: {0, 1} is independent, and we enforce {0, 1} is a QK of D!

int main() {
    std::mt19937_64 rng(9999991ULL);
    std::uniform_real_distribution<double> U(0.0, 1.0);

    for (int n : {6, 7, 8, 9, 10, 11, 12}) {
        int min_disj_from_01 = 1e9, found = 0;
        Digraph best(n);
        int restarts = (n <= 9) ? 150 : 80;
        int steps = (n <= 9) ? 500 : 300;

        for (int r = 0; r < restarts; ++r) {
            Digraph D(n);
            double p = 0.35 + 0.45 * ((r % 5) / 4.0);
            // {0, 1} non-adjacent, make {0, 1} a QK
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (u == 0 && v == 1) continue;
                    if (U(rng) < p) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                }
            if (!D.source_free() || !D.is_qk(3ULL)) continue;

            auto count_disj01 = [&](const Digraph& G) {
                // Count QKs of G disjoint from {0, 1}
                auto qks = G.all_qks();
                int c = 0;
                for (u64 q : qks) if ((q & 3ULL) == 0) ++c;
                return c;
            };

            int cur = count_disj01(D);
            if (cur < min_disj_from_01) { min_disj_from_01 = cur; best = D; }

            for (int st = 0; st < steps; ++st) {
                if (cur == 0) { ++found; best = D; break; }
                int u = rng() % n, v = rng() % (n - 1); if (v >= u) ++v;
                if ((u == 0 && v == 1) || (u == 1 && v == 0)) continue;
                bool hu = D.has_arc(u, v), hv = D.has_arc(v, u);
                int mode = rng() % 4;
                D.remove_arc(u, v); D.remove_arc(v, u);
                if (mode == 1) D.add_arc(u, v);
                else if (mode == 2) D.add_arc(v, u);
                else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }

                if (!D.source_free() || !D.is_qk(3ULL)) {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (hu) D.add_arc(u, v); if (hv) D.add_arc(v, u);
                    continue;
                }
                int nxt = count_disj01(D);
                if (nxt < min_disj_from_01) { min_disj_from_01 = nxt; best = D; }
                double temp = 1.5 * std::pow(0.02, (double)st / steps);
                if (nxt <= cur || U(rng) < std::exp((cur - nxt) / temp)) {
                    cur = nxt;
                } else {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (hu) D.add_arc(u, v); if (hv) D.add_arc(v, u);
                }
            }
            if (found) break;
        }
        std::cout << "[size-2 QK {0,1} n=" << n << "] min_disj_from_01=" << min_disj_from_01
                  << " found0=" << found;
        if (found) {
            auto qx = best.all_qks();
            std::cout << " alpha=" << best.alpha() << " |Q|=" << qx.size()
                      << " disj_all=" << count_disjoint_pairs(qx)
                      << " val=" << solve_fsqk_val(n, qx)
                      << " edges=" << best.edge_list_str();
        }
        std::cout << "\n";
    }
    return 0;
}
