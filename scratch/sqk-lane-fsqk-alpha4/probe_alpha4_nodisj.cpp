#include "sqk_common.hpp"
#include <iomanip>

// Dedicated SA for alpha(D) <= 4 source-free digraphs with 0 disjoint QKs (n=7..13).
// Also tests specific constructions like C_3 blowups, Paley_7+ modifications, etc.

int main() {
    std::mt19937_64 rng(555777);
    std::cout << "=== Dedicated SA for alpha(D)<=4 with 0 disjoint QKs (n=7..13) ===\n";
    int hits = 0;
    for (int digons = 0; digons <= 1; ++digons) {
        for (int n = 7; n <= 13; ++n) {
            int best_disj_ns = 1e9;
            int found_ns = 0;
            int trials = (n <= 10) ? 40 : 25;
            int steps = (n <= 10) ? 1800 : 1000;
            for (int trial = 0; trial < trials; ++trial) {
                Digraph D(n);
                // Initialize with C_3 or C_5 blowup (small == 0) + random perturbations
                int kparts = (trial % 2 == 0) ? 3 : 5;
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v) {
                        int pu = u % kparts, pv = v % kparts;
                        if (kparts == 3 && (pu + 1) % 3 == pv) D.add_arc(u, v);
                        if (kparts == 5 && ((pv - pu + 5) % 5 == 1 || (pv - pu + 5) % 5 == 2)) D.add_arc(u, v);
                    }
                for (int k = 0; k < n; ++k) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v) {
                        if (D.has_arc(u, v)) D.rem_arc(u, v); else D.add_arc(u, v);
                        if (!digons && D.has_arc(u, v) && D.has_arc(v, u)) D.rem_arc(v, u);
                    }
                }
                auto score = [&](const Digraph& G, int& out_small, int& out_disj) -> double {
                    out_small = 1000; out_disj = 1000;
                    if (!G.is_source_free()) return 1e6;
                    int al = G.alpha();
                    if (al > 4) return 1e4 * (al - 4);
                    auto qks = G.all_qks(4);
                    if (qks.empty()) return 1e5;
                    out_small = 0;
                    for (uint32_t q : qks) if (__builtin_popcount(q) <= 2) ++out_small;
                    out_disj = G.count_disjoint_pairs(qks);
                    return (double)out_disj + 80.0 * out_small;
                };
                int cs = 0, cd = 0;
                double cur = score(D, cs, cd);
                for (int step = 0; step < steps; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
                    if (huv) D.rem_arc(u, v); else D.add_arc(u, v);
                    if (!digons && D.has_arc(u, v) && D.has_arc(v, u)) D.rem_arc(v, u);
                    int ns = 0, nd = 0;
                    double nxt = score(D, ns, nd);
                    double temp = 3.0 * (1.0 - (double)step / steps) + 0.05;
                    if (nxt <= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((cur - nxt) / temp)) {
                        cur = nxt; cs = ns; cd = nd;
                        if (cur < 500.0 && cs == 0) {
                            ++found_ns;
                            if (cd < best_disj_ns) best_disj_ns = cd;
                            if (cd == 0) {
                                ++hits;
                                auto qks = D.all_qks(4);
                                std::cout << "FOUND ALPHA<=4 0-DISJ! digons=" << digons << " n=" << n
                                          << " alpha=" << D.alpha() << " |Q|=" << qks.size()
                                          << " val=" << std::fixed << std::setprecision(5) << val_fsqk(D, qks) << " ";
                                D.print_arcs(); std::cout << "\n";
                                break;
                            }
                        }
                    } else {
                        if (huv) D.add_arc(u, v); else D.rem_arc(u, v);
                        if (hvu) D.add_arc(v, u); else D.rem_arc(v, u);
                    }
                }
            }
            std::cout << "digons=" << digons << " n=" << n << " found_nosmall=" << found_ns
                      << " min_disj(small==0)=" << (best_disj_ns < 1e8 ? best_disj_ns : -1) << "\n";
        }
    }
    std::cout << "Total 0-disj hits=" << hits << "\n";
    return 0;
}
