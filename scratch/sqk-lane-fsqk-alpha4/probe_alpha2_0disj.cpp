#include "sqk_common.hpp"
#include <iomanip>

// Collect many 0-disjoint-QK kernel-less alpha(H)=2 sf digraphs (n=9..12) and test:
// (1) max val_FSQK(H+) among 0-disjoint-QK instances
// (2) whether H has a vertex u with NO non-neighbors, or what G_bar looks like
// (3) whether every 0-disjoint-QK instance has a king, etc.

int main() {
    std::mt19937_64 rng(424299);
    int found = 0;
    double max_val_0disj = 0.0;
    int min_kings = 100;
    int max_nonedges = 0;
    int min_nonedges = 100;
    int no_king_0disj = 0;

    for (int digons = 0; digons <= 1; ++digons) {
        for (int n = 8; n <= 12; ++n) {
            for (int trial = 0; trial < 80; ++trial) {
                Digraph H(n);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        int r = rng() % 5;
                        if (r < 2) H.add_arc(u, v);
                        else if (r < 4) H.add_arc(v, u);
                        else if (digons && (rng() % 2 == 0)) { H.add_arc(u, v); H.add_arc(v, u); }
                    }
                auto score = [&](const Digraph& G) -> double {
                    if (!G.is_source_free()) return 1e6;
                    int al = G.alpha();
                    if (al != 2) return 1e4 * std::abs(al - 2);
                    if (G.has_kernel()) return 500.0;
                    auto qks = G.all_qks(2);
                    return (double)count_disjoint_pairs_hplus(G, qks);
                };
                double cur = score(H);
                for (int step = 0; step < 1200; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool huv = H.has_arc(u, v), hvu = H.has_arc(v, u);
                    int mv = rng() % 3;
                    if (mv == 0) {
                        if (huv) H.rem_arc(u, v); else H.add_arc(u, v);
                        if (!digons && H.has_arc(u, v) && H.has_arc(v, u)) H.rem_arc(v, u);
                    } else if (mv == 1) {
                        if (huv) { H.rem_arc(u, v); H.add_arc(v, u); }
                        else if (hvu) { H.rem_arc(v, u); H.add_arc(u, v); }
                        else H.add_arc(u, v);
                    } else {
                        H.rem_arc(u, v); H.rem_arc(v, u);
                    }
                    double nxt = score(H);
                    double temp = 1.5 * (1.0 - (double)step / 1200.0) + 0.05;
                    if (nxt <= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((cur - nxt) / temp)) {
                        cur = nxt;
                        if (cur == 0.0) {
                            ++found;
                            auto qks = H.all_qks(2);
                            double v = val_fsqk_hplus(H, qks);
                            int kings = 0;
                            for (uint32_t q : qks) if (__builtin_popcount(q) == 1) ++kings;
                            int ne = 0;
                            for (int a = 0; a < n; ++a)
                                for (int b = a + 1; b < n; ++b)
                                    if (!H.has_arc(a, b) && !H.has_arc(b, a)) ++ne;
                            if (v > max_val_0disj) max_val_0disj = v;
                            if (kings < min_kings) min_kings = kings;
                            if (kings == 0) ++no_king_0disj;
                            if (ne > max_nonedges) max_nonedges = ne;
                            if (ne < min_nonedges) min_nonedges = ne;
                            if (found <= 8 || v > 0.45) {
                                std::cout << "0-DISJ #" << found << " dig=" << digons << " n=" << n
                                          << " val=" << std::fixed << std::setprecision(5) << v
                                          << " |Q|=" << qks.size() << " kings=" << kings
                                          << " nonedges=" << ne << "\n";
                            }
                            break;
                        }
                    } else {
                        if (huv) H.add_arc(u, v); else H.rem_arc(u, v);
                        if (hvu) H.add_arc(v, u); else H.rem_arc(v, u);
                    }
                }
            }
        }
    }
    std::cout << "SUMMARY: found=" << found << " max_val=" << std::fixed << std::setprecision(5)
              << max_val_0disj << " min_kings=" << min_kings << " no_king_0disj=" << no_king_0disj
              << " nonedges=[" << min_nonedges << "," << max_nonedges << "]\n";
    return 0;
}
