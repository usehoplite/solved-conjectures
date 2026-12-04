#include "sqk_common.hpp"
#include <iomanip>

// Check:
// (A) In alpha(D) <= 3 sf digraphs, can EVEN ONE size-3 QK {0,1,2} have NO disjoint QK?
// (B) In alpha(D) <= 4 sf digraphs, can a size-4 QK {0,1,2,3} have a triple {1,2,3} with NO avoiding QK (and no QK of size <= 2)?

int main() {
    std::mt19937_64 rng(1357911);

    std::cout << "=== (A) Single size-3 QK {0,1,2} with NO disjoint QK in alpha(D)<=3 ===\n";
    for (int digons = 0; digons <= 1; ++digons) {
        for (int n = 6; n <= 12; ++n) {
            int best_avoid = 1e9;
            int hits = 0;
            Digraph hit_D;
            for (int trial = 0; trial < 40; ++trial) {
                Digraph D(n);
                // Initialize with Lemma 3: 3->0, 4->1, 5->2, 3->4->5->3
                D.add_arc(3, 0); D.add_arc(4, 1); D.add_arc(5, 2);
                D.add_arc(3, 4); D.add_arc(4, 5); D.add_arc(5, 3);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (u < 3 && v < 3) continue;
                        if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
                        int r = rng() % 3;
                        if (r == 0) D.add_arc(u, v);
                        else if (r == 1) D.add_arc(v, u);
                        else if (digons && (rng() % 3 == 0)) { D.add_arc(u, v); D.add_arc(v, u); }
                    }
                auto score = [&](const Digraph& G) -> double {
                    if (!G.is_source_free()) return 1e6;
                    int al = G.alpha();
                    if (al > 3) return 1e4 * (al - 3);
                    if (!G.is_qk(0b111u)) return 5000.0;
                    auto qks = G.all_qks(3);
                    int av = 0;
                    for (uint32_t q : qks) if ((q & 0b111u) == 0) ++av;
                    return (double)av;
                };
                double cur = score(D);
                for (int step = 0; step < 1200; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || (u < 3 && v < 3)) continue;
                    bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
                    if (huv) D.rem_arc(u, v); else D.add_arc(u, v);
                    if (!digons && D.has_arc(u, v) && D.has_arc(v, u)) D.rem_arc(v, u);
                    double nxt = score(D);
                    double temp = 1.5 * (1.0 - (double)step / 1200.0) + 0.05;
                    if (nxt <= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((cur - nxt) / temp)) {
                        cur = nxt;
                        if (cur < 4000.0 && (int)cur < best_avoid) {
                            best_avoid = (int)cur;
                            if (best_avoid == 0) { ++hits; hit_D = D; break; }
                        }
                    } else {
                        if (huv) D.add_arc(u, v); else D.rem_arc(u, v);
                        if (hvu) D.add_arc(v, u); else D.rem_arc(v, u);
                    }
                }
                if (hits > 0) break;
            }
            std::cout << "digons=" << digons << " n=" << n << " min_avoid({0,1,2})=" << best_avoid;
            if (hits > 0) {
                auto qks = hit_D.all_qks(3);
                int small = 0;
                for (uint32_t q : qks) if (__builtin_popcount(q) <= 2) ++small;
                std::cout << " HIT! |Q|=" << qks.size() << " small=" << small
                          << " disj=" << hit_D.count_disjoint_pairs(qks) << " ";
                hit_D.print_arcs();
            }
            std::cout << "\n";
        }
    }

    std::cout << "\n=== (B) Size-4 QK {0,1,2,3} with triple {1,2,3} having NO avoiding QK in alpha(D)<=4 ===\n";
    for (int digons = 0; digons <= 1; ++digons) {
        for (int n = 7; n <= 12; ++n) {
            int best_avoid = 1e9;
            int best_avoid_nosmall = 1e9;
            Digraph hit_D;
            bool hit_ns = false;
            for (int trial = 0; trial < 40; ++trial) {
                Digraph D(n);
                D.add_arc(4, 1); D.add_arc(5, 2); D.add_arc(6, 3);
                D.add_arc(4, 5); D.add_arc(5, 6); D.add_arc(6, 4);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (u < 4 && v < 4) continue;
                        if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
                        int r = rng() % 3;
                        if (r == 0) D.add_arc(u, v);
                        else if (r == 1) D.add_arc(v, u);
                        else if (digons && (rng() % 3 == 0)) { D.add_arc(u, v); D.add_arc(v, u); }
                    }
                auto score = [&](const Digraph& G, int& out_av, int& out_small) -> double {
                    out_av = 1000; out_small = 1000;
                    if (!G.is_source_free()) return 1e6;
                    int al = G.alpha();
                    if (al > 4) return 1e4 * (al - 4);
                    if (!G.is_qk(0b1111u)) return 5000.0;
                    auto qks = G.all_qks(4);
                    out_av = 0; out_small = 0;
                    for (uint32_t q : qks) {
                        if ((q & 0b1110u) == 0) ++out_av;
                        if (__builtin_popcount(q) <= 2) ++out_small;
                    }
                    return (double)out_av + 10.0 * out_small;
                };
                int ca = 0, cs = 0;
                double cur = score(D, ca, cs);
                for (int step = 0; step < 1200; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || (u < 4 && v < 4)) continue;
                    bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
                    if (huv) D.rem_arc(u, v); else D.add_arc(u, v);
                    if (!digons && D.has_arc(u, v) && D.has_arc(v, u)) D.rem_arc(v, u);
                    int na = 0, ns = 0;
                    double nxt = score(D, na, ns);
                    double temp = 1.5 * (1.0 - (double)step / 1200.0) + 0.05;
                    if (nxt <= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((cur - nxt) / temp)) {
                        cur = nxt; ca = na; cs = ns;
                        if (cur < 4000.0) {
                            if (ca < best_avoid) best_avoid = ca;
                            if (cs == 0 && ca < best_avoid_nosmall) {
                                best_avoid_nosmall = ca;
                                if (ca == 0) { hit_ns = true; hit_D = D; break; }
                            }
                        }
                    } else {
                        if (huv) D.add_arc(u, v); else D.rem_arc(u, v);
                        if (hvu) D.add_arc(v, u); else D.rem_arc(v, u);
                    }
                }
                if (hit_ns) break;
            }
            std::cout << "digons=" << digons << " n=" << n
                      << " min_av=" << best_avoid
                      << " min_av(small==0)=" << (best_avoid_nosmall < 1e8 ? best_avoid_nosmall : -1);
            if (hit_ns) {
                auto qks = hit_D.all_qks(4);
                std::cout << " HIT_NS! disj=" << hit_D.count_disjoint_pairs(qks)
                          << " val=" << std::fixed << std::setprecision(4) << val_fsqk(hit_D, qks) << " ";
                hit_D.print_arcs();
            }
            std::cout << "\n";
        }
    }
    return 0;
}
