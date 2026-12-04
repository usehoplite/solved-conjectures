#include "sqk_common.hpp"
#include <iomanip>

int main() {
    std::mt19937_64 rng(424242);

    std::cout << "=== PART 1: Lemma-3-guided SA for alpha(D)<=3 with 0 disjoint QKs ===\n";
    int total_evals = 0;
    int hits_alpha3 = 0;

    for (int digons = 0; digons <= 1; ++digons) {
        for (int n = 6; n <= 12; ++n) {
            int best_disj = 1e9;
            int min_qk_sz_best = 0;
            for (int trial = 0; trial < 30; ++trial) {
                Digraph D(n);
                int szA = 1 + (n - 3) / 4;
                int szB = 1 + (n - 3) / 4;
                int szC = 1 + (n - 3) / 4;
                if (3 + szA + szB + szC > n) { szA = szB = szC = 1; }
                std::vector<int> A, B, C, R;
                int idx = 3;
                for (int i = 0; i < szA; ++i) A.push_back(idx++);
                for (int i = 0; i < szB; ++i) B.push_back(idx++);
                for (int i = 0; i < szC; ++i) C.push_back(idx++);
                while (idx < n) R.push_back(idx++);

                for (int u : A) D.add_arc(u, 0);
                for (int v : B) D.add_arc(v, 1);
                for (int w : C) D.add_arc(w, 2);
                for (int u : A) for (int v : B) D.add_arc(u, v);
                for (int v : B) for (int w : C) D.add_arc(v, w);
                for (int w : C) for (int u : A) D.add_arc(w, u);

                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        if (u < 3 && v < 3) continue;
                        if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
                        int r = rng() % 3;
                        if (r == 0) D.add_arc(u, v);
                        else if (r == 1) D.add_arc(v, u);
                        else if (digons && (rng() % 3 == 0)) { D.add_arc(u, v); D.add_arc(v, u); }
                    }
                }

                auto score = [&](const Digraph& G) -> double {
                    if (!G.is_source_free()) return 1e6;
                    int al = G.alpha();
                    if (al > 3) return 1e4 * (al - 3);
                    auto qks = G.all_qks(3);
                    if (qks.empty()) return 1e5;
                    int disj = G.count_disjoint_pairs(qks);
                    int small = 0;
                    for (uint32_t q : qks) if (__builtin_popcount(q) <= 2) ++small;
                    return (double)disj + 50.0 * small;
                };

                double cur = score(D);
                for (int step = 0; step < 1200; ++step) {
                    ++total_evals;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool had_uv = D.has_arc(u, v);
                    bool had_vu = D.has_arc(v, u);
                    int move = rng() % 3;
                    if (move == 0) {
                        if (had_uv) D.rem_arc(u, v); else D.add_arc(u, v);
                        if (!digons && D.has_arc(u, v) && D.has_arc(v, u)) D.rem_arc(v, u);
                    } else if (move == 1) {
                        if (had_uv) D.rem_arc(u, v); else D.add_arc(u, v);
                        if (had_vu) D.rem_arc(v, u); else D.add_arc(v, u);
                        if (!digons && D.has_arc(u, v) && D.has_arc(v, u)) D.rem_arc(v, u);
                    } else {
                        if (!had_uv && !had_vu) D.add_arc(u, v);
                        else if (had_uv) { D.rem_arc(u, v); D.add_arc(v, u); }
                        else { D.rem_arc(v, u); D.add_arc(u, v); }
                    }
                    double nxt = score(D);
                    double temp = 2.0 * (1.0 - (double)step / 1200.0) + 0.05;
                    if (nxt <= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((cur - nxt) / temp)) {
                        cur = nxt;
                        if (cur < 1000.0) {
                            auto qks = D.all_qks(3);
                            int disj = D.count_disjoint_pairs(qks);
                            if (disj < best_disj) {
                                best_disj = disj;
                                min_qk_sz_best = 3;
                                for (uint32_t q : qks) min_qk_sz_best = std::min(min_qk_sz_best, __builtin_popcount(q));
                            }
                            if (disj == 0) {
                                ++hits_alpha3;
                                std::cout << "FOUND alpha<=3 0-disjoint-QK! digons=" << digons << " ";
                                D.print_arcs();
                                std::cout << " |Q|=" << qks.size() << " val=" << val_fsqk(D, qks) << "\n";
                                break;
                            }
                        }
                    } else {
                        if (had_uv) D.add_arc(u, v); else D.rem_arc(u, v);
                        if (had_vu) D.add_arc(v, u); else D.rem_arc(v, u);
                    }
                }
            }
            std::cout << "digons=" << digons << " n=" << n << " best_disj=" << best_disj
                      << " min_qk_sz=" << min_qk_sz_best << "\n";
        }
    }
    std::cout << "Total Lemma-3 SA evals=" << total_evals << " hits_alpha3=" << hits_alpha3 << "\n";

    std::cout << "\n=== PART 2: Unrestricted SA for 0-disjoint-QK sf digraphs (n=6..10) ===\n";
    for (int n = 6; n <= 10; ++n) {
        int found = 0;
        int min_alpha = 100;
        for (int trial = 0; trial < 40 && found < 3; ++trial) {
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    int r = rng() % 4;
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                }
            auto score = [&](const Digraph& G) -> double {
                if (!G.is_source_free()) return 1e6;
                auto qks = G.all_qks();
                if (qks.empty()) return 1e5;
                int disj = G.count_disjoint_pairs(qks);
                int small = 0;
                for (uint32_t q : qks) if (__builtin_popcount(q) <= 2) ++small;
                return (double)disj + 20.0 * small;
            };
            double cur = score(D);
            for (int step = 0; step < 1500; ++step) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool had_uv = D.has_arc(u, v);
                if (had_uv) D.rem_arc(u, v); else D.add_arc(u, v);
                double nxt = score(D);
                double temp = 1.5 * (1.0 - (double)step / 1500.0) + 0.05;
                if (nxt <= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((cur - nxt) / temp)) {
                    cur = nxt;
                    if (cur == 0.0) {
                        int al = D.alpha();
                        auto qks = D.all_qks();
                        double vf = val_fsqk(D, qks);
                        min_alpha = std::min(min_alpha, al);
                        ++found;
                        std::cout << "FOUND unrestricted 0-disj at n=" << n << " alpha=" << al
                                  << " |Q|=" << qks.size() << " val_FSQK=" << std::fixed << std::setprecision(4) << vf << " ";
                        D.print_arcs();
                        std::cout << "\n";
                        break;
                    }
                } else {
                    if (had_uv) D.add_arc(u, v); else D.rem_arc(u, v);
                }
            }
        }
        std::cout << "n=" << n << " found_0disj=" << found << " min_alpha=" << (found ? min_alpha : -1) << "\n";
    }
    return 0;
}
