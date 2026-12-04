#include "sqk_common.hpp"
#include <iomanip>

int main() {
    std::mt19937_64 rng(20261204);

    // 1. Test Paley_7 and Paley_7 minus 1, 2, 3 arcs (which have alpha = 2!)
    std::cout << "=== TEST 1: Paley_7 and Paley_7 minus arcs on H+ ===\n";
    Digraph P7(7);
    for (int i = 0; i < 7; ++i) {
        P7.add_arc(i, (i + 1) % 7);
        P7.add_arc(i, (i + 2) % 7);
        P7.add_arc(i, (i + 4) % 7);
    }
    {
        auto qks = P7.all_qks();
        std::cout << "Paley_7: alpha=" << P7.alpha() << " has_ker=" << P7.has_kernel()
                  << " |Q|=" << qks.size() << " disj(H+)=" << count_disjoint_pairs_hplus(P7, qks)
                  << " val(H+)=" << std::fixed << std::setprecision(5) << val_fsqk_hplus(P7, qks) << "\n";
    }
    // Delete 1 arc (0->1)
    {
        Digraph H = P7;
        H.rem_arc(0, 1);
        auto qks = H.all_qks();
        std::cout << "Paley_7 - (0,1): alpha=" << H.alpha() << " has_ker=" << H.has_kernel()
                  << " |Q|=" << qks.size() << " disj(H+)=" << count_disjoint_pairs_hplus(H, qks)
                  << " val(H+)=" << val_fsqk_hplus(H, qks) << "\n";
    }
    // Delete 2 arcs from Paley_7 in all ways
    {
        int cnt_kl_a2 = 0, cnt_0disj = 0;
        double max_v = 0.0;
        std::vector<std::pair<int,int>> arcs;
        for (int u = 0; u < 7; ++u) for (int v = 0; v < 7; ++v) if (P7.has_arc(u, v)) arcs.push_back({u, v});
        for (size_t i = 0; i < arcs.size(); ++i) {
            for (size_t j = i + 1; j < arcs.size(); ++j) {
                Digraph H = P7;
                H.rem_arc(arcs[i].first, arcs[i].second);
                H.rem_arc(arcs[j].first, arcs[j].second);
                if (!H.is_source_free() || H.alpha() != 2 || H.has_kernel()) continue;
                ++cnt_kl_a2;
                auto qks = H.all_qks(2);
                int d = count_disjoint_pairs_hplus(H, qks);
                double v = val_fsqk_hplus(H, qks);
                if (v > max_v) max_v = v;
                if (d == 0) ++cnt_0disj;
            }
        }
        std::cout << "Paley_7 - 2 arcs (kl, alpha=2): count=" << cnt_kl_a2
                  << " 0-disj(H+)=" << cnt_0disj << " max_val=" << max_v << "\n";
    }

    // 2. Direct minimization of disj(H+) on kernel-less alpha(H)=2 (n=5..12)
    std::cout << "\n=== TEST 2: Direct min disj(H+) on kernel-less alpha(H)=2 ===\n";
    for (int digons = 0; digons <= 1; ++digons) {
        for (int n = 5; n <= 12; ++n) {
            int best_d = 1e9;
            double best_v = 0.0;
            Digraph best_H;
            for (int trial = 0; trial < 40; ++trial) {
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
                        if (cur < 400.0 && (int)cur < best_d) {
                            best_d = (int)cur;
                            best_H = H;
                            auto qks = H.all_qks(2);
                            best_v = val_fsqk_hplus(H, qks);
                            if (best_d == 0) break;
                        }
                    } else {
                        if (huv) H.add_arc(u, v); else H.rem_arc(u, v);
                        if (hvu) H.add_arc(v, u); else H.rem_arc(v, u);
                    }
                }
            }
            std::cout << "digons=" << digons << " n=" << n << " min_disj(H+)=" << best_d
                      << " val=" << std::fixed << std::setprecision(5) << best_v;
            if (best_d == 0) {
                auto qks = best_H.all_qks(2);
                std::cout << " |Q|=" << qks.size() << " ";
                best_H.print_arcs();
            }
            std::cout << "\n";
        }
    }

    // 3. Exhaustive check of ALL Lemma-3 n=6 oriented & digon-allowed digraphs with alpha<=3!
    // Vertices: 0,1,2 (indep QK), 3->0, 4->1, 5->2, 3->4->5->3 (no digons among 3,4,5),
    // and no arcs 3->1, 3->2, 4->0, 4->2, 5->0, 5->1 (since N-(0)={3}, N-(1)={4}, N-(2)={5} disjoint).
    // Remaining possible arcs: 0->{3,4,5}, 1->{3,4,5}, 2->{3,4,5} = 9 possible arcs! Only 2^9 = 512 digraphs!
    std::cout << "\n=== TEST 3: Exhaustive Lemma-3 n=6 (all 2^9 = 512 digraphs with digons allowed) ===\n";
    {
        int total = 0, qk_valid = 0, no_small = 0, no_disj = 0;
        std::vector<std::pair<int,int>> free_arcs;
        for (int a = 0; a < 3; ++a)
            for (int u = 3; u < 6; ++u)
                free_arcs.push_back({a, u});
        for (int mask = 0; mask < (1 << 9); ++mask) {
            Digraph D(6);
            D.add_arc(3, 0); D.add_arc(4, 1); D.add_arc(5, 2);
            D.add_arc(3, 4); D.add_arc(4, 5); D.add_arc(5, 3);
            for (int i = 0; i < 9; ++i)
                if ((mask >> i) & 1) D.add_arc(free_arcs[i].first, free_arcs[i].second);
            ++total;
            if (!D.is_qk(0b000111)) continue;
            ++qk_valid;
            auto qks = D.all_qks();
            int small = 0;
            for (uint32_t q : qks) if (__builtin_popcount(q) <= 2) ++small;
            if (small == 0) ++no_small;
            if (D.count_disjoint_pairs(qks) == 0) {
                ++no_disj;
                std::cout << "FOUND n=6 Lemma-3 0-disj! alpha=" << D.alpha() << " ";
                D.print_arcs(); std::cout << "\n";
            }
        }
        std::cout << "n=6 Lemma-3: total=" << total << " qk_valid=" << qk_valid
                  << " no_small_qk=" << no_small << " no_disj=" << no_disj << "\n";
    }

    // 4. Direct SA for alpha(D) <= 3 with small == 0 and min disj (properly tracking small==0!)
    std::cout << "\n=== TEST 4: SA for alpha(D)<=3 with NO QK of size <= 2 (n=6..12) ===\n";
    for (int digons = 0; digons <= 1; ++digons) {
        for (int n = 6; n <= 12; ++n) {
            int best_disj_nosmall = 1e9;
            int found_nosmall = 0;
            for (int trial = 0; trial < 30; ++trial) {
                Digraph D(n);
                // Initialize as C_3 blowup (which has alpha<=3 and small==0!)
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v)
                        if ((u % 3 + 1) % 3 == v % 3) D.add_arc(u, v);
                // Add a few random perturbations
                for (int k = 0; k < n; ++k) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v) {
                        if (D.has_arc(u, v)) D.rem_arc(u, v); else D.add_arc(u, v);
                        if (!digons && D.has_arc(u, v) && D.has_arc(v, u)) D.rem_arc(v, u);
                    }
                }
                auto score = [&](const Digraph& G, int& out_small, int& out_disj) -> double {
                    if (!G.is_source_free()) return 1e6;
                    int al = G.alpha();
                    if (al > 3) return 1e4 * (al - 3);
                    auto qks = G.all_qks(3);
                    if (qks.empty()) return 1e5;
                    out_small = 0;
                    for (uint32_t q : qks) if (__builtin_popcount(q) <= 2) ++out_small;
                    out_disj = G.count_disjoint_pairs(qks);
                    return (double)out_disj + 100.0 * out_small;
                };
                int cs = 0, cd = 0;
                double cur = score(D, cs, cd);
                for (int step = 0; step < 1500; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
                    if (huv) D.rem_arc(u, v); else D.add_arc(u, v);
                    if (!digons && D.has_arc(u, v) && D.has_arc(v, u)) D.rem_arc(v, u);
                    int ns = 0, nd = 0;
                    double nxt = score(D, ns, nd);
                    double temp = 3.0 * (1.0 - (double)step / 1500.0) + 0.05;
                    if (nxt <= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((cur - nxt) / temp)) {
                        cur = nxt; cs = ns; cd = nd;
                        if (cur < 500.0 && cs == 0) {
                            ++found_nosmall;
                            if (cd < best_disj_nosmall) best_disj_nosmall = cd;
                            if (cd == 0) {
                                std::cout << "FOUND alpha<=3 0-DISJ! digons=" << digons << " n=" << n << " ";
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
            std::cout << "digons=" << digons << " n=" << n << " found_nosmall=" << found_nosmall
                      << " min_disj(small==0)=" << (best_disj_nosmall < 1e8 ? best_disj_nosmall : -1) << "\n";
        }
    }
    return 0;
}
