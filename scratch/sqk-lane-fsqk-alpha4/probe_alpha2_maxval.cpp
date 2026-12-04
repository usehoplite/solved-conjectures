#include "sqk_common.hpp"
#include <iomanip>

// Push val_FSQK(H+) as high as possible on kernel-less alpha(H)=2 sf digraphs (n=9..14),
// specifically when disj(H+) == 0, AND test Paley_7[E_2] (n=14) and Paley_11 minus arcs (n=11).

int main() {
    std::mt19937_64 rng(654321);

    // 1. Test Paley_7[E_2] (n=14)
    {
        Digraph H(14);
        for (int i = 0; i < 7; ++i) {
            for (int d : {1, 2, 4}) {
                int j = (i + d) % 7;
                for (int a = 0; a < 2; ++a)
                    for (int b = 0; b < 2; ++b)
                        H.add_arc(2 * i + a, 2 * j + b);
            }
        }
        auto qks = H.all_qks(2);
        int kings = 0;
        for (uint32_t q : qks) if (__builtin_popcount(q) == 1) ++kings;
        std::cout << "Paley_7[E_2] (n=14): sf=" << H.is_source_free()
                  << " alpha=" << H.alpha() << " has_ker=" << H.has_kernel()
                  << " |Q|=" << qks.size() << " kings=" << kings
                  << " disj(H+)=" << count_disjoint_pairs_hplus(H, qks)
                  << " val(H+)=" << std::fixed << std::setprecision(5) << val_fsqk_hplus(H, qks) << "\n";
    }

    // 2. Test Paley_11 and Paley_11 minus 1..3 arcs
    {
        Digraph P11(11);
        for (int i = 0; i < 11; ++i)
            for (int d : {1, 3, 4, 5, 9})
                P11.add_arc(i, (i + d) % 11);
        auto qks = P11.all_qks(2);
        std::cout << "Paley_11 (n=11): alpha=" << P11.alpha()
                  << " disj(H+)=" << count_disjoint_pairs_hplus(P11, qks)
                  << " val(H+)=" << val_fsqk_hplus(P11, qks) << "\n";
        Digraph H = P11;
        H.rem_arc(0, 1);
        auto qks2 = H.all_qks(2);
        std::cout << "Paley_11 - (0,1): alpha=" << H.alpha()
                  << " disj(H+)=" << count_disjoint_pairs_hplus(H, qks2)
                  << " val(H+)=" << val_fsqk_hplus(H, qks2) << "\n";
    }

    // 3. SA maximizing val_FSQK(H+) on kernel-less alpha(H)=2 (n=9..13) with penalty on disj(H+) > 0
    std::cout << "\n=== SA maximizing val_FSQK(H+) on 0-disjoint-QK kernel-less alpha(H)=2 (n=9..13) ===\n";
    int total_0disj = 0;
    double global_max_0disj = 0.0;
    double global_max_all = 0.0;
    for (int n = 9; n <= 13; ++n) {
        double best_v0 = 0.0;
        int cnt0 = 0;
        for (int trial = 0; trial < 35; ++trial) {
            Digraph H(n);
            // Start from Paley_7 embedded + random remaining vertices (or random tournament - few arcs)
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (u < 7 && v < 7) {
                        int diff = (v - u + 7) % 7;
                        if (diff == 1 || diff == 2 || diff == 4) H.add_arc(u, v);
                        else H.add_arc(v, u);
                    } else {
                        int r = rng() % 5;
                        if (r < 2) H.add_arc(u, v);
                        else if (r < 4) H.add_arc(v, u);
                    }
                }
            auto eval = [&](const Digraph& G, double& ov, int& od) -> double {
                ov = 0.0; od = 1000;
                if (!G.is_source_free()) return -1e6;
                int al = G.alpha();
                if (al != 2) return -1e4 * std::abs(al - 2);
                if (G.has_kernel()) return -500.0;
                auto qks = G.all_qks(2);
                if (qks.empty()) return -1e5;
                od = count_disjoint_pairs_hplus(G, qks);
                ov = val_fsqk_hplus(G, qks);
                return ov - 0.1 * std::log(1.0 + od);
            };
            double cv = 0.0; int cd = 1000;
            double cur = eval(H, cv, cd);
            for (int step = 0; step < 1000; ++step) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool huv = H.has_arc(u, v), hvu = H.has_arc(v, u);
                int mv = rng() % 3;
                if (mv == 0) {
                    if (huv) H.rem_arc(u, v); else H.add_arc(u, v);
                    if (H.has_arc(u, v) && H.has_arc(v, u)) H.rem_arc(v, u);
                } else if (mv == 1) {
                    if (huv) { H.rem_arc(u, v); H.add_arc(v, u); }
                    else if (hvu) { H.rem_arc(v, u); H.add_arc(u, v); }
                    else H.add_arc(u, v);
                } else {
                    H.rem_arc(u, v); H.rem_arc(v, u);
                }
                double nv = 0.0; int nd = 1000;
                double nxt = eval(H, nv, nd);
                double temp = 0.08 * (1.0 - (double)step / 1000.0) + 0.002;
                if (nxt >= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((nxt - cur) / temp)) {
                    cur = nxt; cv = nv; cd = nd;
                    if (cur > -100.0) {
                        if (cv > global_max_all) global_max_all = cv;
                        if (cd == 0) {
                            ++cnt0; ++total_0disj;
                            if (cv > best_v0) best_v0 = cv;
                            if (cv > global_max_0disj) global_max_0disj = cv;
                        }
                        if (cv > 0.5 + 1e-6) {
                            std::cout << "VIOLATION! n=" << n << " val=" << cv << " ";
                            H.print_arcs(); std::cout << "\n";
                        }
                    }
                } else {
                    if (huv) H.add_arc(u, v); else H.rem_arc(u, v);
                    if (hvu) H.add_arc(v, u); else H.rem_arc(v, u);
                }
            }
        }
        std::cout << "  n=" << n << " 0-disj_hits=" << cnt0 << " max_val(0-disj)="
                  << std::fixed << std::setprecision(5) << best_v0 << "\n";
    }
    std::cout << "GLOBAL: total_0disj=" << total_0disj << " max_val(0-disj)=" << global_max_0disj
              << " max_val(all)=" << global_max_all << "\n";
    return 0;
}
