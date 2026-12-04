#include "sqk_common.hpp"
#include <iomanip>

Digraph random_alpha3_sf(int n, double p_digon, double p_nonedge, std::mt19937_64& rng) {
    std::uniform_real_distribution<double> U(0.0, 1.0);
    Digraph D(n);
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v) {
            if (U(rng) < 0.5) D.add_arc(u, v);
            else D.add_arc(v, u);
        }
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            if (U(rng) < p_digon) { D.add_arc(u, v); D.add_arc(v, u); }

    std::vector<std::pair<int,int>> pairs;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            pairs.push_back({u, v});
    std::shuffle(pairs.begin(), pairs.end(), rng);

    for (auto [u, v] : pairs) {
        if (U(rng) < p_nonedge) {
            bool had_uv = D.has_arc(u, v), had_vu = D.has_arc(v, u);
            D.remove_arc(u, v); D.remove_arc(v, u);
            if (!D.source_free() || !D.alpha_le(3)) {
                if (had_uv) D.add_arc(u, v);
                if (had_vu) D.add_arc(v, u);
            }
        }
    }
    return D;
}

int main() {
    std::cout << std::fixed << std::setprecision(6);
    std::mt19937_64 rng(987654321ULL);

    for (int n : {5, 6, 7, 8, 9, 10, 12, 14}) {
        double best_valD = 0.0, best_valH = 0.0;
        int total_eval = 0, violD = 0, violH = 0, nodisjD = 0;
        Digraph nodisj_ex(n);
        bool found_nodisj = false;

        int restarts = (n <= 8) ? 100 : (n <= 10 ? 60 : 30);
        int steps = (n <= 8) ? 450 : (n <= 10 ? 350 : 200);

        for (int r = 0; r < restarts; ++r) {
            double p_dig = (r % 3 == 0) ? 0.15 : 0.0;
            double p_ne  = 0.20 + 0.55 * ((r % 5) / 4.0);
            Digraph D = random_alpha3_sf(n, p_dig, p_ne, rng);
            if (!D.source_free() || !D.alpha_le(3)) continue;

            auto qks = D.all_qks(3);
            double curD = solve_fsqk_val(n, qks);
            int disj = count_disjoint_pairs(qks);
            double cur_obj = curD + (disj == 0 ? 0.2 : 0.0);
            ++total_eval;
            if (curD > best_valD) best_valD = curD;
            if (disj == 0) { ++nodisjD; if (!found_nodisj) { found_nodisj = true; nodisj_ex = D; } }

            for (int st = 0; st < steps; ++st) {
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) ++v;
                bool had_uv = D.has_arc(u, v), had_vu = D.has_arc(v, u);
                int mode = rng() % (p_dig > 0 ? 4 : 3);
                D.remove_arc(u, v); D.remove_arc(v, u);
                if (mode == 1) D.add_arc(u, v);
                else if (mode == 2) D.add_arc(v, u);
                else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }

                if (!D.source_free() || !D.alpha_le(3)) {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (had_uv) D.add_arc(u, v);
                    if (had_vu) D.add_arc(v, u);
                    continue;
                }
                auto q2 = D.all_qks(3);
                double nxtD = solve_fsqk_val(n, q2);
                int disj2 = count_disjoint_pairs(q2);
                double nxt_obj = nxtD + (disj2 == 0 ? 0.2 : 0.0);
                ++total_eval;

                if (nxtD > 0.5 + 1e-7) {
                    ++violD;
                    std::cout << "VIOLATION D n=" << n << " val=" << nxtD << " edges=" << D.edge_list_str() << "\n";
                }
                if (nxtD > best_valD) best_valD = nxtD;
                if (disj2 == 0) { ++nodisjD; if (!found_nodisj) { found_nodisj = true; nodisj_ex = D; } }

                double temp = 0.05 * std::pow(0.05, (double)st / steps);
                if (nxt_obj >= cur_obj || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((nxt_obj - cur_obj) / temp)) {
                    cur_obj = nxt_obj;
                } else {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (had_uv) D.add_arc(u, v);
                    if (had_vu) D.add_arc(v, u);
                }
            }
            auto qf = D.all_qks(3);
            double vH = solve_hplus_val(D, qf);
            if (vH > best_valH) best_valH = vH;
            if (vH > 0.5 + 1e-7) {
                ++violH;
                std::cout << "VIOLATION H+ n=" << n << " val=" << vH << " edges=" << D.edge_list_str() << "\n";
            }
        }
        std::cout << "[alpha<=3 n=" << n << "] evals=" << total_eval
                  << " max_val(D)=" << best_valD << " viol(D)=" << violD
                  << " nodisj_hits(D)=" << nodisjD
                  << " max_val(H+)=" << best_valH << " viol(H+)=" << violH << "\n";
        if (found_nodisj) {
            auto qx = nodisj_ex.all_qks(3);
            std::cout << "  -> nodisj example n=" << n << " alpha=" << nodisj_ex.alpha()
                      << " |Q|=" << qx.size() << " val(D)=" << solve_fsqk_val(n, qx)
                      << " edges=" << nodisj_ex.edge_list_str() << "\n";
        }
    }
    return 0;
}
