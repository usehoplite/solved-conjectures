#include "sqk_common.hpp"
#include <iomanip>

Digraph random_alpha2_sf(int n, double p_digon, double p_nonedge, std::mt19937_64& rng) {
    std::uniform_real_distribution<double> U(0.0, 1.0);
    Digraph H(n);
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v) {
            if (U(rng) < 0.5) H.add_arc(u, v);
            else H.add_arc(v, u);
        }
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            if (U(rng) < p_digon) { H.add_arc(u, v); H.add_arc(v, u); }

    std::vector<u64> nonedge(n, 0);
    std::vector<std::pair<int,int>> pairs;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            pairs.push_back({u, v});
    std::shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [u, v] : pairs) {
        if (U(rng) < p_nonedge && (nonedge[u] & nonedge[v]) == 0) {
            u64 ou = H.out[u], ov = H.out[v], iu = H.in[u], iv = H.in[v];
            H.remove_arc(u, v); H.remove_arc(v, u);
            if (H.source_free()) {
                nonedge[u] |= (1ULL << v);
                nonedge[v] |= (1ULL << u);
            } else {
                H.out[u] = ou; H.out[v] = ov; H.in[u] = iu; H.in[v] = iv;
            }
        }
    }
    return H;
}

int main() {
    std::cout << std::fixed << std::setprecision(6);

    // Exhaustive n = 3 (with digons)
    {
        int sf_a2 = 0, viol = 0, nodisj = 0;
        double max_val = 0.0;
        int pairs[3][2] = {{0,1},{0,2},{1,2}};
        for (int mask = 0; mask < 64; ++mask) {
            Digraph H(3);
            int m = mask;
            for (int e = 0; e < 3; ++e) {
                int st = m & 3; m >>= 2;
                if (st & 1) H.add_arc(pairs[e][0], pairs[e][1]);
                if (st & 2) H.add_arc(pairs[e][1], pairs[e][0]);
            }
            if (!H.source_free() || !H.alpha_le(2)) continue;
            ++sf_a2;
            auto qks = H.all_qks(2);
            double v = solve_hplus_val(H, qks);
            if (v > max_val) max_val = v;
            if (v > 0.5 + 1e-7) ++viol;
            u64 full = H.all_mask();
            std::vector<u64> hcols;
            for (u64 q : qks) hcols.push_back(q | ((full & ~H.closed_out(q)) << 3));
            if (count_disjoint_pairs(hcols) == 0) ++nodisj;
        }
        std::cout << "[Exhaustive n=3 digons] sf_a2=" << sf_a2 << " max_val=" << max_val
                  << " viol=" << viol << " nodisj(H+)=" << nodisj << "\n";
    }

    // Exhaustive n = 4 (with digons)
    {
        int sf_a2 = 0, viol = 0, nodisj = 0;
        double max_val = 0.0;
        int pairs[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
        for (int mask = 0; mask < 4096; ++mask) {
            Digraph H(4);
            int m = mask;
            for (int e = 0; e < 6; ++e) {
                int st = m & 3; m >>= 2;
                if (st & 1) H.add_arc(pairs[e][0], pairs[e][1]);
                if (st & 2) H.add_arc(pairs[e][1], pairs[e][0]);
            }
            if (!H.source_free() || !H.alpha_le(2)) continue;
            ++sf_a2;
            auto qks = H.all_qks(2);
            double v = solve_hplus_val(H, qks);
            if (v > max_val) max_val = v;
            if (v > 0.5 + 1e-7) {
                ++viol;
                std::cout << "VIOLATION n=4: val=" << v << " edges=" << H.edge_list_str() << "\n";
            }
            u64 full = H.all_mask();
            std::vector<u64> hcols;
            for (u64 q : qks) hcols.push_back(q | ((full & ~H.closed_out(q)) << 4));
            if (count_disjoint_pairs(hcols) == 0) ++nodisj;
        }
        std::cout << "[Exhaustive n=4 digons] sf_a2=" << sf_a2 << " max_val=" << max_val
                  << " viol=" << viol << " nodisj(H+)=" << nodisj << "\n";
    }

    // SA for n = 5..14
    std::mt19937_64 rng(20261204ULL);
    for (int n : {5, 6, 7, 8, 9, 10, 12, 14}) {
        double best_val = 0.0;
        int total_eval = 0, viol = 0, nodisj_cnt = 0;
        int restarts = (n <= 8) ? 80 : (n <= 10 ? 50 : 25);
        int steps = (n <= 8) ? 400 : (n <= 10 ? 300 : 180);

        for (int r = 0; r < restarts; ++r) {
            double p_dig = (r % 2 == 0) ? 0.0 : 0.2;
            double p_ne  = 0.15 + 0.55 * ((r % 5) / 4.0);
            Digraph H = random_alpha2_sf(n, p_dig, p_ne, rng);
            if (!H.source_free() || !H.alpha_le(2)) continue;
            auto qks = H.all_qks(2);
            double cur = solve_hplus_val(H, qks);
            ++total_eval;
            if (cur > best_val) best_val = cur;

            for (int st = 0; st < steps; ++st) {
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) ++v;
                bool had_uv = H.has_arc(u, v), had_vu = H.has_arc(v, u);
                int mode = rng() % (p_dig > 0 ? 4 : 3);
                H.remove_arc(u, v); H.remove_arc(v, u);
                if (mode == 1) H.add_arc(u, v);
                else if (mode == 2) H.add_arc(v, u);
                else if (mode == 3) { H.add_arc(u, v); H.add_arc(v, u); }

                if (!H.source_free() || !H.alpha_le(2)) {
                    H.remove_arc(u, v); H.remove_arc(v, u);
                    if (had_uv) H.add_arc(u, v);
                    if (had_vu) H.add_arc(v, u);
                    continue;
                }
                auto q2 = H.all_qks(2);
                double nxt = solve_hplus_val(H, q2);
                ++total_eval;
                if (nxt > 0.5 + 1e-7) {
                    ++viol;
                    std::cout << "VIOLATION n=" << n << " val=" << nxt << " edges=" << H.edge_list_str() << "\n";
                }
                if (nxt > best_val) best_val = nxt;
                double temp = 0.05 * std::pow(0.05, (double)st / steps);
                if (nxt >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((nxt - cur) / temp)) {
                    cur = nxt;
                } else {
                    H.remove_arc(u, v); H.remove_arc(v, u);
                    if (had_uv) H.add_arc(u, v);
                    if (had_vu) H.add_arc(v, u);
                }
            }
            auto qf = H.all_qks(2);
            u64 full = H.all_mask();
            std::vector<u64> hcols;
            for (u64 q : qf) hcols.push_back(q | ((full & ~H.closed_out(q)) << n));
            if (count_disjoint_pairs(hcols) == 0) ++nodisj_cnt;
        }
        std::cout << "[SA n=" << n << "] evals=" << total_eval << " max_val(H+)=" << best_val
                  << " viol=" << viol << " final_nodisj=" << nodisj_cnt << "/" << restarts << "\n";
    }
    return 0;
}
