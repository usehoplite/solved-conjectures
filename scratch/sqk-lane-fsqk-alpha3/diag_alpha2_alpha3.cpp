#include "sqk_common.hpp"
#include <iomanip>

// 1. Exhaustive n=4 (with digons) and n=5 (oriented) for alpha<=2 on H+:
//    Compare full Q(H), Q_min(H), and I_max(H) cap Q(H).
// 2. Exhaustive n=5 (oriented, 3^10 = 59049) for alpha<=3 on D and H+.

std::vector<u64> filter_minimal(const std::vector<u64>& qks) {
    auto v = qks;
    std::sort(v.begin(), v.end(), [](u64 a, u64 b) {
        int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
        return pa != pb ? pa < pb : a < b;
    });
    std::vector<u64> res;
    for (u64 q : v) {
        bool sub = false;
        for (u64 m : res) if ((m & q) == m) { sub = true; break; }
        if (!sub) res.push_back(q);
    }
    return res;
}

std::vector<u64> filter_maximal_indep(const Digraph& H, const std::vector<u64>& qks) {
    std::vector<u64> adj(H.n, 0);
    for (int u = 0; u < H.n; ++u) adj[u] = H.out[u] | H.in[u] | (1ULL << u);
    std::vector<u64> res;
    for (u64 q : qks) {
        u64 cover = 0, tmp = q;
        while (tmp) {
            int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
            cover |= adj[u];
        }
        if (cover == H.all_mask()) res.push_back(q);
    }
    return res;
}

int main() {
    std::cout << std::fixed << std::setprecision(6);

    // Part 1: Exhaustive n=4 (with digons) for alpha<=2
    {
        int cnt = 0, viol_full = 0, viol_min = 0, viol_imax = 0;
        double max_min = 0, max_imax = 0;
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
            ++cnt;
            auto q_all = H.all_qks(2);
            auto q_min = filter_minimal(q_all);
            auto q_imax = filter_maximal_indep(H, q_all);
            double vf = solve_hplus_val(H, q_all);
            double vm = solve_hplus_val(H, q_min);
            double vi = solve_hplus_val(H, q_imax);
            if (vf > 0.5 + 1e-7) ++viol_full;
            if (vm > max_min) max_min = vm;
            if (vm > 0.5 + 1e-7) {
                if (viol_min == 0) std::cout << "  [n=4 Q_min(H+) fail] val=" << vm << " edges=" << H.edge_list_str() << "\n";
                ++viol_min;
            }
            if (vi > max_imax) max_imax = vi;
            if (vi > 0.5 + 1e-7) {
                if (viol_imax == 0) std::cout << "  [n=4 I_max(H+) fail] val=" << vi << " edges=" << H.edge_list_str() << "\n";
                ++viol_imax;
            }
        }
        std::cout << "[Exh n=4 digons alpha<=2] cnt=" << cnt
                  << " viol_full=" << viol_full
                  << " viol_min=" << viol_min << " (max=" << max_min << ")"
                  << " viol_imax=" << viol_imax << " (max=" << max_imax << ")\n";
    }

    // Part 2: Exhaustive n=5 (oriented, 3^10 = 59049) for alpha<=2 AND alpha<=3
    {
        int pairs[10][2];
        int idx = 0;
        for (int u = 0; u < 5; ++u)
            for (int v = u + 1; v < 5; ++v) { pairs[idx][0] = u; pairs[idx][1] = v; ++idx; }

        int cnt_a2 = 0, viol_a2_full = 0, viol_a2_min = 0, viol_a2_imax = 0;
        int cnt_a3 = 0, nodisj_a3 = 0, viol_a3_D = 0, viol_a3_H = 0;
        double max_a3_D = 0, max_a3_H = 0;

        for (int mask = 0; mask < 59049; ++mask) {
            Digraph D(5);
            int m = mask;
            for (int e = 0; e < 10; ++e) {
                int st = m % 3; m /= 3;
                if (st == 1) D.add_arc(pairs[e][0], pairs[e][1]);
                else if (st == 2) D.add_arc(pairs[e][1], pairs[e][0]);
            }
            if (!D.source_free()) continue;
            int a = D.alpha();
            if (a <= 2) {
                ++cnt_a2;
                auto q_all = D.all_qks(2);
                auto q_min = filter_minimal(q_all);
                auto q_imax = filter_maximal_indep(D, q_all);
                if (solve_hplus_val(D, q_all) > 0.5 + 1e-7) ++viol_a2_full;
                if (solve_hplus_val(D, q_min) > 0.5 + 1e-7) ++viol_a2_min;
                if (solve_hplus_val(D, q_imax) > 0.5 + 1e-7) ++viol_a2_imax;
            }
            if (a <= 3) {
                ++cnt_a3;
                auto q_all = D.all_qks(3);
                if (count_disjoint_pairs(q_all) == 0) ++nodisj_a3;
                double vd = solve_fsqk_val(5, q_all);
                if (vd > max_a3_D) max_a3_D = vd;
                if (vd > 0.5 + 1e-7) ++viol_a3_D;
                double vh = solve_hplus_val(D, q_all);
                if (vh > max_a3_H) max_a3_H = vh;
                if (vh > 0.5 + 1e-7) ++viol_a3_H;
            }
        }
        std::cout << "[Exh n=5 oriented alpha<=2] cnt=" << cnt_a2
                  << " viol_full=" << viol_a2_full
                  << " viol_min=" << viol_a2_min
                  << " viol_imax=" << viol_a2_imax << "\n";
        std::cout << "[Exh n=5 oriented alpha<=3] cnt=" << cnt_a3
                  << " nodisj(D)=" << nodisj_a3
                  << " max_val(D)=" << max_a3_D << " viol(D)=" << viol_a3_D
                  << " max_val(H+)=" << max_a3_H << " viol(H+)=" << viol_a3_H << "\n";
    }
    return 0;
}
