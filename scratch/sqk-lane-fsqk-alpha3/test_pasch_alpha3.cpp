#include "sqk_common.hpp"
#include <iomanip>

int main() {
    std::mt19937_64 rng(20260001ULL);
    std::uniform_real_distribution<double> U(0.0, 1.0);
    int anti[3][2] = {{0,5},{1,4},{2,3}};

    for (int m : {4, 5, 6, 7, 8}) {
        int n = 6 + m;
        int min_disj = 1e9;
        Digraph best(n);
        bool found = false;

        for (int r = 0; r < 200; ++r) {
            Digraph D(n);
            for (int i = 0; i < 3; ++i) {
                int u = anti[i][0], v = anti[i][1];
                int st = 1 + (rng() % 3);
                if (st & 1) D.add_arc(u, v);
                if (st & 2) D.add_arc(v, u);
            }
            for (int u = 6; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
            for (int u = 0; u < 6; ++u)
                for (int v = 6; v < n; ++v)
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);

            if (!D.source_free()) continue;
            auto qks = D.all_qks(3);
            int cur_d = count_disjoint_pairs(qks);
            if (cur_d < min_disj) { min_disj = cur_d; best = D; }

            for (int st = 0; st < 800; ++st) {
                if (cur_d == 0) { found = true; best = D; break; }
                int kind = rng() % 10;
                int u, v;
                if (kind == 0) {
                    int i = rng() % 3; u = anti[i][0]; v = anti[i][1];
                } else if (kind < 4) {
                    u = 6 + (rng() % m); v = 6 + (rng() % (m - 1)); if (v >= u) ++v;
                } else {
                    u = rng() % 6; v = 6 + (rng() % m);
                }
                bool hu = D.has_arc(u, v), hv = D.has_arc(v, u);
                int mode = 1 + (rng() % 2);
                if (kind == 0 && (rng() % 3 == 0)) mode = 3;
                D.remove_arc(u, v); D.remove_arc(v, u);
                if (mode & 1) D.add_arc(u, v);
                if (mode & 2) D.add_arc(v, u);

                if (!D.source_free()) {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (hu) D.add_arc(u, v); if (hv) D.add_arc(v, u);
                    continue;
                }
                int nd = count_disjoint_pairs(D.all_qks(3));
                if (nd < min_disj) { min_disj = nd; best = D; }
                double temp = 1.5 * std::pow(0.02, (double)st / 800.0);
                if (nd <= cur_d || U(rng) < std::exp((cur_d - nd) / temp)) {
                    cur_d = nd;
                } else {
                    D.remove_arc(u, v); D.remove_arc(v, u);
                    if (hu) D.add_arc(u, v); if (hv) D.add_arc(v, u);
                }
            }
            if (found) break;
        }
        auto qx = best.all_qks(3);
        std::cout << "[Octahedron+T(" << m << ") n=" << n << "] min_disj=" << min_disj
                  << " |Q|=" << qx.size() << " val(D)=" << solve_fsqk_val(n, qx)
                  << " alpha=" << best.alpha() << "\n";
        if (min_disj == 0) {
            std::cout << "  FOUND! edges=" << best.edge_list_str() << "\n";
            std::cout << "  QKs:";
            for (u64 q : qx) {
                std::cout << " {";
                bool f = true;
                for (int i = 0; i < n; ++i) if ((q >> i) & 1) { if (!f) std::cout << ","; f = false; std::cout << i; }
                std::cout << "}";
            }
            std::cout << "\n";
        }
    }
    return 0;
}
