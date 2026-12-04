#include "sqk_common.hpp"
#include <iomanip>

bool is_strong(const Digraph& H) {
    int n = H.n;
    auto reach = [&](int s, const std::vector<u64>& adj) {
        u64 vis = 1ULL << s, q = 1ULL << s;
        while (q) {
            int u = __builtin_ctzll(q); q &= q - 1;
            u64 nxt = adj[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == H.all_mask();
    };
    return reach(0, H.out) && reach(0, H.in);
}

std::vector<u64> filter_maximal_indep(const Digraph& H, const std::vector<u64>& qks) {
    std::vector<u64> adj(H.n, 0);
    for (int u = 0; u < H.n; ++u) adj[u] = H.out[u] | H.in[u] | (1ULL << u);
    std::vector<u64> res;
    for (u64 q : qks) {
        u64 cover = 0, tmp = q;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; cover |= adj[u]; }
        if (cover == H.all_mask()) res.push_back(q);
    }
    return res;
}

// Also test: what if we ONLY use QKs that are EITHER size 1 OR size 2,
// vs Q_min, vs I_max on STRONG alpha<=2 digraphs!
int main() {
    std::cout << std::fixed << std::setprecision(6);

    // Exhaustive n=4 with digons (strong)
    {
        int cnt = 0, viol_imax = 0, viol_min = 0;
        int pairs[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
        for (int mask = 0; mask < 4096; ++mask) {
            Digraph H(4);
            int m = mask;
            for (int e = 0; e < 6; ++e) {
                int st = m & 3; m >>= 2;
                if (st & 1) H.add_arc(pairs[e][0], pairs[e][1]);
                if (st & 2) H.add_arc(pairs[e][1], pairs[e][0]);
            }
            if (!is_strong(H) || !H.alpha_le(2)) continue;
            ++cnt;
            auto q_all = H.all_qks(2);
            auto q_imax = filter_maximal_indep(H, q_all);
            if (solve_hplus_val(H, q_imax) > 0.5 + 1e-7) {
                if (viol_imax == 0) std::cout << "  [n=4 strong I_max fail] edges=" << H.edge_list_str() << "\n";
                ++viol_imax;
            }
        }
        std::cout << "[Exh n=4 strong digons alpha<=2] cnt=" << cnt << " viol_imax=" << viol_imax << "\n";
    }

    // Exhaustive n=5 oriented (strong)
    {
        int pairs[10][2], idx = 0;
        for (int u = 0; u < 5; ++u)
            for (int v = u + 1; v < 5; ++v) { pairs[idx][0] = u; pairs[idx][1] = v; ++idx; }
        int cnt = 0, viol_imax = 0, viol_min = 0;
        for (int mask = 0; mask < 59049; ++mask) {
            Digraph H(5);
            int m = mask;
            for (int e = 0; e < 10; ++e) {
                int st = m % 3; m /= 3;
                if (st == 1) H.add_arc(pairs[e][0], pairs[e][1]);
                else if (st == 2) H.add_arc(pairs[e][1], pairs[e][0]);
            }
            if (!is_strong(H) || !H.alpha_le(2)) continue;
            ++cnt;
            auto q_all = H.all_qks(2);
            auto q_imax = filter_maximal_indep(H, q_all);
            double vi = solve_hplus_val(H, q_imax);
            if (vi > 0.5 + 1e-7) {
                if (viol_imax == 0) std::cout << "  [n=5 strong I_max fail] val=" << vi << " edges=" << H.edge_list_str() << "\n";
                ++viol_imax;
            }
        }
        std::cout << "[Exh n=5 strong oriented alpha<=2] cnt=" << cnt << " viol_imax=" << viol_imax << "\n";
    }

    // Also test: in strong alpha<=2 digraphs (n=4,5), how often is val_FSQK(H+) == 1/2?
    // And check a 6-vertex strong oriented alpha=2 random sweep for I_max!
    {
        std::mt19937_64 rng(777777);
        std::uniform_real_distribution<double> U(0, 1);
        int cnt = 0, viol_imax = 0;
        for (int t = 0; t < 20000; ++t) {
            Digraph H(6);
            for (int u = 0; u < 6; ++u)
                for (int v = u + 1; v < 6; ++v)
                    if (U(rng) < 0.75) { if (rng() & 1) H.add_arc(u, v); else H.add_arc(v, u); }
            if (!is_strong(H) || !H.alpha_le(2)) continue;
            ++cnt;
            auto q_all = H.all_qks(2);
            auto q_imax = filter_maximal_indep(H, q_all);
            double vi = solve_hplus_val(H, q_imax);
            if (vi > 0.5 + 1e-7) {
                if (viol_imax == 0) std::cout << "  [n=6 strong I_max fail] val=" << vi << " edges=" << H.edge_list_str() << "\n";
                ++viol_imax;
            }
        }
        std::cout << "[Random n=6 strong oriented alpha<=2] cnt=" << cnt << " viol_imax=" << viol_imax << "\n";
    }
    return 0;
}
