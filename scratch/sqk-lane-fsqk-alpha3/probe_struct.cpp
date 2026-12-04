#include "sqk_common.hpp"
#include <iomanip>

int main() {
    std::cout << std::fixed << std::setprecision(6);

    // Test 1: Exhaustive n=4 (with digons) and n=5 (oriented):
    // Does EVERY source-free digraph have a QK disjoint from EVERY independent pair {a, b}?
    {
        int n = 4, pairs[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
        int sf = 0, fail = 0;
        for (int mask = 0; mask < 4096; ++mask) {
            Digraph D(4);
            int m = mask;
            for (int e = 0; e < 6; ++e) {
                int st = m & 3; m >>= 2;
                if (st & 1) D.add_arc(pairs[e][0], pairs[e][1]);
                if (st & 2) D.add_arc(pairs[e][1], pairs[e][0]);
            }
            if (!D.source_free()) continue;
            ++sf;
            auto qks = D.all_qks();
            for (int u = 0; u < 4; ++u)
                for (int v = u + 1; v < 4; ++v) {
                    if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
                    u64 p = (1ULL << u) | (1ULL << v);
                    bool has_disj = false;
                    for (u64 q : qks) if ((q & p) == 0) { has_disj = true; break; }
                    if (!has_disj) {
                        if (fail == 0) std::cout << "  [n=4 indep pair hit ALL QKs] pair={" << u << "," << v << "} edges=" << D.edge_list_str() << "\n";
                        ++fail;
                    }
                }
        }
        std::cout << "[Exh n=4 digons] sf=" << sf << " indep_pair_hits_all_QKs=" << fail << "\n";
    }

    {
        int pairs[10][2], idx = 0;
        for (int u = 0; u < 5; ++u)
            for (int v = u + 1; v < 5; ++v) { pairs[idx][0] = u; pairs[idx][1] = v; ++idx; }
        int sf = 0, fail = 0;
        for (int mask = 0; mask < 59049; ++mask) {
            Digraph D(5);
            int m = mask;
            for (int e = 0; e < 10; ++e) {
                int st = m % 3; m /= 3;
                if (st == 1) D.add_arc(pairs[e][0], pairs[e][1]);
                else if (st == 2) D.add_arc(pairs[e][1], pairs[e][0]);
            }
            if (!D.source_free()) continue;
            ++sf;
            auto qks = D.all_qks();
            for (int u = 0; u < 5; ++u)
                for (int v = u + 1; v < 5; ++v) {
                    if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
                    u64 p = (1ULL << u) | (1ULL << v);
                    bool has_disj = false;
                    for (u64 q : qks) if ((q & p) == 0) { has_disj = true; break; }
                    if (!has_disj) {
                        if (fail == 0) std::cout << "  [n=5 indep pair hit ALL QKs] pair={" << u << "," << v << "} edges=" << D.edge_list_str() << "\n";
                        ++fail;
                    }
                }
        }
        std::cout << "[Exh n=5 oriented] sf=" << sf << " indep_pair_hits_all_QKs=" << fail << "\n";
    }

    // Test 2: SA for n=6,7,8: Can ANY independent pair {0,1} hit all QKs of a source-free digraph?
    std::mt19937_64 rng(555555);
    std::uniform_real_distribution<double> U(0, 1);
    for (int n : {6, 7, 8}) {
        int found = 0;
        Digraph ex(n);
        for (int r = 0; r < 100 && !found; ++r) {
            Digraph D(n);
            double p = 0.3 + 0.5 * ((r % 5) / 4.0);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (u == 0 && v == 1) continue;
                    if (U(rng) < p) { if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u); }
                }
            if (!D.source_free()) continue;
            auto cnt01 = [&](const Digraph& G) {
                int c = 0;
                for (u64 q : G.all_qks()) if ((q & 3ULL) == 0) ++c;
                return c;
            };
            int cur = cnt01(D);
            for (int st = 0; st < 400; ++st) {
                if (cur == 0) { ++found; ex = D; break; }
                int u = rng() % n, v = rng() % (n - 1); if (v >= u) ++v;
                if ((u == 0 && v == 1) || (u == 1 && v == 0)) continue;
                bool hu = D.has_arc(u, v), hv = D.has_arc(v, u);
                int mode = rng() % 3;
                D.remove_arc(u, v); D.remove_arc(v, u);
                if (mode == 1) D.add_arc(u, v); else if (mode == 2) D.add_arc(v, u);
                if (!D.source_free()) { D.remove_arc(u,v); D.remove_arc(v,u); if(hu) D.add_arc(u,v); if(hv) D.add_arc(v,u); continue; }
                int nxt = cnt01(D);
                if (nxt <= cur || U(rng) < std::exp((cur - nxt) / 0.5)) cur = nxt;
                else { D.remove_arc(u,v); D.remove_arc(v,u); if(hu) D.add_arc(u,v); if(hv) D.add_arc(v,u); }
            }
        }
        std::cout << "[SA indep pair {0,1} hits all QKs n=" << n << "] found=" << found;
        if (found) std::cout << " alpha=" << ex.alpha() << " edges=" << ex.edge_list_str();
        std::cout << "\n";
    }
    return 0;
}
