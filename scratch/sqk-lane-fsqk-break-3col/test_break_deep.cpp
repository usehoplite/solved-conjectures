#include "sqk_common.hpp"
#include <iomanip>

// Deep SA on Generalized Break Digraphs H = T u S:
//   H[T] semicomplete, H[S] acyclic OR no-cycle->=3 (topological order + optional digons between adjacent/any pairs?
//   Wait: a digraph has no directed cycle >= 3 iff its SCCs have no cycle >= 3, i.e. every SCC is a tree of digons!
//   We test both acyclic S and digon-tree-SCC S, including mutating from Paley_7 + S.)

Digraph make_paley(int p) {
    Digraph D(p);
    std::vector<bool> qr(p, false);
    for (int x = 1; x < p; ++x) qr[(x * x) % p] = true;
    for (int i = 0; i < p; ++i)
        for (int j = 0; j < p; ++j)
            if (i != j && qr[(j - i + p) % p]) D.add_arc(i, j);
    return D;
}

bool has_cycle_ge3(const Digraph& D, int nT) {
    // Check if H[S] (vertices nT..n-1) has any directed cycle of length >= 3
    int n = D.n;
    for (int s = nT; s < n; ++s) {
        // BFS/DFS for a path of length >= 3 back to s
        // State: (u, len>=2)
        uint32_t vis1 = 0, vis2 = 0; // reachable in 1 step, >=2 steps
        uint32_t maskS = ((1u << n) - 1u) ^ ((1u << nT) - 1u);
        vis1 = D.out[s] & maskS;
        uint32_t frontier = vis1;
        while (frontier) {
            uint32_t nxt = 0;
            uint32_t m = frontier;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                nxt |= (D.out[u] & maskS);
            }
            // Any vertex v in nxt has a walk of length >= 2 from s; if v != s and v -> s, that's a cycle >= 3!
            uint32_t new_v = nxt & ~vis2 & ~(1u << s);
            if (new_v & D.in[s]) return true;
            vis2 |= new_v;
            frontier = new_v;
        }
    }
    return false;
}

int main() {
    std::mt19937 rng(55555);
    std::cout << std::fixed << std::setprecision(4);

    std::vector<std::pair<int,int>> splits = {{3,4}, {4,4}, {5,4}, {5,5}, {7,3}, {7,4}, {7,5}};
    for (bool allow_digon_S : {false, true}) {
        std::cout << "=== Deep Generalized Break SA (no-cycle>=3 S=" << allow_digon_S << ") ===\n";
        for (auto [nT, nS] : splits) {
            int n = nT + nS;
            double max_v = 0, max_vhp = 0;
            int no_disj_H = 0, no_disj_Hp = 0;
            Digraph w_ndH, w_bestHp;
            bool got_ndH = false;

            for (int trial = 0; trial < 30; ++trial) {
                Digraph H(n);
                if (nT == 7 && (trial % 2 == 0)) {
                    Digraph P = make_paley(7);
                    for (int i = 0; i < 7; ++i)
                        for (int j = 0; j < 7; ++j)
                            if (P.has_arc(i, j)) H.add_arc(i, j);
                } else {
                    for (int i = 0; i < nT; ++i)
                        for (int j = i + 1; j < nT; ++j)
                            if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i);
                }
                // Ensure T is source-free or gets in-arcs from S
                for (int s = nT; s < n; ++s) {
                    H.add_arc(rng() % nT, s);
                    if (rng() % 3 == 0) H.add_arc(s, rng() % nT);
                }
                for (int i = nT; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() % 3 == 0) H.add_arc(i, j);
                if (!H.is_source_free()) {
                    for (int v = 0; v < n; ++v)
                        if (H.in[v] == 0) H.add_arc((v + 1) % nT, v);
                }
                if (!H.is_source_free()) continue;

                int mode = trial % 2; // 0: minimize disj(H), 1: maximize val(H+)
                auto eval = [&](const Digraph& G) -> double {
                    auto minQ = enumerate_minimal_qks(G);
                    int dH = count_disjoint_pairs(minQ);
                    double v = compute_val_fsqk(n, minQ);
                    if (v > max_v) max_v = v;
                    if (dH == 0) { ++no_disj_H; if (!got_ndH) { got_ndH = true; w_ndH = G; } }
                    double vhp = 0;
                    if (mode == 1 && n <= 12) {
                        auto allQ = enumerate_all_qks(G);
                        vhp = compute_val_fsqk_H_plus(G, allQ);
                        if (vhp > max_vhp) { max_vhp = vhp; w_bestHp = G; }
                        if (!has_disjoint_pair(lift_to_H_plus(G, allQ))) ++no_disj_Hp;
                    }
                    return (mode == 0) ? (-dH + 5.0 * v) : vhp;
                };
                double cur = eval(H);
                for (int step = 0; step < 300; ++step) {
                    Digraph cand = H;
                    int kind = rng() % 3;
                    if (kind == 0) {
                        int i = rng() % nT, j = rng() % nT;
                        if (i == j) continue;
                        if (i > j) std::swap(i, j);
                        bool ij = cand.has_arc(i, j);
                        cand.remove_arc(i, j); cand.remove_arc(j, i);
                        if (ij) cand.add_arc(j, i); else cand.add_arc(i, j);
                    } else if (kind == 1 && nS >= 2) {
                        int i = nT + (rng() % nS), j = nT + (rng() % nS);
                        if (i == j) continue;
                        if (i > j) std::swap(i, j);
                        if (!allow_digon_S) {
                            if (cand.has_arc(i, j)) cand.remove_arc(i, j); else cand.add_arc(i, j);
                        } else {
                            int m = rng() % 4;
                            cand.remove_arc(i, j); cand.remove_arc(j, i);
                            if (m == 1) cand.add_arc(i, j);
                            else if (m == 2) cand.add_arc(j, i);
                            else if (m == 3) { cand.add_arc(i, j); cand.add_arc(j, i); }
                            if (has_cycle_ge3(cand, nT)) continue;
                        }
                    } else {
                        int t = rng() % nT, s = nT + (rng() % nS);
                        int m = rng() % 3;
                        cand.remove_arc(t, s); cand.remove_arc(s, t);
                        if (m == 1) cand.add_arc(t, s);
                        else if (m == 2) cand.add_arc(s, t);
                    }
                    if (!cand.is_source_free()) continue;
                    double nxt = eval(cand);
                    double temp = (mode == 0 ? 1.5 : 0.05) * (1.0 - step / 300.0) + 0.005;
                    if (nxt >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((nxt - cur)/temp)) {
                        H = cand; cur = nxt;
                    }
                }
            }
            std::cout << "(nT=" << nT << ",nS=" << nS << ") max_val(H)=" << max_v
                      << " max_val(H+)=" << max_vhp
                      << " no_disj(H)=" << no_disj_H
                      << " no_disj(H+)=" << no_disj_Hp << "\n";
            if (got_ndH) {
                std::cout << "  [NO DISJ IN H!] "; print_digraph(w_ndH);
            }
            if (max_v > 0.5 + 1e-6 || max_vhp > 0.5 + 1e-6) {
                std::cout << "  [!!! VIOLATION > 1/2 !!!] "; print_digraph(w_bestHp);
            }
        }
    }
    return 0;
}
