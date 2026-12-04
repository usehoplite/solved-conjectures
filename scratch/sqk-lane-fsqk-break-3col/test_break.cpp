#include "sqk_common.hpp"
#include <iomanip>

// Generalized Break Digraph H = T \sqcup S:
//   T = {0, ..., nT-1}: semicomplete
//   S = {nT, ..., n-1}: acyclic (only arcs i->j with i < j inside S, or no cycle >= 3)
//   Arbitrary arcs between T and S, subject to H source-free.

std::vector<uint32_t> get_special_qks(const Digraph& H, int nT, bool allow_non_minimal_S) {
    int n = H.n;
    uint32_t maskS = ((1u << n) - 1u) ^ ((1u << nT) - 1u);
    std::vector<uint32_t> res;

    // 1) All Q in Q(H) with Q \subseteq S
    auto allQ = allow_non_minimal_S ? enumerate_all_qks(H) : enumerate_minimal_qks(H);
    for (uint32_t Q : allQ) {
        if ((Q & ~maskS) == 0) res.push_back(Q);
    }

    // 2) For each v in T, M(v) = S \ (N^+(v) u N^-(v)), take all 1-kernels A_v of H[M(v)]
    //    and include {v} u A_v if it is a QK of H.
    for (int v = 0; v < nT; ++v) {
        uint32_t Mv = maskS & ~H.out[v] & ~H.in[v];
        auto ks = enumerate_kernels_on(H, Mv);
        for (uint32_t Av : ks) {
            uint32_t Q = (1u << v) | Av;
            if (H.is_qk(Q)) res.push_back(Q);
        }
    }
    std::sort(res.begin(), res.end());
    res.erase(std::unique(res.begin(), res.end()), res.end());
    return res;
}

Digraph random_break(int nT, int nS, bool allow_digons, std::mt19937& rng) {
    int n = nT + nS;
    std::uniform_real_distribution<double> U(0.0, 1.0);
    while (true) {
        Digraph H(n);
        // Semicomplete on T
        for (int i = 0; i < nT; ++i) {
            for (int j = i + 1; j < nT; ++j) {
                if (allow_digons && U(rng) < 0.15) {
                    H.add_arc(i, j);
                    H.add_arc(j, i);
                } else if (U(rng) < 0.5) {
                    H.add_arc(i, j);
                } else {
                    H.add_arc(j, i);
                }
            }
        }
        // Acyclic on S: only arcs i -> j with nT <= i < j < n
        double pS = 0.35;
        for (int i = nT; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (U(rng) < pS) H.add_arc(i, j);
            }
        }
        // Cross arcs T <-> S
        double pTS = 0.35, pST = 0.25;
        for (int t = 0; t < nT; ++t) {
            for (int s = nT; s < n; ++s) {
                bool ts = U(rng) < pTS;
                bool st = U(rng) < pST;
                if (!allow_digons && ts && st) {
                    if (U(rng) < 0.5) st = false; else ts = false;
                }
                if (ts) H.add_arc(t, s);
                if (st) H.add_arc(s, t);
            }
        }
        if (H.is_source_free()) return H;
    }
}

bool mutate_break(Digraph& H, int nT, bool allow_digons, std::mt19937& rng) {
    int n = H.n;
    Digraph old = H;
    std::uniform_int_distribution<int> kind_dist(0, 2);
    int kind = kind_dist(rng);
    if (kind == 0 && nT >= 2) {
        int i = rng() % nT, j = rng() % nT;
        if (i == j) return false;
        if (i > j) std::swap(i, j);
        bool ij = H.has_arc(i, j), ji = H.has_arc(j, i);
        if (allow_digons) {
            int mode = rng() % 3; // 0: i->j, 1: j->i, 2: both
            H.remove_arc(i, j); H.remove_arc(j, i);
            if (mode == 0) H.add_arc(i, j);
            else if (mode == 1) H.add_arc(j, i);
            else { H.add_arc(i, j); H.add_arc(j, i); }
        } else {
            H.remove_arc(i, j); H.remove_arc(j, i);
            if (ij) H.add_arc(j, i); else H.add_arc(i, j);
        }
    } else if (kind == 1 && n - nT >= 2) {
        int nS = n - nT;
        int i = nT + (rng() % nS), j = nT + (rng() % nS);
        if (i == j) return false;
        if (i > j) std::swap(i, j);
        if (H.has_arc(i, j)) H.remove_arc(i, j); else H.add_arc(i, j);
    } else {
        int t = rng() % nT;
        int s = nT + (rng() % (n - nT));
        int mode = allow_digons ? (rng() % 4) : (rng() % 3);
        H.remove_arc(t, s); H.remove_arc(s, t);
        if (mode == 1) H.add_arc(t, s);
        else if (mode == 2) H.add_arc(s, t);
        else if (mode == 3) { H.add_arc(t, s); H.add_arc(s, t); }
    }
    if (!H.is_source_free()) {
        H = old;
        return false;
    }
    return true;
}

int main() {
    std::mt19937 rng(42);
    std::cout << std::fixed << std::setprecision(4);
    std::vector<std::pair<int,int>> splits = {
        {3,2}, {3,3}, {3,4}, {4,3}, {4,4}, {5,3}, {5,4}, {5,5}, {7,3}, {7,4}
    };

    for (bool allow_digons : {false, true}) {
        std::cout << "=== Generalized Break Digraphs (allow_digons=" << allow_digons << ") ===\n";
        for (auto [nT, nS] : splits) {
            int n = nT + nS;
            double best_full = 0, best_spec = 0, best_Hp = 0, best_Hp_spec = 0;
            Digraph best_spec_G, best_Hp_spec_G, best_full_G, best_Hp_G;
            int no_disj_full = 0, no_disj_Hp = 0, spec_gt_half = 0, Hp_spec_gt_half = 0;

            // Run 15 SA chains of 250 steps each, targeting val_spec(H) and val_Hp_spec(H+)
            for (int trial = 0; trial < 15; ++trial) {
                Digraph H = random_break(nT, nS, allow_digons, rng);
                int target_mode = trial % 3; // 0: spec(H), 1: spec(H+), 2: full(H+)
                auto eval = [&](const Digraph& G) {
                    auto minQ = enumerate_minimal_qks(G);
                    auto allQ = enumerate_all_qks(G);
                    auto specQ = get_special_qks(G, nT, false);
                    auto specQ_all = get_special_qks(G, nT, true);
                    double vf = compute_val_fsqk(n, minQ);
                    double vs = compute_val_fsqk(n, specQ);
                    double vhp = compute_val_fsqk_H_plus(G, allQ);
                    double vhps = compute_val_fsqk_H_plus(G, specQ_all);
                    if (vf > best_full) { best_full = vf; best_full_G = G; }
                    if (vs > best_spec) { best_spec = vs; best_spec_G = G; }
                    if (vhp > best_Hp) { best_Hp = vhp; best_Hp_G = G; }
                    if (vhps > best_Hp_spec) { best_Hp_spec = vhps; best_Hp_spec_G = G; }
                    if (!has_disjoint_pair(minQ)) ++no_disj_full;
                    if (!has_disjoint_pair(lift_to_H_plus(G, allQ))) ++no_disj_Hp;
                    if (vs > 0.5 + 1e-6) ++spec_gt_half;
                    if (vhps > 0.5 + 1e-6) ++Hp_spec_gt_half;
                    if (target_mode == 0) return vs;
                    if (target_mode == 1) return vhps;
                    return vhp;
                };
                double cur = eval(H);
                for (int step = 0; step < 250; ++step) {
                    Digraph cand = H;
                    if (!mutate_break(cand, nT, allow_digons, rng)) continue;
                    double nxt = eval(cand);
                    double temp = 0.08 * (1.0 - step / 250.0) + 0.005;
                    if (nxt >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((nxt - cur)/temp)) {
                        H = cand;
                        cur = nxt;
                    }
                }
            }
            std::cout << "(nT=" << nT << ",nS=" << nS << ") "
                      << "max_full=" << best_full
                      << " max_spec=" << best_spec
                      << " max_H+=" << best_Hp
                      << " max_H+_spec=" << best_Hp_spec
                      << " | spec>1/2:" << spec_gt_half
                      << " H+_spec>1/2:" << Hp_spec_gt_half
                      << " no_disj:" << no_disj_full << "/" << no_disj_Hp << "\n";
            if (best_spec > 0.5 + 1e-6 && n <= 8) {
                std::cout << "  [SPEC(H)>1/2 witness] val=" << best_spec << " ";
                print_digraph(best_spec_G);
            }
            if (best_Hp_spec > 0.5 + 1e-6 && n <= 8) {
                std::cout << "  [SPEC(H+)>1/2 witness] val=" << best_Hp_spec << " ";
                print_digraph(best_Hp_spec_G);
            }
            if (best_full > 0.5 + 1e-6) {
                std::cout << "  [!!! FULL(H)>1/2 !!!] val=" << best_full << " ";
                print_digraph(best_full_G);
            }
            if (best_Hp > 0.5 + 1e-6) {
                std::cout << "  [!!! FULL(H+)>1/2 !!!] val=" << best_Hp << " ";
                print_digraph(best_Hp_G);
            }
        }
    }
    return 0;
}
