#include "sqk_common.hpp"
#include <iomanip>

// Source-free digraphs with alpha(D) = 2 (no independent set of size 3).
// Test:
//   1) Exhaustive n = 4, 5 (all oriented alpha=2)
//   2) Named constructions: Paley_7 - e, Paley_7 - 2e, C5-complement, C7-complement, Ramsey R(3,4)/R(3,5)
//   3) SA for n = 5..14 (oriented and with digons) on val_FSQK(D), disjoint QKs, and val_FSQK(H+).

bool has_indep_3(const Digraph& D) {
    int n = D.n;
    uint32_t adj[32];
    for (int i = 0; i < n; ++i) adj[i] = D.out[i] | D.in[i] | (1u << i);
    uint32_t full = (1u << n) - 1u;
    for (int i = 0; i < n; ++i) {
        uint32_t non_i = full & ~adj[i];
        uint32_t m = non_i >> (i + 1);
        while (m) {
            int j = i + 1 + __builtin_ctz(m);
            m &= m - 1;
            uint32_t non_ij = non_i & ~adj[j];
            if (non_ij >> (j + 1)) return true;
        }
    }
    return false;
}

Digraph random_alpha2(int n, bool allow_digons, std::mt19937& rng) {
    std::uniform_real_distribution<double> U(0.0, 1.0);
    while (true) {
        // Start from a tournament (alpha=1), then randomly delete edges while keeping alpha <= 2
        Digraph D(n);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (allow_digons && U(rng) < 0.15) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (U(rng) < 0.5) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
        // Delete random pairs while preserving alpha <= 2
        int tries = n * 2;
        for (int k = 0; k < tries; ++k) {
            int i = rng() % n, j = rng() % n;
            if (i == j) continue;
            bool ij = D.has_arc(i, j), ji = D.has_arc(j, i);
            if (!ij && !ji) continue;
            D.remove_arc(i, j); D.remove_arc(j, i);
            if (has_indep_3(D) || !D.is_source_free()) {
                if (ij) D.add_arc(i, j);
                if (ji) D.add_arc(j, i);
            }
        }
        if (D.is_source_free() && D.alpha() == 2) return D;
    }
}

bool mutate_alpha2(Digraph& D, bool allow_digons, std::mt19937& rng) {
    int n = D.n;
    Digraph old = D;
    int i = rng() % n, j = rng() % n;
    if (i == j) return false;
    if (i > j) std::swap(i, j);
    int mode = allow_digons ? (rng() % 4) : (rng() % 3);
    D.remove_arc(i, j); D.remove_arc(j, i);
    if (mode == 1) D.add_arc(i, j);
    else if (mode == 2) D.add_arc(j, i);
    else if (mode == 3) { D.add_arc(i, j); D.add_arc(j, i); }
    if (!D.is_source_free() || has_indep_3(D)) {
        D = old;
        return false;
    }
    return true;
}

int main() {
    std::mt19937 rng(777);
    std::cout << std::fixed << std::setprecision(4);

    // 1) Exhaustive n=4 and n=5 oriented alpha=2
    for (int n : {4, 5}) {
        int edges = n * (n - 1) / 2;
        int total = 1;
        for (int e = 0; e < edges; ++e) total *= 3;
        int cnt = 0, no_disj = 0, no_disj_Hp = 0;
        double max_v = 0, max_vhp = 0;
        Digraph bestG, bestHpG;
        for (int mask = 0; mask < total; ++mask) {
            Digraph D(n);
            int x = mask;
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    int m = x % 3; x /= 3;
                    if (m == 1) D.add_arc(i, j);
                    else if (m == 2) D.add_arc(j, i);
                }
            }
            if (!D.is_source_free()) continue;
            if (has_indep_3(D)) continue;
            if (D.alpha() != 2) continue;
            ++cnt;
            auto minQ = enumerate_minimal_qks(D);
            auto allQ = enumerate_all_qks(D);
            if (!has_disjoint_pair(minQ)) ++no_disj;
            if (!has_disjoint_pair(lift_to_H_plus(D, allQ))) ++no_disj_Hp;
            double v = compute_val_fsqk(n, minQ);
            double vhp = compute_val_fsqk_H_plus(D, allQ);
            if (v > max_v) { max_v = v; bestG = D; }
            if (vhp > max_vhp) { max_vhp = vhp; bestHpG = D; }
        }
        std::cout << "[Exhaustive oriented alpha=2 n=" << n << "] count=" << cnt
                  << " max_val=" << max_v << " max_val(H+)=" << max_vhp
                  << " no_disj=" << no_disj << " no_disj(H+)=" << no_disj_Hp << "\n";
    }

    // 2) SA for n = 5..14
    for (bool allow_digons : {false, true}) {
        std::cout << "=== SA alpha(D)<=2 (allow_digons=" << allow_digons << ") ===\n";
        for (int n : {5, 6, 7, 8, 9, 10, 12, 14}) {
            double max_v = 0, max_vhp = 0;
            int no_disj = 0, no_disj_Hp = 0, alpha2_hits = 0;
            Digraph bestG, bestHpG, noDisjG;
            bool got_nodisj = false;
            int trials = (n <= 10) ? 20 : 12;
            int steps = (n <= 10) ? 300 : 150;
            for (int t = 0; t < trials; ++t) {
                Digraph D = random_alpha2(n, allow_digons, rng);
                int target = t % 2; // 0: val(D), 1: val(H+)
                auto eval = [&](const Digraph& G) {
                    bool is_a2 = (G.alpha() == 2);
                    auto minQ = enumerate_minimal_qks(G);
                    double v = compute_val_fsqk(n, minQ);
                    bool d = has_disjoint_pair(minQ);
                    double vhp = 0;
                    bool dhp = true;
                    if (n <= 12) {
                        auto allQ = enumerate_all_qks(G);
                        vhp = compute_val_fsqk_H_plus(G, allQ);
                        dhp = has_disjoint_pair(lift_to_H_plus(G, allQ));
                    }
                    if (is_a2) {
                        ++alpha2_hits;
                        if (v > max_v) { max_v = v; bestG = G; }
                        if (vhp > max_vhp) { max_vhp = vhp; bestHpG = G; }
                        if (!d) { ++no_disj; if (!got_nodisj) { got_nodisj = true; noDisjG = G; } }
                        if (!dhp) ++no_disj_Hp;
                    }
                    if (target == 0) return v + (d ? 0.0 : 0.5) + (is_a2 ? 0.0 : -0.2);
                    return (n <= 12 ? vhp : v) + (dhp ? 0.0 : 0.3) + (is_a2 ? 0.0 : -0.2);
                };
                double cur = eval(D);
                for (int s = 0; s < steps; ++s) {
                    Digraph cand = D;
                    if (!mutate_alpha2(cand, allow_digons, rng)) continue;
                    double nxt = eval(cand);
                    double temp = 0.06 * (1.0 - s / (double)steps) + 0.005;
                    if (nxt >= cur || std::uniform_real_distribution<double>(0,1)(rng) < std::exp((nxt - cur)/temp)) {
                        D = cand; cur = nxt;
                    }
                }
            }
            std::cout << "n=" << n << " hits=" << alpha2_hits
                      << " max_val=" << max_v << " max_val(H+)=" << max_vhp
                      << " no_disj=" << no_disj << " no_disj(H+)=" << no_disj_Hp << "\n";
            if (got_nodisj) {
                std::cout << "  [NO DISJ QK alpha=2 n=" << n << "] "; print_digraph(noDisjG);
            }
            if (max_v > 0.5 + 1e-6) {
                std::cout << "  [!!! VAL(D)>1/2 !!!] "; print_digraph(bestG);
            }
            if (max_vhp > 0.5 + 1e-6) {
                std::cout << "  [!!! VAL(H+)>1/2 !!!] "; print_digraph(bestHpG);
            }
        }
    }
    return 0;
}
