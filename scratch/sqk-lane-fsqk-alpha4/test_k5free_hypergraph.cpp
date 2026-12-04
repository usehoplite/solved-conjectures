#include "sqk_common.hpp"
#include <iomanip>

// Pure hypergraph minimax test:
// Given a K_{k+1}-free graph G (edges = independent pairs) and a family F of cliques of G
// such that EVERY edge {u,v} of G is avoided by at least one F_i in F (Theorem 1),
// what is the maximum possible val(F) = min_mu max_v Pr_{F~mu}[v in F]?

int main() {
    std::mt19937_64 rng(888111);

    for (int max_k = 4; max_k <= 5; ++max_k) {
        std::cout << "=== Testing K_" << (max_k + 1) << "-free hypergraph minimax (pair avoidance) ===\n";
        double global_max = 0.0;
        for (int n = max_k + 1; n <= 11; ++n) {
            double best_val = 0.0;
            std::vector<uint32_t> best_F;
            for (int trial = 0; trial < 1500; ++trial) {
                // Generate a random K_{max_k+1}-free graph G by greedily adding edges, or Turan-like
                std::vector<uint32_t> adj(n, 0);
                // Start with a random clique family F of size m, check if union of cliques is K_{max_k+1}-free
                int m = max_k + 1 + (rng() % 10);
                std::vector<uint32_t> F;
                // Build F by adding random sets of size 3..max_k
                for (int tries = 0; tries < 80 && (int)F.size() < m; ++tries) {
                    int sz = (max_k == 4) ? (3 + (rng() % 2)) : (3 + (rng() % 3));
                    if (sz > n) sz = n;
                    uint32_t mask = 0;
                    while (__builtin_popcount(mask) < sz) mask |= (1u << (rng() % n));
                    // Check if adding all edges in mask keeps G K_{max_k+1}-free
                    auto adj2 = adj;
                    for (int u = 0; u < n; ++u) if ((mask >> u) & 1) adj2[u] |= (mask & ~(1u << u));
                    // Check clique number of adj2
                    int omega = 0;
                    auto dfs = [&](auto&& self, uint32_t cand, int csz) -> void {
                        if (csz > omega) omega = csz;
                        if (omega > max_k || csz + __builtin_popcount(cand) <= omega) return;
                        while (cand) {
                            int v = __builtin_ctz(cand);
                            cand &= cand - 1;
                            self(self, cand & adj2[v], csz + 1);
                        }
                    };
                    dfs(dfs, (1u << n) - 1, 0);
                    if (omega <= max_k) {
                        adj = adj2;
                        if (std::find(F.begin(), F.end(), mask) == F.end()) F.push_back(mask);
                    }
                }
                if (F.size() < 2) continue;
                // Check Independent Pair Avoidance for EVERY edge of G
                bool pair_ok = true;
                for (int u = 0; u < n && pair_ok; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        if ((adj[u] >> v) & 1) {
                            uint32_t pair_m = (1u << u) | (1u << v);
                            bool av = false;
                            for (uint32_t f : F) if ((f & pair_m) == 0) { av = true; break; }
                            if (!av) { pair_ok = false; break; }
                        }
                    }
                }
                if (!pair_ok) continue;
                std::vector<uint64_t> cols(F.begin(), F.end());
                double v = solve_fsqk_lp(n, cols);
                if (v > best_val + 1e-9) {
                    best_val = v;
                    best_F = F;
                }
            }
            if (best_val > global_max) global_max = best_val;
            std::cout << "  n=" << n << " max_val=" << std::fixed << std::setprecision(5) << best_val;
            if (best_val > 0.5 + 1e-6) {
                std::cout << "  EXCEEDS 1/2! |F|=" << best_F.size() << " F=[";
                for (size_t i = 0; i < best_F.size(); ++i) {
                    if (i) std::cout << ",";
                    std::cout << "{";
                    bool first = true;
                    for (int b = 0; b < n; ++b) if ((best_F[i] >> b) & 1) {
                        if (!first) std::cout << ","; first = false; std::cout << b;
                    }
                    std::cout << "}";
                }
                std::cout << "]";
            }
            std::cout << "\n";
        }
        std::cout << "  Global max for K_" << (max_k + 1) << "-free = " << global_max << "\n";
    }
    return 0;
}
