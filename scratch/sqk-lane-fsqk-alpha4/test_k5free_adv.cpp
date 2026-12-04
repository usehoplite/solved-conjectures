#include "sqk_common.hpp"
#include <iomanip>

// Adversarial test of the pure K_5-free hypergraph minimax:
// Given a graph G on n vertices with omega(G) <= 4 (representing independent pairs of D),
// let F be a family of cliques of G (of size <= 4) such that EVERY edge {u,v} of G
// is avoided by some clique in F.
// Note: the LARGEST possible val(F) for a fixed G is achieved by taking F to be a MINIMAL
// pair-avoiding subfamily, OR even simpler: given G and a dual weight vector w in Delta(V),
// can we have:
//   For every edge {u,v} of G, there exists a clique C of G disjoint from {u,v} with w(C) > 1/2?
// WAIT A SECOND! That's an EXACT, NECESSARY AND SUFFICIENT condition for a fixed (G, w)!
// Because we can just take F = {all cliques C of G with w(C) > 1/2}!
// Then val(F) > 1/2 (certified by w!) AND F satisfies pair avoidance iff for every edge {u,v} of G,
// max_{clique C disjoint from {u,v}} w(C) > 1/2!

double max_clique_avoiding_edges(int n, const std::vector<uint32_t>& adj, const std::vector<double>& w) {
    // Enumerate all cliques of G (size <= 4)
    std::vector<std::pair<uint32_t, double>> cliques;
    for (int a = 0; a < n; ++a) {
        cliques.push_back({1u << a, w[a]});
        for (int b = a + 1; b < n; ++b) {
            if (!((adj[a] >> b) & 1)) continue;
            cliques.push_back({(1u << a) | (1u << b), w[a] + w[b]});
            for (int c = b + 1; c < n; ++c) {
                if (!((adj[a] >> c) & 1) || !((adj[b] >> c) & 1)) continue;
                cliques.push_back({(1u << a) | (1u << b) | (1u << c), w[a] + w[b] + w[c]});
                for (int d = c + 1; d < n; ++d) {
                    if (((adj[a] >> d) & 1) && ((adj[b] >> d) & 1) && ((adj[c] >> d) & 1)) {
                        cliques.push_back({(1u << a) | (1u << b) | (1u << c) | (1u << d), w[a] + w[b] + w[c] + w[d]});
                    }
                }
            }
        }
    }
    // For every edge {u,v} of G, find max w(C) over cliques disjoint from {u,v}
    double min_over_edges = 1.0;
    for (int u = 0; u < n; ++u) {
        uint32_t m = (1u << u);
        double best_c = 0.0;
        for (auto& [cm, cw] : cliques) {
            if ((cm & m) == 0 && cw > best_c) best_c = cw;
        }
        if (best_c < min_over_edges) min_over_edges = best_c;
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!((adj[u] >> v) & 1)) continue;
            uint32_t pair_m = (1u << u) | (1u << v);
            double best_c = 0.0;
            for (auto& [cm, cw] : cliques) {
                if ((cm & pair_m) == 0 && cw > best_c) best_c = cw;
            }
            if (best_c < min_over_edges) min_over_edges = best_c;
        }
    }
    return min_over_edges;
}

bool is_k5_free(int n, const std::vector<uint32_t>& adj) {
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b) if ((adj[a] >> b) & 1)
            for (int c = b + 1; c < n; ++c) if (((adj[a] >> c) & 1) && ((adj[b] >> c) & 1))
                for (int d = c + 1; d < n; ++d) if (((adj[a] >> d) & 1) && ((adj[b] >> d) & 1) && ((adj[c] >> d) & 1)) {
                    uint32_t common = adj[a] & adj[b] & adj[c] & adj[d];
                    if (common >> (d + 1)) return false;
                }
    return true;
}

int main() {
    std::mt19937_64 rng(20260404);
    std::cout << "=== Adversarial SA for Pure K_5-free Hypergraph Minimax (Dual Formulation) ===\n";
    for (int n = 6; n <= 12; ++n) {
        double global_best = 0.0;
        std::vector<uint32_t> best_adj;
        std::vector<double> best_w;
        for (int trial = 0; trial < 40; ++trial) {
            // Random maximal K_5-free graph G
            std::vector<uint32_t> adj(n, 0);
            std::vector<std::pair<int,int>> pairs;
            for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) pairs.push_back({u, v});
            std::shuffle(pairs.begin(), pairs.end(), rng);
            for (auto [u, v] : pairs) {
                adj[u] |= (1u << v); adj[v] |= (1u << u);
                if (!is_k5_free(n, adj)) {
                    adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
                }
            }
            std::vector<double> w(n, 1.0 / n);
            double cur = max_clique_avoiding_edges(n, adj, w);
            for (int step = 0; step < 1500; ++step) {
                if (rng() % 3 == 0) {
                    // Perturb graph G: toggle edge
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool had = (adj[u] >> v) & 1;
                    if (had) { adj[u] &= ~(1u << v); adj[v] &= ~(1u << u); }
                    else { adj[u] |= (1u << v); adj[v] |= (1u << u); }
                    if (!is_k5_free(n, adj)) {
                        if (had) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
                        else { adj[u] &= ~(1u << v); adj[v] &= ~(1u << u); }
                        continue;
                    }
                    double nxt = max_clique_avoiding_edges(n, adj, w);
                    double temp = 0.05 * (1.0 - (double)step / 1500.0) + 0.001;
                    if (nxt >= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((nxt - cur) / temp)) {
                        cur = nxt;
                    } else {
                        if (had) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
                        else { adj[u] &= ~(1u << v); adj[v] &= ~(1u << u); }
                    }
                } else {
                    // Perturb weights w
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    double delta = std::uniform_real_distribution<double>(-0.08, 0.08)(rng);
                    if (w[u] + delta < 0.0 || w[v] - delta < 0.0) continue;
                    w[u] += delta; w[v] -= delta;
                    double nxt = max_clique_avoiding_edges(n, adj, w);
                    double temp = 0.05 * (1.0 - (double)step / 1500.0) + 0.001;
                    if (nxt >= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((nxt - cur) / temp)) {
                        cur = nxt;
                    } else {
                        w[u] -= delta; w[v] += delta;
                    }
                }
                if (cur > global_best + 1e-9) {
                    global_best = cur;
                    best_adj = adj;
                    best_w = w;
                }
            }
        }
        std::cout << "n=" << n << " max_min_clique=" << std::fixed << std::setprecision(5) << global_best;
        if (global_best > 0.5 + 1e-4) {
            std::cout << "  EXCEEDS 1/2! w=[";
            for (int i = 0; i < n; ++i) std::cout << (i ? "," : "") << std::setprecision(3) << best_w[i];
            std::cout << "] nonedges(G_bar)=[";
            bool first = true;
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (!((best_adj[u] >> v) & 1)) {
                        if (!first) std::cout << ","; first = false;
                        std::cout << "(" << u << "," << v << ")";
                    }
            std::cout << "]";
        }
        std::cout << "\n";
    }
    return 0;
}
