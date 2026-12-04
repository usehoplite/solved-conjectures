#include "sqk_common.hpp"
#include <iomanip>

// Deeper dual SA for K_5-free and K_6-free clique hypergraph minimax with singleton+pair avoidance.

double eval_k_free(int n, int max_k, const std::vector<uint32_t>& adj, const std::vector<double>& w) {
    std::vector<std::pair<uint32_t, double>> cliques;
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t cand, int sz, double cw) -> void {
        if (sz > 0) cliques.push_back({cur, cw});
        if (sz == max_k) return;
        while (cand) {
            int v = __builtin_ctz(cand);
            cand &= cand - 1;
            self(self, cur | (1u << v), cand & adj[v], sz + 1, cw + w[v]);
        }
    };
    dfs(dfs, 0, (1u << n) - 1, 0, 0.0);

    double min_val = 1.0;
    for (int u = 0; u < n; ++u) {
        uint32_t m = (1u << u);
        double best = 0.0;
        for (auto& [cm, cw] : cliques) if ((cm & m) == 0 && cw > best) best = cw;
        if (best < min_val) min_val = best;
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!((adj[u] >> v) & 1)) continue;
            uint32_t m = (1u << u) | (1u << v);
            double best = 0.0;
            for (auto& [cm, cw] : cliques) if ((cm & m) == 0 && cw > best) best = cw;
            if (best < min_val) min_val = best;
        }
    }
    return min_val;
}

bool is_k_free(int n, int max_k, const std::vector<uint32_t>& adj) {
    // true if omega(G) <= max_k
    bool ok = true;
    auto dfs = [&](auto&& self, uint32_t cand, int sz) -> void {
        if (!ok) return;
        if (sz > max_k) { ok = false; return; }
        if (sz + __builtin_popcount(cand) <= max_k) return;
        while (cand) {
            int v = __builtin_ctz(cand);
            cand &= cand - 1;
            self(self, cand & adj[v], sz + 1);
            if (!ok) return;
        }
    };
    dfs(dfs, (1u << n) - 1, 0);
    return ok;
}

int main() {
    std::mt19937_64 rng(31415926);
    for (int max_k : {4, 5}) {
        std::cout << "=== Deep Dual SA for K_" << (max_k + 1) << "-free (omega <= " << max_k << ") ===\n";
        for (int n = max_k + 2; n <= 10; ++n) {
            double best_all = 0.0;
            std::vector<uint32_t> best_adj;
            std::vector<double> best_w;
            for (int trial = 0; trial < 80; ++trial) {
                std::vector<uint32_t> adj(n, 0);
                std::vector<std::pair<int,int>> pairs;
                for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) pairs.push_back({u, v});
                std::shuffle(pairs.begin(), pairs.end(), rng);
                for (auto [u, v] : pairs) {
                    adj[u] |= (1u << v); adj[v] |= (1u << u);
                    if (!is_k_free(n, max_k, adj)) {
                        adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
                    }
                }
                std::vector<double> w(n, 1.0 / n);
                double cur = eval_k_free(n, max_k, adj, w);
                for (int step = 0; step < 2500; ++step) {
                    if (rng() % 3 == 0) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        bool had = (adj[u] >> v) & 1;
                        if (had) { adj[u] &= ~(1u << v); adj[v] &= ~(1u << u); }
                        else { adj[u] |= (1u << v); adj[v] |= (1u << u); }
                        if (!is_k_free(n, max_k, adj)) {
                            if (had) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
                            else { adj[u] &= ~(1u << v); adj[v] &= ~(1u << u); }
                            continue;
                        }
                        double nxt = eval_k_free(n, max_k, adj, w);
                        double temp = 0.04 * (1.0 - (double)step / 2500.0) + 0.0005;
                        if (nxt >= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((nxt - cur) / temp))
                            cur = nxt;
                        else {
                            if (had) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
                            else { adj[u] &= ~(1u << v); adj[v] &= ~(1u << u); }
                        }
                    } else {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        double delta = std::uniform_real_distribution<double>(-0.08, 0.08)(rng);
                        if (w[u] + delta < 0.0 || w[v] - delta < 0.0) continue;
                        w[u] += delta; w[v] -= delta;
                        double nxt = eval_k_free(n, max_k, adj, w);
                        double temp = 0.04 * (1.0 - (double)step / 2500.0) + 0.0005;
                        if (nxt >= cur || std::uniform_real_distribution<double>(0, 1)(rng) < std::exp((nxt - cur) / temp))
                            cur = nxt;
                        else { w[u] -= delta; w[v] += delta; }
                    }
                    if (cur > best_all + 1e-9) {
                        best_all = cur; best_adj = adj; best_w = w;
                    }
                }
            }
            std::cout << "  n=" << n << " max_min_clique=" << std::fixed << std::setprecision(5) << best_all;
            if (best_all > 0.5 + 1e-4) {
                std::cout << "  EXCEEDS 1/2! w=[";
                for (int i = 0; i < n; ++i) std::cout << (i ? "," : "") << std::setprecision(3) << best_w[i];
                std::cout << "] G_bar=[";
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
    }
    return 0;
}
