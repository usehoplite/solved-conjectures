#include "sqk_common.hpp"
#include <iomanip>

// Test purely combinatorial conjecture:
// Let G be a K4-free undirected graph on n vertices, and H be a family of triangles of G
// such that NO edge {u, v} of G hits all triangles in H (i.e. for every edge uv in G,
// there exists T in H with T cap {u, v} = empty).
// Question: Can val(H) > 1/2?

struct UGraph {
    int n;
    std::vector<u64> adj;
    explicit UGraph(int n_) : n(n_), adj(n_, 0) {}
    void add_edge(int u, int v) { adj[u] |= (1ULL << v); adj[v] |= (1ULL << u); }
    void rem_edge(int u, int v) { adj[u] &= ~(1ULL << v); adj[v] &= ~(1ULL << u); }
    bool has_edge(int u, int v) const { return (adj[u] >> v) & 1ULL; }

    bool is_k4_free() const {
        for (int u = 0; u < n; ++u) {
            u64 nu = adj[u] & ~((1ULL << (u + 1)) - 1);
            u64 tmp = nu;
            while (tmp) {
                int v = __builtin_ctzll(tmp); tmp &= tmp - 1;
                u64 common = nu & adj[v] & ~((1ULL << (v + 1)) - 1);
                u64 t2 = common;
                while (t2) {
                    int w = __builtin_ctzll(t2); t2 &= t2 - 1;
                    if (common & adj[w]) return false;
                }
            }
        }
        return true;
    }

    std::vector<u64> all_triangles() const {
        std::vector<u64> tris;
        for (int u = 0; u < n; ++u) {
            u64 nu = adj[u] & ~((1ULL << (u + 1)) - 1);
            u64 tmp = nu;
            while (tmp) {
                int v = __builtin_ctzll(tmp); tmp &= tmp - 1;
                u64 common = nu & adj[v] & ~((1ULL << (v + 1)) - 1);
                while (common) {
                    int w = __builtin_ctzll(common); common &= common - 1;
                    tris.push_back((1ULL << u) | (1ULL << v) | (1ULL << w));
                }
            }
        }
        return tris;
    }

    bool no_edge_transversal(const std::vector<u64>& H) const {
        if (H.empty()) return false;
        for (int u = 0; u < n; ++u) {
            u64 nu = adj[u] & ~((1ULL << (u + 1)) - 1);
            while (nu) {
                int v = __builtin_ctzll(nu); nu &= nu - 1;
                u64 e = (1ULL << u) | (1ULL << v);
                bool avoided = false;
                for (u64 t : H) if ((t & e) == 0) { avoided = true; break; }
                if (!avoided) return false;
            }
        }
        return true;
    }
};

int main() {
    std::cout << std::fixed << std::setprecision(6);
    std::mt19937_64 rng(11223344ULL);
    std::uniform_real_distribution<double> U(0.0, 1.0);

    for (int n : {6, 7, 8, 9, 10, 12}) {
        double best_val = 0.0;
        int viol = 0, evals = 0;
        for (int r = 0; r < 120; ++r) {
            // Build random maximal K4-free graph
            UGraph G(n);
            std::vector<std::pair<int,int>> pairs;
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) pairs.push_back({u, v});
            std::shuffle(pairs.begin(), pairs.end(), rng);
            double p = 0.5 + 0.5 * ((r % 4) / 3.0);
            for (auto [u, v] : pairs) {
                if (U(rng) < p) {
                    G.add_edge(u, v);
                    if (!G.is_k4_free()) G.rem_edge(u, v);
                }
            }
            auto all_t = G.all_triangles();
            if (!G.no_edge_transversal(all_t)) continue;

            // Now try greedy pruning of H (removing triangles one by one while keeping no_edge_transversal)
            // to maximize val(H)!
            std::vector<u64> H = all_t;
            double cur_v = solve_fsqk_val(n, H);
            ++evals;
            if (cur_v > best_val) best_val = cur_v;
            if (cur_v > 0.5 + 1e-7) ++viol;

            // Randomly prune triangles to push val(H) up!
            for (int pass = 0; pass < 3; ++pass) {
                std::vector<u64> curH = all_t;
                std::shuffle(curH.begin(), curH.end(), rng);
                for (size_t i = 0; i < curH.size(); ) {
                    u64 saved = curH[i];
                    curH.erase(curH.begin() + i);
                    if (G.no_edge_transversal(curH)) {
                        double nv = solve_fsqk_val(n, curH);
                        ++evals;
                        if (nv > best_val) best_val = nv;
                        if (nv > 0.5 + 1e-7) {
                            ++viol;
                            std::cout << "VIOLATION n=" << n << " val=" << nv << " |H|=" << curH.size() << " tris:";
                            for (u64 t : curH) {
                                std::cout << " {";
                                bool f = true;
                                for (int k = 0; k < n; ++k) if ((t >> k) & 1) { if (!f) std::cout << ","; f = false; std::cout << k; }
                                std::cout << "}";
                            }
                            std::cout << "\n";
                            break;
                        }
                    } else {
                        curH.insert(curH.begin() + i, saved);
                        ++i;
                    }
                }
                if (viol) break;
            }
            if (viol) break;
        }
        std::cout << "[K4-free hypergraph n=" << n << "] evals=" << evals
                  << " max_val=" << best_val << " viol=" << viol << "\n";
    }
    return 0;
}
