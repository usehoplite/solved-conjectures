#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out_adj, in_adj;
    Digraph(int n_ = 0) : n(n_), out_adj(n_, 0), in_adj(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out_adj[u] |= (1ULL << v);
        in_adj[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out_adj[u] &= ~(1ULL << v);
        in_adj[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out_adj[u] >> v) & 1ULL; }
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in_adj[v] == 0) return false;
        return true;
    }
    uint64_t Nplus_closed(uint64_t S) const {
        uint64_t res = S, tmp = S;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; res |= out_adj[u]; }
        return res;
    }
    uint64_t Npp_closed(uint64_t S) const { return Nplus_closed(Nplus_closed(S)); }
    bool has_indep_3() const {
        vector<uint64_t> undir(n, 0);
        for (int u = 0; u < n; ++u) undir[u] = out_adj[u] | in_adj[u] | (1ULL << u);
        uint64_t full = (1ULL << n) - 1;
        for (int a = 0; a < n; ++a) {
            uint64_t cand_b = full & ~undir[a];
            cand_b &= ~((1ULL << (a + 1)) - 1);
            while (cand_b) {
                int b = __builtin_ctzll(cand_b); cand_b &= cand_b - 1;
                uint64_t cand_c = cand_b & ~undir[b];
                if (cand_c) return true;
            }
        }
        return false;
    }
    vector<uint64_t> all_qks() const {
        uint64_t full = (1ULL << n) - 1;
        vector<uint64_t> undir(n, 0);
        for (int u = 0; u < n; ++u) undir[u] = out_adj[u] | in_adj[u];
        vector<uint64_t> qks;
        // For alpha <= 2, only sizes 1 and 2 exist, but let's be general
        function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t cur, uint64_t forbidden) {
            if (idx == n) {
                if (cur != 0 && Npp_closed(cur) == full) qks.push_back(cur);
                return;
            }
            if (!(forbidden & (1ULL << idx))) dfs(idx + 1, cur | (1ULL << idx), forbidden | undir[idx]);
            dfs(idx + 1, cur, forbidden);
        };
        dfs(0, 0, 0);
        return qks;
    }
};

int main() {
    mt19937 rng(20261204);

    cout << "=== [1] Search for alpha(D) <= 2 source-free digraph with a QK intersecting ALL other QKs ===\n";
    for (int allow_digons : {0, 1}) {
        for (int n : {4, 5, 6, 7, 8, 9, 10}) {
            int tested = 0, hits = 0, king_hits = 0;
            Digraph witness(n);
            uint64_t wit_q = 0;
            int trials = (n <= 8) ? 5000 : 2000;
            for (int t = 0; t < trials; ++t) {
                // Generate a dense graph so alpha(D) <= 2 is likely (complement is triangle-free!)
                // Start from a tournament (or dense digraph) and delete a triangle-free set of non-edges
                Digraph D(n);
                // Build random triangle-free complement graph (e.g., bipartite or random with few non-edges)
                int k_non = rng() % (n * n / 4 + 1);
                vector<vector<int>> non_edge(n, vector<int>(n, 0));
                for (int e = 0; e < k_non; ++e) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || non_edge[u][v]) continue;
                    // Check if adding non-edge (u,v) creates a triangle in non_edge
                    bool tri = false;
                    for (int w = 0; w < n; ++w) if (non_edge[u][w] && non_edge[v][w]) { tri = true; break; }
                    if (!tri) { non_edge[u][v] = non_edge[v][u] = 1; }
                }
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        if (non_edge[u][v]) continue;
                        if (!allow_digons) {
                            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                        } else {
                            int r = rng() % 3;
                            if (r == 0) D.add_arc(u, v);
                            else if (r == 1) D.add_arc(v, u);
                            else { D.add_arc(u, v); D.add_arc(v, u); }
                        }
                    }
                }
                if (!D.is_source_free() || D.has_indep_3()) continue;
                tested++;
                auto qks = D.all_qks();
                for (uint64_t q : qks) {
                    bool hits_all = true;
                    for (uint64_t q2 : qks) {
                        if ((q & q2) == 0) { hits_all = false; break; }
                    }
                    if (hits_all) {
                        hits++;
                        if (__builtin_popcountll(q) == 1) king_hits++;
                        witness = D;
                        wit_q = q;
                        break;
                    }
                }
            }
            cout << "  digons=" << allow_digons << " n=" << n << " tested=" << tested
                 << " hits=" << hits << " (king_hits=" << king_hits << ")\n";
            if (hits > 0 && n <= 7) {
                cout << "    Witness Q*=";
                for (int u = 0; u < n; ++u) if (wit_q & (1ULL << u)) cout << u << ",";
                cout << " | QKs=";
                auto qks = witness.all_qks();
                for (uint64_t q : qks) {
                    cout << "{";
                    for (int u = 0; u < n; ++u) if (q & (1ULL << u)) cout << u << ",";
                    cout << "} ";
                }
                cout << "\n    Arcs: ";
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v)
                        if (witness.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
                cout << "\n";
            }
        }
    }

    cout << "\n=== [2] Check ALL dominating feasible solutions on GKTY-14 under Cyclic Fano Order ===\n";
    // In GKTY-14 (Paley_7+), minimal QKs are F_k = {k} U {q_{k-1}, q_{k-2}, q_{k-4}} for k=0..6.
    // Under cyclic Fano order: at q_v, F_{v+4} > F_{v+2} > F_{v+1} > (all non-minimal QKs).
    // Notice any dominating feasible solution x cannot put positive weight on non-minimal QKs?
    // Wait: let's check ALL minimal-QK subsets S (2^7 = 128) and see which can support a dominating feasible x!
    // Actually, let's check if ANY subset of the 7 minimal QKs (even with non-minimal QKs!) can dominate all 7 minimal QKs with sum < 2!
    {
        // Minimal QK F_k contains sinks (k-1)%7, (k-2)%7, (k-4)%7
        // Rank at sink v: F_{(v+1)%7} -> 1, F_{(v+2)%7} -> 2, F_{(v+4)%7} -> 3
        int rank_at[7][7];
        memset(rank_at, 0, sizeof(rank_at));
        for (int v = 0; v < 7; ++v) {
            rank_at[v][(v + 1) % 7] = 1;
            rank_at[v][(v + 2) % 7] = 2;
            rank_at[v][(v + 4) % 7] = 3;
        }
        // Suppose x is ANY dominating feasible solution (even allowing non-minimal QKs!).
        // Since minimal QKs are ranked ABOVE all non-minimal QKs at every sink,
        // to dominate a minimal QK F_k at some tight sink v in F_k, NO non-minimal QK in supp(x) can contain v!
        // (And king k is only in F_k and its supersets; if king k is tight with only F_k, then x_{F_k} = 1,
        //  which makes q_{k-1}, q_{k-2}, q_{k-4} tight with F_k, so F_{k-1} is NOT dominated because F_k is rank 2 at q_{k-2} while F_{k-1} is rank 1? Wait: check!)
        // Let's check for EVERY subset T_sinks of {0..6} and every subset S of minimal QKs {0..6}:
        // Can S dominate all 7 minimal QKs using tight rows in T_sinks (plus possibly tight kings)?
        int dom_subsets = 0;
        for (int mask = 1; mask < (1 << 7); ++mask) {
            // Check if there exists x >= 0 supported on mask (just minimal QKs) with sum_{k ni v} x_k <= 1
            // First, which sinks v can be tight? Only sinks with at least 1 k in mask containing v!
            // If sink v is tight, min rank among {k in mask : v in F_k} dominates all F_j with rank <= min_rank!
            int dom_mask = 0;
            for (int v = 0; v < 7; ++v) {
                int min_r = 99;
                for (int k = 0; k < 7; ++k) {
                    if ((mask & (1 << k)) && rank_at[v][k] > 0) {
                        min_r = min(min_r, rank_at[v][k]);
                    }
                }
                if (min_r < 99) {
                    for (int j = 0; j < 7; ++j) {
                        if (rank_at[v][j] > 0 && rank_at[v][j] <= min_r) dom_mask |= (1 << j);
                    }
                }
            }
            if (dom_mask == 127) {
                dom_subsets++;
                int sz = __builtin_popcount(mask);
                if (sz <= 5 || sz == 7) {
                    cout << "  Dominating minimal-QK support mask (size " << sz << "): ";
                    for (int k = 0; k < 7; ++k) if (mask & (1 << k)) cout << "F" << k << " ";
                    cout << "\n";
                }
            }
        }
        cout << "  Total subsets of {F0..F6} whose tight-sink domination covers all 7 minimal QKs: " << dom_subsets << "\n";
    }

    return 0;
}
