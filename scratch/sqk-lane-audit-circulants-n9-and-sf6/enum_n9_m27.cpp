#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static const int N = 9;
static const uint16_t ALL = (1u << N) - 1;

static inline bool is_acyclic_mask(const uint16_t adj[N], uint16_t mask) {
    uint16_t rem = mask;
    while (rem) {
        uint16_t prog = 0;
        uint16_t cur = rem;
        while (cur) {
            int v = __builtin_ctz(cur);
            cur &= cur - 1;
            if ((adj[v] & rem) == 0) {
                rem &= ~(1u << v);
                prog = 1;
            }
        }
        if (!prog) return false;
    }
    return true;
}

static inline bool is_2_acyclic(const uint16_t adj[N], uint16_t Vmask) {
    int v0 = __builtin_ctz(Vmask);
    uint16_t rest = Vmask & ~(1u << v0);
    for (uint16_t sub = rest; ; sub = (sub - 1) & rest) {
        uint16_t A = sub | (1u << v0);
        uint16_t B = Vmask ^ A;
        if (is_acyclic_mask(adj, A) && is_acyclic_mask(adj, B)) return true;
        if (sub == 0) break;
    }
    return false;
}

static inline bool is_9_vertex_critical(const uint16_t adj[N]) {
    if (is_2_acyclic(adj, ALL)) return false;
    for (int v = 0; v < N; ++v)
        if (!is_2_acyclic(adj, ALL ^ (1u << v))) return false;
    return true;
}

bool has_2_cover(const uint16_t adj[N]) {
    vector<uint16_t> qks, covs;
    for (uint16_t Q = 1; Q < (1u << N); ++Q) {
        uint16_t nplus = 0, cur = Q;
        while (cur) { int v = __builtin_ctz(cur); cur &= cur - 1; nplus |= adj[v]; }
        if (nplus & Q) continue;
        uint16_t r1 = Q | nplus, r2 = r1;
        cur = nplus;
        while (cur) { int v = __builtin_ctz(cur); cur &= cur - 1; r2 |= adj[v]; }
        if (r2 == ALL) { qks.push_back(Q); covs.push_back(r1); }
    }
    int k = qks.size();
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            if ((qks[i] & qks[j]) == 0 && (covs[i] | covs[j]) == ALL)
                return true;
    return false;
}

struct Key128 {
    uint64_t hi, lo;
    bool operator<(const Key128& o) const { return hi != o.hi ? hi < o.hi : lo < o.lo; }
    bool operator==(const Key128& o) const { return hi == o.hi && lo == o.lo; }
};

Key128 canon_digraph(const uint16_t adj[N]) {
    int col[N];
    uint16_t radj[N] = {};
    for (int u = 0; u < N; ++u)
        for (int v = 0; v < N; ++v)
            if ((adj[u] >> v) & 1) radj[v] |= (1u << u);
    for (int v = 0; v < N; ++v)
        col[v] = (__builtin_popcount(adj[v]) << 4) | __builtin_popcount(radj[v]);
    for (int it = 0; it < 4; ++it) {
        vector<pair<vector<int>, int>> sigs(N);
        for (int v = 0; v < N; ++v) {
            vector<int> s = {col[v]};
            vector<int> outc, inc;
            for (int u = 0; u < N; ++u) {
                if ((adj[v] >> u) & 1) outc.push_back(col[u]);
                if ((radj[v] >> u) & 1) inc.push_back(col[u]);
            }
            sort(outc.begin(), outc.end());
            sort(inc.begin(), inc.end());
            s.push_back(-1); for (int x : outc) s.push_back(x);
            s.push_back(-2); for (int x : inc) s.push_back(x);
            sigs[v] = {s, v};
        }
        sort(sigs.begin(), sigs.end());
        int nc = 0;
        for (int i = 0; i < N; ++i) {
            if (i > 0 && sigs[i].first != sigs[i - 1].first) nc++;
            col[sigs[i].second] = nc;
        }
    }
    int maxc = *max_element(col, col + N);
    vector<vector<int>> groups(maxc + 1);
    for (int v = 0; v < N; ++v) groups[col[v]].push_back(v);
    Key128 best = {~0ULL, ~0ULL};
    int perm[N];
    function<void(int, int)> dfs = [&](int g, int pos) {
        if (g == (int)groups.size()) {
            __uint128_t val = 0;
            for (int i = 0; i < N; ++i) {
                int u = perm[i];
                for (int j = 0; j < N; ++j) {
                    if (i == j) continue;
                    val = (val << 1) | ((adj[u] >> perm[j]) & 1);
                }
            }
            Key128 k = {(uint64_t)(val >> 64), (uint64_t)val};
            if (k < best) best = k;
            return;
        }
        auto& grp = groups[g];
        sort(grp.begin(), grp.end());
        do {
            for (int i = 0; i < (int)grp.size(); ++i) perm[pos + i] = grp[i];
            dfs(g + 1, pos + grp.size());
        } while (next_permutation(grp.begin(), grp.end()));
    };
    dfs(0, 0);
    return best;
}

// Canonicalize undirected graph on 9 vertices (36 bits -> uint64_t)
uint64_t canon_undir(const uint16_t uadj[N]) {
    int col[N];
    for (int v = 0; v < N; ++v) col[v] = __builtin_popcount(uadj[v]);
    for (int it = 0; it < 4; ++it) {
        vector<pair<vector<int>, int>> sigs(N);
        for (int v = 0; v < N; ++v) {
            vector<int> s = {col[v]};
            vector<int> nc;
            for (int u = 0; u < N; ++u) if ((uadj[v] >> u) & 1) nc.push_back(col[u]);
            sort(nc.begin(), nc.end());
            for (int x : nc) s.push_back(x);
            sigs[v] = {s, v};
        }
        sort(sigs.begin(), sigs.end());
        int nc = 0;
        for (int i = 0; i < N; ++i) {
            if (i > 0 && sigs[i].first != sigs[i - 1].first) nc++;
            col[sigs[i].second] = nc;
        }
    }
    int maxc = *max_element(col, col + N);
    vector<vector<int>> groups(maxc + 1);
    for (int v = 0; v < N; ++v) groups[col[v]].push_back(v);
    uint64_t best = ~0ULL;
    int perm[N];
    function<void(int, int)> dfs = [&](int g, int pos) {
        if (g == (int)groups.size()) {
            uint64_t val = 0;
            for (int i = 0; i < N; ++i)
                for (int j = i + 1; j < N; ++j)
                    val = (val << 1) | ((uadj[perm[i]] >> perm[j]) & 1);
            if (val < best) best = val;
            return;
        }
        auto& grp = groups[g];
        sort(grp.begin(), grp.end());
        do {
            for (int i = 0; i < (int)grp.size(); ++i) perm[pos + i] = grp[i];
            dfs(g + 1, pos + grp.size());
        } while (next_permutation(grp.begin(), grp.end()));
    };
    dfs(0, 0);
    return best;
}

// Generate all non-isomorphic undirected graphs on 9 vertices with E edges and max degree <= 3
vector<array<uint16_t, N>> gen_complements(int E_target) {
    // Build layer by layer from 0 edges to E_target edges, deduplicating canonically at each layer!
    map<uint64_t, array<uint16_t, N>> cur;
    array<uint16_t, N> empty{};
    cur[0] = empty;
    for (int e = 0; e < E_target; ++e) {
        map<uint64_t, array<uint16_t, N>> nxt;
        for (auto& [k, g] : cur) {
            for (int u = 0; u < N; ++u) {
                if (__builtin_popcount(g[u]) >= 3) continue;
                for (int v = u + 1; v < N; ++v) {
                    if ((g[u] >> v) & 1) continue;
                    if (__builtin_popcount(g[v]) >= 3) continue;
                    auto g2 = g;
                    g2[u] |= (1u << v);
                    g2[v] |= (1u << u);
                    uint64_t ck = canon_undir(g2.data());
                    if (nxt.find(ck) == nxt.end()) nxt[ck] = g2;
                }
            }
        }
        cur.swap(nxt);
    }
    vector<array<uint16_t, N>> res;
    for (auto& [k, g] : cur) res.push_back(g);
    return res;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    auto comps = gen_complements(9);
    cout << "Generated " << comps.size() << " non-isomorphic 9-vertex, 9-edge, Delta<=3 complement graphs.\n";

    // First, test ONLY the 4 2-regular complements (3-regular digraphs) to see timing!
    vector<int> reg_idx;
    for (int idx = 0; idx < (int)comps.size(); ++idx) {
        bool is2reg = true;
        for (int v = 0; v < N; ++v) if (__builtin_popcount(comps[idx][v]) != 2) is2reg = false;
        if (is2reg) reg_idx.push_back(idx);
    }
    cout << "Number of 2-regular complements (for 3-regular digraphs): " << reg_idx.size() << "\n";

    // For each complement graph, enumerate all orientations of K_9 \ comp with indeg[v] == 3 for all v!
    // Wait: use vertex-by-vertex backtracking with forced-edge propagation!
    long long total_orientations = 0;
    long long total_non2 = 0;
    long long total_9crit = 0;
    map<Key128, array<uint16_t, N>> crit_classes;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int idx = 0; idx < (int)comps.size(); ++idx) {
        const auto& comp = comps[idx];
        // Build edge list of G = K_9 \ comp, ordered by vertex
        uint16_t G[N];
        int degG[N];
        for (int v = 0; v < N; ++v) {
            G[v] = (ALL ^ (1u << v)) ^ comp[v];
            degG[v] = __builtin_popcount(G[v]);
        }
        // Backtrack on vertices v = 0..8: choose in-neighbors of v among undecided incident edges!
        // State: undecided[v] bitmask, adj[v] out-arcs, indeg[v] current in-degree
        long long loc_ori = 0, loc_non2 = 0, loc_crit = 0;
        vector<pair<Key128, array<uint16_t, N>>> loc_found;

        uint16_t adj[N] = {};
        uint16_t und[N];
        int indeg[N] = {};
        for (int v = 0; v < N; ++v) und[v] = G[v];

        // Recursive solver with unit propagation:
        // At each step, propagate forced edges:
        //   - if indeg[v] == 3: all undecided edges incident to v must point OUT of v (into neighbor u!)
        //   - if indeg[v] + popcount(und[v]) == 3: all undecided edges incident to v must point IN to v!
        //   - if indeg[v] > 3 or indeg[v] + popcount(und[v]) < 3: contradiction!
        function<void(uint16_t*, uint16_t*, int*)> solve = [&](uint16_t cur_adj[N], uint16_t cur_und[N], int cur_in[N]) {
            // Propagate
            bool changed = true;
            while (changed) {
                changed = false;
                for (int v = 0; v < N; ++v) {
                    int ucnt = __builtin_popcount(cur_und[v]);
                    if (cur_in[v] > 3 || cur_in[v] + ucnt < 3) return;
                    if (ucnt == 0) continue;
                    if (cur_in[v] == 3) {
                        // all undecided at v point v -> u
                        uint16_t m = cur_und[v];
                        cur_und[v] = 0;
                        while (m) {
                            int u = __builtin_ctz(m); m &= m - 1;
                            cur_und[u] &= ~(1u << v);
                            cur_adj[v] |= (1u << u);
                            cur_in[u]++;
                            if (cur_in[u] > 3) return;
                        }
                        changed = true;
                    } else if (cur_in[v] + ucnt == 3) {
                        // all undecided at v point u -> v
                        uint16_t m = cur_und[v];
                        cur_und[v] = 0;
                        while (m) {
                            int u = __builtin_ctz(m); m &= m - 1;
                            cur_und[u] &= ~(1u << v);
                            cur_adj[u] |= (1u << v);
                            cur_in[v]++;
                        }
                        changed = true;
                    }
                }
            }
            // Pick vertex with smallest positive ucnt (MRV heuristic!)
            int best_v = -1, best_uc = 99;
            for (int v = 0; v < N; ++v) {
                int uc = __builtin_popcount(cur_und[v]);
                if (uc > 0 && uc < best_uc) { best_uc = uc; best_v = v; }
            }
            if (best_v == -1) {
                // Complete orientation!
                loc_ori++;
                if (!is_2_acyclic(cur_adj, ALL)) {
                    loc_non2++;
                    if (is_9_vertex_critical(cur_adj)) {
                        loc_crit++;
                        Key128 k = canon_digraph(cur_adj);
                        array<uint16_t, N> snap;
                        for (int i = 0; i < N; ++i) snap[i] = cur_adj[i];
                        loc_found.push_back({k, snap});
                    }
                }
                return;
            }
            // Branch on first undecided edge (best_v, u)
            int u = __builtin_ctz(cur_und[best_v]);
            // Branch 1: u -> best_v
            {
                uint16_t na[N], nu[N]; int ni[N];
                memcpy(na, cur_adj, sizeof(na)); memcpy(nu, cur_und, sizeof(nu)); memcpy(ni, cur_in, sizeof(ni));
                nu[best_v] &= ~(1u << u); nu[u] &= ~(1u << best_v);
                na[u] |= (1u << best_v); ni[best_v]++;
                solve(na, nu, ni);
            }
            // Branch 2: best_v -> u
            {
                uint16_t na[N], nu[N]; int ni[N];
                memcpy(na, cur_adj, sizeof(na)); memcpy(nu, cur_und, sizeof(nu)); memcpy(ni, cur_in, sizeof(ni));
                nu[best_v] &= ~(1u << u); nu[u] &= ~(1u << best_v);
                na[best_v] |= (1u << u); ni[u]++;
                solve(na, nu, ni);
            }
        };

        solve(adj, und, indeg);

        #pragma omp critical
        {
            total_orientations += loc_ori;
            total_non2 += loc_non2;
            total_9crit += loc_crit;
            for (auto& [k, g] : loc_found) {
                if (crit_classes.find(k) == crit_classes.end()) crit_classes[k] = g;
            }
        }
    }

    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "EXHAUSTIVE m=27 (all d^-=3, d^+>=2) DONE in " << sec << " s!\n";
    cout << "  Total orientations checked: " << total_orientations << "\n";
    cout << "  Total non-2-acyclic:        " << total_non2 << "\n";
    cout << "  Total 9-vertex-critical:    " << total_9crit << "\n";
    cout << "  Unique 9-crit iso classes:  " << crit_classes.size() << "\n";

    int fail2 = 0, idx = 0;
    for (auto& [k, g] : crit_classes) {
        bool c2 = has_2_cover(g.data());
        if (!c2) fail2++;
        vector<int> ods;
        for (int v = 0; v < N; ++v) ods.push_back(__builtin_popcount(g[v]));
        sort(ods.begin(), ods.end());
        cout << "  Class #" << ++idx << " out-degs=";
        for (int x : ods) cout << x;
        cout << " 2-cover=" << c2 << " adj=[";
        for (int v = 0; v < N; ++v) cout << (v ? "," : "") << g[v];
        cout << "]\n";
    }
    cout << "Total 2-cover failures among ALL m=27 9-vertex-critical classes: " << fail2 << "\n";
    return 0;
}
