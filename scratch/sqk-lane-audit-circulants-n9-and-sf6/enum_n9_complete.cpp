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

// Canonicalize undirected graph on 8 vertices (28 bits -> uint32_t)
uint32_t canon_undir8(const uint8_t uadj[8]) {
    int col[8];
    for (int v = 0; v < 8; ++v) col[v] = __builtin_popcount(uadj[v]);
    for (int it = 0; it < 4; ++it) {
        vector<pair<vector<int>, int>> sigs(8);
        for (int v = 0; v < 8; ++v) {
            vector<int> s = {col[v]};
            vector<int> nc;
            for (int u = 0; u < 8; ++u) if ((uadj[v] >> u) & 1) nc.push_back(col[u]);
            sort(nc.begin(), nc.end());
            for (int x : nc) s.push_back(x);
            sigs[v] = {s, v};
        }
        sort(sigs.begin(), sigs.end());
        int nc = 0;
        for (int i = 0; i < 8; ++i) {
            if (i > 0 && sigs[i].first != sigs[i - 1].first) nc++;
            col[sigs[i].second] = nc;
        }
    }
    int maxc = *max_element(col, col + 8);
    vector<vector<int>> groups(maxc + 1);
    for (int v = 0; v < 8; ++v) groups[col[v]].push_back(v);
    uint32_t best = ~0U;
    int perm[8];
    function<void(int, int)> dfs = [&](int g, int pos) {
        if (g == (int)groups.size()) {
            uint32_t val = 0;
            for (int i = 0; i < 8; ++i)
                for (int j = i + 1; j < 8; ++j)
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

// Generate all non-isomorphic undirected graphs on 8 vertices with E=10 edges and max degree <= 3
// Wait: in Case 2, v0=8 has degree 8 in G (isolated in comp).
// The remaining 8 vertices {0..7} each have d^-(v) = 3 and d^+(v) >= 2 in G, so deg_G(v) >= 5,
// meaning deg_comp(v) <= 8 - 5 = 3!
vector<array<uint8_t, 8>> gen_complements8(int E_target) {
    map<uint32_t, array<uint8_t, 8>> cur;
    array<uint8_t, 8> empty{};
    cur[0] = empty;
    for (int e = 0; e < E_target; ++e) {
        map<uint32_t, array<uint8_t, 8>> nxt;
        for (auto& [k, g] : cur) {
            for (int u = 0; u < 8; ++u) {
                if (__builtin_popcount(g[u]) >= 3) continue;
                for (int v = u + 1; v < 8; ++v) {
                    if ((g[u] >> v) & 1) continue;
                    if (__builtin_popcount(g[v]) >= 3) continue;
                    auto g2 = g;
                    g2[u] |= (1u << v);
                    g2[v] |= (1u << u);
                    uint32_t ck = canon_undir8(g2.data());
                    if (nxt.find(ck) == nxt.end()) nxt[ck] = g2;
                }
            }
        }
        cur.swap(nxt);
    }
    vector<array<uint8_t, 8>> res;
    for (auto& [k, g] : cur) res.push_back(g);
    return res;
}

int main() {
    // PART 1: Check arc-criticality of ALL 9 Case 1 (m=27) classes!
    vector<array<uint16_t, N>> case1 = {
        {416,200,336,261,131,70,25,44,50},
        {416,200,336,261,67,134,41,28,50},
        {352,200,400,133,35,262,44,81,26},
        {208,276,352,69,392,19,162,14,41},
        {208,276,104,321,392,19,162,14,37},
        {400,196,104,321,266,19,161,28,38},
        {208,388,104,321,266,19,162,28,37},
        {96,20,208,385,296,204,266,19,39},
        {144,336,74,193,168,7,289,262,60}
    };
    cout << "=== PART 1: Arc-criticality of all 9 Case 1 (m=27) classes ===\n";
    int total_non2_sub_case1 = 0;
    for (int i = 0; i < (int)case1.size(); ++i) {
        auto g = case1[i];
        int crit_arcs = 0, non_crit_arcs = 0;
        for (int u = 0; u < N; ++u) {
            for (int v = 0; v < N; ++v) {
                if ((g[u] >> v) & 1) {
                    g[u] ^= (1u << v);
                    if (is_2_acyclic(g.data(), ALL)) crit_arcs++;
                    else { non_crit_arcs++; total_non2_sub_case1++; }
                    g[u] ^= (1u << v);
                }
            }
        }
        cout << "  Class #" << (i + 1) << ": arc-critical=" << crit_arcs << "/27, non-critical=" << non_crit_arcs << "\n";
    }

    // PART 2: Exhaustive enumeration of Case 2 (m=26: v0=8 has d^-=2, d^+=6; v=0..7 have d^-=3, d^+>=2)
    auto t0 = chrono::steady_clock::now();
    auto comps8 = gen_complements8(10);
    cout << "\n=== PART 2: Exhaustive Case 2 (m=26) ===\n";
    cout << "Generated " << comps8.size() << " non-isomorphic 8-vertex, 10-edge, Delta<=3 complements.\n";

    int target_in[N] = {3, 3, 3, 3, 3, 3, 3, 3, 2};
    long long tot_ori = 0, tot_non2 = 0, tot_9crit = 0;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int idx = 0; idx < (int)comps8.size(); ++idx) {
        uint16_t G[N];
        for (int v = 0; v < 8; ++v) G[v] = (ALL ^ (1u << v)) ^ (uint16_t)comps8[idx][v];
        G[8] = ALL ^ (1u << 8); // v0=8 adjacent to all 0..7

        long long loc_ori = 0, loc_non2 = 0, loc_crit = 0;
        uint16_t adj[N] = {};
        uint16_t und[N];
        int indeg[N] = {};
        for (int v = 0; v < N; ++v) und[v] = G[v];

        function<void(uint16_t*, uint16_t*, int*)> solve = [&](uint16_t cur_adj[N], uint16_t cur_und[N], int cur_in[N]) {
            bool changed = true;
            while (changed) {
                changed = false;
                for (int v = 0; v < N; ++v) {
                    int ucnt = __builtin_popcount(cur_und[v]);
                    int tgt = target_in[v];
                    if (cur_in[v] > tgt || cur_in[v] + ucnt < tgt) return;
                    if (ucnt == 0) continue;
                    if (cur_in[v] == tgt) {
                        uint16_t m = cur_und[v];
                        cur_und[v] = 0;
                        while (m) {
                            int u = __builtin_ctz(m); m &= m - 1;
                            cur_und[u] &= ~(1u << v);
                            cur_adj[v] |= (1u << u);
                            cur_in[u]++;
                            if (cur_in[u] > target_in[u]) return;
                        }
                        changed = true;
                    } else if (cur_in[v] + ucnt == tgt) {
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
            int best_v = -1, best_uc = 99;
            for (int v = 0; v < N; ++v) {
                int uc = __builtin_popcount(cur_und[v]);
                if (uc > 0 && uc < best_uc) { best_uc = uc; best_v = v; }
            }
            if (best_v == -1) {
                loc_ori++;
                if (!is_2_acyclic(cur_adj, ALL)) {
                    loc_non2++;
                    if (is_9_vertex_critical(cur_adj)) loc_crit++;
                }
                return;
            }
            int u = __builtin_ctz(cur_und[best_v]);
            {
                uint16_t na[N], nu[N]; int ni[N];
                memcpy(na, cur_adj, sizeof(na)); memcpy(nu, cur_und, sizeof(nu)); memcpy(ni, cur_in, sizeof(ni));
                nu[best_v] &= ~(1u << u); nu[u] &= ~(1u << best_v);
                na[u] |= (1u << best_v); ni[best_v]++;
                solve(na, nu, ni);
            }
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
            tot_ori += loc_ori;
            tot_non2 += loc_non2;
            tot_9crit += loc_crit;
        }
    }
    auto t1 = chrono::steady_clock::now();
    cout << "EXHAUSTIVE Case 2 (m=26) DONE in " << chrono::duration<double>(t1 - t0).count() << " s!\n";
    cout << "  Total orientations checked: " << tot_ori << "\n";
    cout << "  Total non-2-acyclic:        " << tot_non2 << "\n";
    cout << "  Total 9-vertex-critical:    " << tot_9crit << "\n";
    return 0;
}
