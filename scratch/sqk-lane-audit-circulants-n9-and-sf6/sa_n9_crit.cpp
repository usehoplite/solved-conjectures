#include <bits/stdc++.h>
using namespace std;

static const int N = 9;
static const uint16_t ALL = (1u << N) - 1;

bool is_acyclic_mask(const uint16_t adj[N], uint16_t mask) {
    uint16_t rem = mask;
    while (rem) {
        uint16_t progressed = 0;
        uint16_t cur = rem;
        while (cur) {
            int v = __builtin_ctz(cur);
            cur &= cur - 1;
            if ((adj[v] & rem) == 0) {
                rem &= ~(1u << v);
                progressed = 1;
            }
        }
        if (!progressed) return false;
    }
    return true;
}

int count_2_acyclic_colorings(const uint16_t adj[N], uint16_t Vmask) {
    int v0 = __builtin_ctz(Vmask);
    uint16_t rest = Vmask & ~(1u << v0);
    int cnt = 0;
    for (uint16_t sub = rest; ; sub = (sub - 1) & rest) {
        uint16_t A = sub | (1u << v0);
        uint16_t B = Vmask ^ A;
        if (is_acyclic_mask(adj, A) && is_acyclic_mask(adj, B)) cnt++;
        if (sub == 0) break;
    }
    return cnt;
}

bool is_2_acyclic(const uint16_t adj[N], uint16_t Vmask) {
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

bool is_9_vertex_critical(const uint16_t adj[N]) {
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

// Canonicalize up to isomorphism (exact WL + permutation)
uint64_t pack_adj(const uint16_t adj[N], const int perm[N]) {
    // 9*8 = 72 bits -> use __uint128_t
    return 0;
}

struct Key128 {
    uint64_t hi, lo;
    bool operator<(const Key128& o) const { return hi != o.hi ? hi < o.hi : lo < o.lo; }
    bool operator==(const Key128& o) const { return hi == o.hi && lo == o.lo; }
};

Key128 canon_key(const uint16_t adj[N]) {
    // WL refinement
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
            vector<int> s;
            s.push_back(col[v]);
            vector<int> outc, inc;
            for (int u = 0; u < N; ++u) {
                if ((adj[v] >> u) & 1) outc.push_back(col[u]);
                if ((radj[v] >> u) & 1) inc.push_back(col[u]);
            }
            sort(outc.begin(), outc.end());
            sort(inc.begin(), inc.end());
            s.push_back(-1);
            for (int x : outc) s.push_back(x);
            s.push_back(-2);
            for (int x : inc) s.push_back(x);
            sigs[v] = {s, v};
        }
        sort(sigs.begin(), sigs.end());
        int nc = 0;
        for (int i = 0; i < N; ++i) {
            if (i > 0 && sigs[i].first != sigs[i - 1].first) nc++;
            col[sigs[i].second] = nc;
        }
    }
    vector<vector<int>> groups;
    int maxc = *max_element(col, col + N);
    groups.resize(maxc + 1);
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

int main() {
    mt19937 rng(20261204);
    set<Key128> found_9crit;
    set<Key128> found_non2;
    int fail_2cov = 0;
    int min_m_9crit = 99;
    map<int, int> m_hist;
    map<string, int> deg_hist;

    // Run 400 SA restarts to minimize number of 2-acyclic colorings among oriented Delta^- <= 3 digraphs
    for (int run = 0; run < 400; ++run) {
        uint16_t adj[N] = {};
        int indeg[N] = {};
        // Initialize random oriented graph with indeg <= 3 (try to pack ~24-27 arcs)
        vector<pair<int,int>> pairs;
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        for (auto [u, v] : pairs) {
            if (rng() & 1) swap(u, v);
            if (indeg[v] < 3) { adj[u] |= (1u << v); indeg[v]++; }
            else if (indeg[u] < 3) { adj[v] |= (1u << u); indeg[u]++; }
        }
        int cur_score = count_2_acyclic_colorings(adj, ALL);
        for (int step = 0; step < 4000 && cur_score > 0; ++step) {
            // Propose a move: either add an arc, remove an arc, flip an arc, or swap two arcs
            uint16_t nadj[N];
            int nindeg[N];
            memcpy(nadj, adj, sizeof(adj));
            memcpy(nindeg, indeg, sizeof(indeg));

            int move = rng() % 3;
            if (move == 0) {
                // Pick a vertex v, replace one of its in-neighbors (or add one if indeg < 3)
                int v = rng() % N;
                if (nindeg[v] == 3) {
                    // remove a random in-neighbor
                    int ins[N], ic = 0;
                    for (int u = 0; u < N; ++u) if ((nadj[u] >> v) & 1) ins[ic++] = u;
                    int u_old = ins[rng() % ic];
                    nadj[u_old] ^= (1u << v);
                    nindeg[v]--;
                }
                // add a random valid in-neighbor (not v, not already in-nbr, not out-nbr of v)
                int cands[N], cc = 0;
                for (int u = 0; u < N; ++u)
                    if (u != v && !((nadj[u] >> v) & 1) && !((nadj[v] >> u) & 1))
                        cands[cc++] = u;
                if (cc > 0) {
                    int u_new = cands[rng() % cc];
                    nadj[u_new] |= (1u << v);
                    nindeg[v]++;
                }
            } else if (move == 1) {
                // Flip a random arc u -> v to v -> u (if indeg[u] < 3)
                int u = rng() % N, v = rng() % N;
                if (u != v && ((nadj[u] >> v) & 1) && nindeg[u] < 3) {
                    nadj[u] ^= (1u << v); nindeg[v]--;
                    nadj[v] |= (1u << u); nindeg[u]++;
                }
            } else {
                // Delete a random arc (to explore lower m) or add if indeg < 3
                int v = rng() % N;
                if (nindeg[v] == 3 && (rng() % 3 == 0)) {
                    int ins[N], ic = 0;
                    for (int u = 0; u < N; ++u) if ((nadj[u] >> v) & 1) ins[ic++] = u;
                    int u_old = ins[rng() % ic];
                    nadj[u_old] ^= (1u << v);
                    nindeg[v]--;
                } else {
                    // Flip u->v and remove one in-arc of u
                    int u = rng() % N;
                    if (u != v && ((nadj[u] >> v) & 1)) {
                        if (nindeg[u] == 3) {
                            int ins[N], ic = 0;
                            for (int w = 0; w < N; ++w) if ((nadj[w] >> u) & 1) ins[ic++] = w;
                            int w_old = ins[rng() % ic];
                            nadj[w_old] ^= (1u << u); nindeg[u]--;
                        }
                        nadj[u] ^= (1u << v); nindeg[v]--;
                        nadj[v] |= (1u << u); nindeg[u]++;
                    }
                }
            }
            int ns = count_2_acyclic_colorings(nadj, ALL);
            double temp = max(0.05, 5.0 * (1.0 - (double)step / 4000.0));
            if (ns <= cur_score || ((double)(rng() % 10000) / 10000.0) < exp((cur_score - ns) / temp)) {
                memcpy(adj, nadj, sizeof(adj));
                memcpy(indeg, nindeg, sizeof(indeg));
                cur_score = ns;
            }
        }
        if (cur_score == 0) {
            // Also greedily minimize arcs while staying non-2-acyclic!
            auto record = [&](const uint16_t g[N]) {
                Key128 k = canon_key(g);
                if (found_non2.insert(k).second) {
                    if (is_9_vertex_critical(g)) {
                        found_9crit.insert(k);
                        int m = 0;
                        vector<int> ods, ids;
                        for (int v = 0; v < N; ++v) {
                            int od = __builtin_popcount(g[v]);
                            int id = 0;
                            for (int u = 0; u < N; ++u) id += (g[u] >> v) & 1;
                            ods.push_back(od); ids.push_back(id);
                            m += od;
                        }
                        sort(ods.begin(), ods.end());
                        sort(ids.begin(), ids.end());
                        min_m_9crit = min(min_m_9crit, m);
                        m_hist[m]++;
                        string ds = "in:";
                        for (int x : ids) ds += to_string(x);
                        ds += " out:";
                        for (int x : ods) ds += to_string(x);
                        deg_hist[ds]++;
                        if (!has_2_cover(g)) fail_2cov++;
                    }
                }
            };
            record(adj);
            // Try deleting arcs greedily to find minimal non-2-acyclic subgraphs
            for (int u = 0; u < N; ++u)
                for (int v = 0; v < N; ++v)
                    if ((adj[u] >> v) & 1) {
                        adj[u] ^= (1u << v);
                        if (!is_2_acyclic(adj, ALL)) record(adj);
                        else adj[u] ^= (1u << v);
                    }
        }
    }
    cout << "SA 400 runs: unique non-2-acyc=" << found_non2.size()
         << " unique 9-crit=" << found_9crit.size()
         << " min_m_9crit=" << min_m_9crit
         << " fail_2cov=" << fail_2cov << "\n";
    cout << "m histogram (9-crit):\n";
    for (auto [m, c] : m_hist) cout << "  m=" << m << ": " << c << "\n";
    cout << "degree histogram (9-crit):\n";
    for (auto [s, c] : deg_hist) cout << "  " << s << ": " << c << "\n";
    return 0;
}
