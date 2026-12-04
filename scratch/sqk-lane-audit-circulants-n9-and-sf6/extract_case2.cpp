#include <bits/stdc++.h>
using namespace std;

static const int N = 9;
static const uint16_t ALL = (1u << N) - 1;

static inline bool is_acyclic_mask(const uint16_t adj[N], uint16_t mask) {
    uint16_t rem = mask;
    while (rem) {
        uint16_t prog = 0, cur = rem;
        while (cur) {
            int v = __builtin_ctz(cur); cur &= cur - 1;
            if ((adj[v] & rem) == 0) { rem &= ~(1u << v); prog = 1; }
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
        if (is_acyclic_mask(adj, A) && is_acyclic_mask(adj, Vmask ^ A)) return true;
        if (sub == 0) break;
    }
    return false;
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
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i + 1; j < qks.size(); ++j)
            if ((qks[i] & qks[j]) == 0 && (covs[i] | covs[j]) == ALL) return true;
    return false;
}

struct Key128 {
    uint64_t hi, lo;
    bool operator<(const Key128& o) const { return hi != o.hi ? hi < o.hi : lo < o.lo; }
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
            vector<int> s = {col[v]}, outc, inc;
            for (int u = 0; u < N; ++u) {
                if ((adj[v] >> u) & 1) outc.push_back(col[u]);
                if ((radj[v] >> u) & 1) inc.push_back(col[u]);
            }
            sort(outc.begin(), outc.end()); sort(inc.begin(), inc.end());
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
            for (int i = 0; i < N; ++i)
                for (int j = 0; j < N; ++j)
                    if (i != j) val = (val << 1) | ((adj[perm[i]] >> perm[j]) & 1);
            Key128 k = {(uint64_t)(val >> 64), (uint64_t)val};
            if (k < best) best = k;
            return;
        }
        auto& grp = groups[g]; sort(grp.begin(), grp.end());
        do {
            for (int i = 0; i < (int)grp.size(); ++i) perm[pos + i] = grp[i];
            dfs(g + 1, pos + grp.size());
        } while (next_permutation(grp.begin(), grp.end()));
    };
    dfs(0, 0);
    return best;
}

uint32_t canon_undir8(const uint8_t uadj[8]) {
    int col[8];
    for (int v = 0; v < 8; ++v) col[v] = __builtin_popcount(uadj[v]);
    for (int it = 0; it < 4; ++it) {
        vector<pair<vector<int>, int>> sigs(8);
        for (int v = 0; v < 8; ++v) {
            vector<int> s = {col[v]}, nc;
            for (int u = 0; u < 8; ++u) if ((uadj[v] >> u) & 1) nc.push_back(col[u]);
            sort(nc.begin(), nc.end()); for (int x : nc) s.push_back(x);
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
        auto& grp = groups[g]; sort(grp.begin(), grp.end());
        do {
            for (int i = 0; i < (int)grp.size(); ++i) perm[pos + i] = grp[i];
            dfs(g + 1, pos + grp.size());
        } while (next_permutation(grp.begin(), grp.end()));
    };
    dfs(0, 0);
    return best;
}

int main() {
    map<uint32_t, array<uint8_t, 8>> cur;
    cur[0] = array<uint8_t, 8>{};
    for (int e = 0; e < 10; ++e) {
        map<uint32_t, array<uint8_t, 8>> nxt;
        for (auto& [k, g] : cur)
            for (int u = 0; u < 8; ++u) if (__builtin_popcount(g[u]) < 3)
                for (int v = u + 1; v < 8; ++v) if (!((g[u] >> v) & 1) && __builtin_popcount(g[v]) < 3) {
                    auto g2 = g; g2[u] |= (1u << v); g2[v] |= (1u << u);
                    uint32_t ck = canon_undir8(g2.data());
                    if (nxt.find(ck) == nxt.end()) nxt[ck] = g2;
                }
        cur.swap(nxt);
    }
    int target_in[N] = {3, 3, 3, 3, 3, 3, 3, 3, 2};
    map<Key128, array<uint16_t, N>> classes;
    for (auto& [ck, comp] : cur) {
        uint16_t G[N];
        for (int v = 0; v < 8; ++v) G[v] = (ALL ^ (1u << v)) ^ (uint16_t)comp[v];
        G[8] = ALL ^ (1u << 8);
        uint16_t adj[N] = {}, und[N]; int indeg[N] = {};
        for (int v = 0; v < N; ++v) und[v] = G[v];
        function<void(uint16_t*, uint16_t*, int*)> solve = [&](uint16_t ca[N], uint16_t cu[N], int ci[N]) {
            bool ch = true;
            while (ch) {
                ch = false;
                for (int v = 0; v < N; ++v) {
                    int uc = __builtin_popcount(cu[v]), tgt = target_in[v];
                    if (ci[v] > tgt || ci[v] + uc < tgt) return;
                    if (uc == 0) continue;
                    if (ci[v] == tgt) {
                        uint16_t m = cu[v]; cu[v] = 0;
                        while (m) {
                            int u = __builtin_ctz(m); m &= m - 1;
                            cu[u] &= ~(1u << v); ca[v] |= (1u << u); ci[u]++;
                            if (ci[u] > target_in[u]) return;
                        }
                        ch = true;
                    } else if (ci[v] + uc == tgt) {
                        uint16_t m = cu[v]; cu[v] = 0;
                        while (m) {
                            int u = __builtin_ctz(m); m &= m - 1;
                            cu[u] &= ~(1u << v); ca[u] |= (1u << v); ci[v]++;
                        }
                        ch = true;
                    }
                }
            }
            int bv = -1, buc = 99;
            for (int v = 0; v < N; ++v) {
                int uc = __builtin_popcount(cu[v]);
                if (uc > 0 && uc < buc) { buc = uc; bv = v; }
            }
            if (bv == -1) {
                if (!is_2_acyclic(ca, ALL)) {
                    Key128 k = canon_digraph(ca);
                    array<uint16_t, N> snap;
                    for (int i = 0; i < N; ++i) snap[i] = ca[i];
                    classes[k] = snap;
                }
                return;
            }
            int u = __builtin_ctz(cu[bv]);
            for (int dir = 0; dir < 2; ++dir) {
                uint16_t na[N], nu[N]; int ni[N];
                memcpy(na, ca, sizeof(na)); memcpy(nu, cu, sizeof(nu)); memcpy(ni, ci, sizeof(ni));
                nu[bv] &= ~(1u << u); nu[u] &= ~(1u << bv);
                if (dir == 0) { na[u] |= (1u << bv); ni[bv]++; }
                else { na[bv] |= (1u << u); ni[u]++; }
                solve(na, nu, ni);
            }
        };
        solve(adj, und, indeg);
    }
    cout << "Case 2 unique iso classes: " << classes.size() << "\n";
    int idx = 0;
    for (auto& [k, g] : classes) {
        int crit_arcs = 0;
        auto tmp = g;
        for (int u = 0; u < N; ++u)
            for (int v = 0; v < N; ++v)
                if ((tmp[u] >> v) & 1) {
                    tmp[u] ^= (1u << v);
                    if (is_2_acyclic(tmp.data(), ALL)) crit_arcs++;
                    tmp[u] ^= (1u << v);
                }
        vector<int> ods, ids;
        for (int v = 0; v < N; ++v) {
            ods.push_back(__builtin_popcount(g[v]));
            int id = 0; for (int u = 0; u < N; ++u) id += (g[u] >> v) & 1;
            ids.push_back(id);
        }
        sort(ods.begin(), ods.end()); sort(ids.begin(), ids.end());
        cout << "  Case2 #" << ++idx << " in=";
        for (int x : ids) cout << x;
        cout << " out=";
        for (int x : ods) cout << x;
        cout << " arc-crit=" << crit_arcs << "/26 2-cover=" << has_2_cover(g.data()) << " adj=[";
        for (int v = 0; v < N; ++v) cout << (v ? "," : "") << g[v];
        cout << "]\n";
    }
    return 0;
}
