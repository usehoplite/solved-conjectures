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

struct Key128 {
    uint64_t hi, lo;
    bool operator<(const Key128& o) const { return hi != o.hi ? hi < o.hi : lo < o.lo; }
};

Key128 canon_key(const uint16_t adj[N]) {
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

int main() {
    mt19937 rng(987654321);
    // Target 1: search specifically for 9-vertex-critical with m <= 26 (indeg[0] <= 2, others <= 3)
    int best_c2_m26 = 999;
    int found_m26_non2 = 0, found_m26_9crit = 0;
    for (int run = 0; run < 500; ++run) {
        uint16_t adj[N] = {};
        int indeg[N] = {};
        int max_in[N] = {2, 3, 3, 3, 3, 3, 3, 3, 3}; // forces m <= 26!
        vector<pair<int,int>> pairs;
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        for (auto [u, v] : pairs) {
            if (rng() & 1) swap(u, v);
            if (indeg[v] < max_in[v]) { adj[u] |= (1u << v); indeg[v]++; }
            else if (indeg[u] < max_in[u]) { adj[v] |= (1u << u); indeg[u]++; }
        }
        // Objective: minimize count_2_acyclic_colorings(ALL) + 10 * (number of v with D-v non-2-acyclic)
        auto eval = [&](const uint16_t g[N]) {
            int c = count_2_acyclic_colorings(g, ALL);
            if (c > 0) return c;
            int bad = 0;
            for (int v = 0; v < N; ++v) if (!is_2_acyclic(g, ALL ^ (1u << v))) bad++;
            return bad; // 0 iff 9-vertex-critical!
        };
        int cur = count_2_acyclic_colorings(adj, ALL);
        for (int step = 0; step < 3000; ++step) {
            uint16_t nadj[N];
            int nindeg[N];
            memcpy(nadj, adj, sizeof(adj));
            memcpy(nindeg, indeg, sizeof(indeg));
            int v = rng() % N;
            if (nindeg[v] == max_in[v]) {
                int ins[N], ic = 0;
                for (int u = 0; u < N; ++u) if ((nadj[u] >> v) & 1) ins[ic++] = u;
                int u_old = ins[rng() % ic];
                nadj[u_old] ^= (1u << v); nindeg[v]--;
            }
            int cands[N], cc = 0;
            for (int u = 0; u < N; ++u)
                if (u != v && !((nadj[u] >> v) & 1) && !((nadj[v] >> u) & 1))
                    cands[cc++] = u;
            if (cc > 0) {
                int u_new = cands[rng() % cc];
                nadj[u_new] |= (1u << v); nindeg[v]++;
            }
            int ns = count_2_acyclic_colorings(nadj, ALL);
            // If ns == 0, check if 9-crit
            if (ns == 0) {
                found_m26_non2++;
                if (is_9_vertex_critical(nadj)) {
                    found_m26_9crit++;
                    cout << "FOUND m<=26 9-CRIT!!\n";
                    for (int u = 0; u < N; ++u) {
                        cout << "  " << u << ":";
                        for (int w = 0; w < N; ++w) if ((nadj[u] >> w) & 1) cout << " " << w;
                        cout << "\n";
                    }
                    return 0;
                }
                // Push away from non-9-crit (which contains P7!)
                ns = 2;
            }
            double temp = max(0.05, 4.0 * (1.0 - (double)step / 3000.0));
            if (ns <= cur || ((double)(rng() % 10000) / 10000.0) < exp((cur - ns) / temp)) {
                memcpy(adj, nadj, sizeof(adj));
                memcpy(indeg, nindeg, sizeof(indeg));
                cur = ns;
                best_c2_m26 = min(best_c2_m26, cur);
            }
        }
    }
    cout << "m<=26 SA 500 runs: non2_hits=" << found_m26_non2 << " 9crit_hits=" << found_m26_9crit
         << " best_c2=" << best_c2_m26 << "\n";

    // Target 2: search specifically for ALL m=27 9-vertex-critical (1000 runs)
    set<Key128> crit27;
    for (int run = 0; run < 1000; ++run) {
        uint16_t adj[N] = {};
        int indeg[N] = {};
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
        int cur = count_2_acyclic_colorings(adj, ALL);
        for (int step = 0; step < 2500; ++step) {
            uint16_t nadj[N];
            int nindeg[N];
            memcpy(nadj, adj, sizeof(adj));
            memcpy(nindeg, indeg, sizeof(indeg));
            int v = rng() % N;
            if (nindeg[v] == 3) {
                int ins[N], ic = 0;
                for (int u = 0; u < N; ++u) if ((nadj[u] >> v) & 1) ins[ic++] = u;
                int u_old = ins[rng() % ic];
                nadj[u_old] ^= (1u << v); nindeg[v]--;
            }
            int cands[N], cc = 0;
            for (int u = 0; u < N; ++u)
                if (u != v && !((nadj[u] >> v) & 1) && !((nadj[v] >> u) & 1))
                    cands[cc++] = u;
            if (cc > 0) {
                int u_new = cands[rng() % cc];
                nadj[u_new] |= (1u << v); nindeg[v]++;
            }
            int ns = count_2_acyclic_colorings(nadj, ALL);
            if (ns == 0) {
                if (is_9_vertex_critical(nadj)) {
                    Key128 k = canon_key(nadj);
                    if (crit27.insert(k).second) {
                        vector<int> ods;
                        for (int u = 0; u < N; ++u) ods.push_back(__builtin_popcount(nadj[u]));
                        sort(ods.begin(), ods.end());
                        cout << "New m=27 9-crit #" << crit27.size() << " out-degs=";
                        for (int x : ods) cout << x;
                        cout << "\n";
                    }
                    break;
                }
                ns = 3;
            }
            double temp = max(0.05, 4.0 * (1.0 - (double)step / 2500.0));
            if (ns <= cur || ((double)(rng() % 10000) / 10000.0) < exp((cur - ns) / temp)) {
                memcpy(adj, nadj, sizeof(adj));
                memcpy(indeg, nindeg, sizeof(indeg));
                cur = ns;
            }
        }
    }
    cout << "Total unique m=27 9-crit found in 1000 SA runs: " << crit27.size() << "\n";
    return 0;
}
