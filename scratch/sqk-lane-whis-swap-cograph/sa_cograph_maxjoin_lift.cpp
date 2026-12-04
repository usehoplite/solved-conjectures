#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int n;
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : n(n), g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q; level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) if (e.cap > 0 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push(e.to); }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto &e = g[u][cid];
            if (level[e.to] != level[u] + 1 || e.cap == 0) continue;
            long long tr = dfs(e.to, t, min(pushed, e.cap));
            if (tr == 0) continue;
            e.cap -= tr; g[e.to][e.rev].cap += tr;
            return tr;
        }
        return 0;
    }
    long long max_flow(int s, int t) {
        long long flow = 0; const long long INF = (1LL << 60);
        while (bfs(s, t)) { fill(ptr.begin(), ptr.end(), 0); while (long long p = dfs(s, t, INF)) flow += p; }
        return flow;
    }
};

struct Digraph {
    int n;
    vector<uint32_t> out_mask, in_mask, undir_mask;
    vector<long long> w;
    Digraph(int n = 0) : n(n), out_mask(n, 0), in_mask(n, 0), undir_mask(n, 0), w(n, 1) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out_mask[u] |= (1u << v); in_mask[v] |= (1u << u);
        undir_mask[u] |= (1u << v); undir_mask[v] |= (1u << u);
    }
    void set_pair(int u, int v, int st) {
        out_mask[u] &= ~(1u << v); in_mask[v] &= ~(1u << u);
        out_mask[v] &= ~(1u << u); in_mask[u] &= ~(1u << v);
        undir_mask[u] &= ~(1u << v); undir_mask[v] &= ~(1u << u);
        if (st == 1 || st == 3) add_arc(u, v);
        if (st == 2 || st == 3) add_arc(v, u);
    }
    int get_pair(int u, int v) const { return ((out_mask[u] >> v) & 1) + 2 * ((out_mask[v] >> u) & 1); }
    uint32_t closed_out(uint32_t S) const {
        uint32_t C = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); C |= out_mask[u]; tmp &= tmp - 1; }
        return C;
    }
    long long weight(uint32_t M) const {
        long long s = 0, tmp = M;
        while (tmp) { int u = __builtin_ctz(tmp); s += w[u]; tmp &= tmp - 1; }
        return s;
    }
    bool is_indep(uint32_t S) const {
        uint32_t tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); if (undir_mask[u] & S) return false; tmp &= tmp - 1; }
        return true;
    }
    bool is_qk(uint32_t Q) const {
        if (!is_indep(Q)) return false;
        return closed_out(closed_out(Q)) == ((1u << n) - 1u);
    }
    Digraph induced(uint32_t mask) const {
        vector<int> verts;
        for (int u = 0; u < n; ++u) if ((mask >> u) & 1) verts.push_back(u);
        Digraph G(verts.size());
        for (int i = 0; i < (int)verts.size(); ++i) {
            G.w[i] = w[verts[i]];
            for (int j = 0; j < (int)verts.size(); ++j)
                if ((out_mask[verts[i]] >> verts[j]) & 1) G.add_arc(i, j);
        }
        return G;
    }
};

long long hall_deficit(const Digraph &H, uint32_t S) {
    uint32_t all = (1u << H.n) - 1u;
    uint32_t C = H.closed_out(S);
    uint32_t U = all & ~C;
    if (U == 0) return 0;
    int SRC = H.n, SNK = H.n + 1;
    Dinic dinic(H.n + 2);
    const long long INF = (1LL << 55);
    for (int u = 0; u < H.n; ++u) {
        if ((U >> u) & 1) {
            dinic.add_edge(SRC, u, H.w[u]);
            uint32_t nb = H.undir_mask[u] & C;
            while (nb) { int c = __builtin_ctz(nb); dinic.add_edge(u, c, INF); nb &= nb - 1; }
        } else dinic.add_edge(u, SNK, H.w[u]);
    }
    return H.weight(U) - dinic.max_flow(SRC, SNK);
}

uint32_t lift_mask(uint32_t A, uint32_t sub_m, int n) {
    uint32_t res = 0; int idx = 0;
    for (int u = 0; u < n; ++u) if ((A >> u) & 1) { if ((sub_m >> idx) & 1) res |= (1u << u); idx++; }
    return res;
}

// Connected components of complement of U(H) = maximal join parts!
vector<uint32_t> maximal_join_parts(const Digraph &H) {
    uint32_t all = (1u << H.n) - 1u;
    vector<bool> vis(H.n, false);
    vector<uint32_t> parts;
    for (int i = 0; i < H.n; ++i) {
        if (vis[i]) continue;
        uint32_t comp = 0;
        queue<int> q; vis[i] = true; q.push(i);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            comp |= (1u << u);
            uint32_t non_nb = all & ~(H.undir_mask[u] | (1u << u));
            while (non_nb) {
                int v = __builtin_ctz(non_nb);
                if (!vis[v]) { vis[v] = true; q.push(v); }
                non_nb &= non_nb - 1;
            }
        }
        parts.push_back(comp);
    }
    return parts;
}

// For a given part V_i, test ALL WH-WLQK(D_i) lifted via Z_i = (V \ V_i) \ N^+_H(C_i)
// Return min deficit achieved across ANY lifted QK from ANY part D_i!
long long min_lifted_deficit(const Digraph &H, const vector<uint32_t> &parts, bool only_best_per_part) {
    uint32_t all = (1u << H.n) - 1u;
    long long best_def = (1LL << 60);
    for (uint32_t Vi : parts) {
        uint32_t V_other = all & ~Vi;
        Digraph Di = H.induced(Vi);
        vector<uint32_t> wh_qks;
        for (uint32_t q = 1; q < (1u << Di.n); ++q) {
            if (Di.is_qk(q) && hall_deficit(Di, q) == 0) wh_qks.push_back(lift_mask(Vi, q, H.n));
        }
        if (only_best_per_part) {
            uint32_t bestQ = 0; long long best_cov = -1;
            for (uint32_t Q : wh_qks) {
                long long cw = H.weight(H.closed_out(Q));
                if (cw > best_cov) { best_cov = cw; bestQ = Q; }
            }
            wh_qks = {bestQ};
        }
        for (uint32_t Q : wh_qks) {
            uint32_t Ci = H.closed_out(Q) & Vi;
            uint32_t Z = V_other & ~H.closed_out(Ci);
            if (Z == 0) {
                best_def = min(best_def, hall_deficit(H, Q));
                if (best_def == 0) return 0;
            } else {
                Digraph HZ = H.induced(Z);
                for (uint32_t qz = 1; qz < (1u << HZ.n); ++qz) {
                    if (!HZ.is_qk(qz) || hall_deficit(HZ, qz) != 0) continue;
                    uint32_t QZ = lift_mask(Z, qz, H.n);
                    best_def = min(best_def, hall_deficit(H, QZ));
                    if (best_def == 0) return 0;
                    if (only_best_per_part) break; // just take first or best
                }
            }
        }
    }
    return best_def;
}

int main() {
    mt19937_64 rng(7777);
    const long long WVALS[5] = {1, 3, 10, 100, 1000};
    int fails_any = 0, fails_best = 0, total = 0;
    bool printed_any = false, printed_best = false;

    for (int restart = 0; restart < 100; ++restart) {
        int n = 6 + (restart % 5); // 6..10
        vector<pair<int,int>> edges;
        function<void(int, int, bool)> build_skel = [&](int l, int r, bool is_join) {
            int len = r - l; if (len <= 1) return;
            int m = l + 1 + (rng() % (len - 1));
            if (is_join) for (int u = l; u < m; ++u) for (int v = m; v < r; ++v) edges.push_back({u, v});
            build_skel(l, m, !is_join); build_skel(m, r, !is_join);
        };
        build_skel(0, n, true);
        Digraph H(n);
        bool allow_digon = (restart % 2 == 1);
        for (auto [u, v] : edges) H.set_pair(u, v, 1 + (rng() % (allow_digon ? 3 : 2)));
        for (int u = 0; u < n; ++u) H.w[u] = WVALS[rng() % 5];
        auto parts = maximal_join_parts(H);
        if (parts.size() < 2) continue;

        for (int step = 0; step < 80; ++step) {
            total++;
            long long d_best = min_lifted_deficit(H, parts, true);
            if (d_best > 0) {
                fails_best++;
                long long d_any = min_lifted_deficit(H, parts, false);
                if (d_any > 0) {
                    fails_any++;
                    if (!printed_any) {
                        printed_any = true;
                        cout << "!!! ALL-LIFTED FAILED at n=" << n << " parts=" << parts.size() << " digon=" << allow_digon << " def=" << d_any << "\n";
                        cout << "  w: "; for (int i = 0; i < n; ++i) cout << H.w[i] << (i+1<n?",":"\n");
                        cout << "  arcs: ";
                        for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if ((H.out_mask[u]>>v)&1) cout << u << "->" << v << " ";
                        cout << "\n";
                    }
                } else if (!printed_best) {
                    printed_best = true;
                    cout << "  [best-per-part failed, but some lifted passed] n=" << n << " d_best=" << d_best << "\n";
                }
            }
            // Random walk mutation
            if (rng() % 3 == 0) H.w[rng() % n] = WVALS[rng() % 5];
            else {
                auto [a, b] = edges[rng() % edges.size()];
                H.set_pair(a, b, 1 + (rng() % (allow_digon ? 3 : 2)));
            }
        }
    }
    cout << "Tested " << total << " maximal-join cographs (n=6..10):\n";
    cout << "  best-per-part fails: " << fails_best << "\n";
    cout << "  ALL-lifted fails:    " << fails_any << "\n";
    return 0;
}
