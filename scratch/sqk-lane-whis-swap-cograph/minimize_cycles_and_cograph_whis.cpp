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
    vector<bool> reachable(int s) {
        vector<bool> vis(n, false); queue<int> q; vis[s] = true; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) if (e.cap > 0 && !vis[e.to]) { vis[e.to] = true; q.push(e.to); }
        }
        return vis;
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
    uint32_t undir_nb(uint32_t A) const {
        uint32_t nb = 0, tmp = A;
        while (tmp) { int u = __builtin_ctz(tmp); nb |= undir_mask[u]; tmp &= tmp - 1; }
        return nb;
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

struct HallResult { bool ok; uint32_t minA, maxA; };

HallResult check_hall(const Digraph &H, uint32_t S) {
    uint32_t all = (1u << H.n) - 1u;
    uint32_t C = H.closed_out(S);
    uint32_t U = all & ~C;
    if (U == 0) return {true, 0, 0};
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
    if (dinic.max_flow(SRC, SNK) == H.weight(U)) return {true, 0, 0};
    auto reach = dinic.reachable(SRC);
    uint32_t minA = 0;
    for (int u = 0; u < H.n; ++u) if (((U >> u) & 1) && reach[u]) minA |= (1u << u);
    vector<bool> rev_vis(H.n + 2, false);
    queue<int> q; rev_vis[SNK] = true; q.push(SNK);
    while (!q.empty()) {
        int v = q.front(); q.pop();
        for (auto &e : dinic.g[v])
            if (dinic.g[e.to][e.rev].cap > 0 && !rev_vis[e.to]) { rev_vis[e.to] = true; q.push(e.to); }
    }
    uint32_t maxA = 0;
    for (int u = 0; u < H.n; ++u) if (((U >> u) & 1) && !rev_vis[u]) maxA |= (1u << u);
    return {false, minA, maxA};
}

vector<uint32_t> all_whis_sub(const Digraph &H, uint32_t A) {
    vector<int> verts;
    for (int u = 0; u < H.n; ++u) if ((A >> u) & 1) verts.push_back(u);
    int k = verts.size();
    Digraph sub = H.induced(A);
    vector<uint32_t> res;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if (idx == k) {
            uint32_t sm = 0;
            for (int i = 0; i < k; ++i) if ((cur >> verts[i]) & 1) sm |= (1u << i);
            if (check_hall(sub, sm).ok) res.push_back(cur);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, forb);
        if (!((forb >> v) & 1)) dfs(idx + 1, cur | (1u << v), forb | H.undir_mask[v] | (1u << v));
    };
    dfs(0, 0, 0);
    return res;
}

tuple<bool, int, vector<uint32_t>> eval_whis_sg(const Digraph &H, bool use_maxA) {
    vector<uint32_t> iss;
    for (uint32_t m = 0; m < (1u << H.n); ++m) if (H.is_indep(m)) iss.push_back(m);
    unordered_map<uint32_t, int> id;
    for (int i = 0; i < (int)iss.size(); ++i) id[iss[i]] = i;
    int N = iss.size();
    vector<vector<int>> adj(N);
    for (int i = 0; i < N; ++i) {
        auto hr = check_hall(H, iss[i]);
        if (hr.ok) continue;
        uint32_t A = use_maxA ? hr.maxA : hr.minA;
        for (uint32_t IA : all_whis_sub(H, A)) {
            uint32_t S2 = (iss[i] & ~H.undir_nb(IA)) | IA;
            adj[i].push_back(id[S2]);
        }
    }
    vector<int> color(N, 0), parent(N, -1), dp(N, -1);
    vector<uint32_t> cyc;
    function<int(int)> dfs = [&](int u) -> int {
        color[u] = 1; int best = 0;
        for (int v : adj[u]) {
            if (color[v] == 1) {
                cyc.push_back(iss[v]);
                for (int x = u; x != v; x = parent[x]) cyc.push_back(iss[x]);
                reverse(cyc.begin(), cyc.end());
                return -1;
            }
            int sub = (color[v] == 2) ? dp[v] : (parent[v] = u, dfs(v));
            if (sub == -1) return -1;
            best = max(best, 1 + sub);
        }
        color[u] = 2; dp[u] = best; return best;
    };
    int ml = 0;
    for (int i = 0; i < N; ++i) if (color[i] == 0) {
        int r = dfs(i); if (r == -1) return {true, 999, cyc};
        ml = max(ml, r);
    }
    return {false, ml, {}};
}

uint32_t det_lane56(const Digraph &H, uint32_t A, int var) {
    uint32_t rem = A, I = 0;
    while (rem) {
        int best_v = -1; long long best_sc = -(1LL << 60);
        uint32_t tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            uint32_t outv = (H.out_mask[v] | (1u << v)) & rem;
            uint32_t rv = (H.in_mask[v] & ~outv) & rem;
            long long diff = H.weight(outv) - H.weight(rv);
            if (diff > 0) {
                long long sc = (var == 0 ? diff : (var == 1 ? -diff : H.w[v]));
                if (best_v == -1 || sc > best_sc) { best_sc = sc; best_v = v; }
            }
            tmp &= tmp - 1;
        }
        I |= (1u << best_v);
        rem &= ~(H.undir_mask[best_v] | (1u << best_v));
    }
    return I;
}

pair<bool, int> eval_det(const Digraph &H, bool use_maxA, int var, vector<uint32_t> &cyc_out) {
    vector<uint32_t> iss;
    for (uint32_t m = 0; m < (1u << H.n); ++m) if (H.is_indep(m)) iss.push_back(m);
    unordered_map<uint32_t, int> id;
    for (int i = 0; i < (int)iss.size(); ++i) id[iss[i]] = i;
    int N = iss.size();
    vector<int> nxt(N, -1);
    for (int i = 0; i < N; ++i) {
        auto hr = check_hall(H, iss[i]);
        if (hr.ok) continue;
        uint32_t A = use_maxA ? hr.maxA : hr.minA;
        uint32_t IA = det_lane56(H, A, var);
        uint32_t S2 = (iss[i] & ~H.undir_nb(IA)) | IA;
        nxt[i] = id[S2];
    }
    vector<int> state(N, 0), dp(N, 0);
    int max_len = 0;
    for (int i = 0; i < N; ++i) {
        if (state[i]) continue;
        vector<int> path; int cur = i;
        while (cur != -1 && state[cur] == 0) { state[cur] = 1; path.push_back(cur); cur = nxt[cur]; }
        if (cur != -1 && state[cur] == 1) {
            cyc_out.clear(); bool in = false;
            for (int x : path) { if (x == cur) in = true; if (in) cyc_out.push_back(iss[x]); }
            return {true, 999};
        }
        int base = (cur == -1) ? 0 : dp[cur];
        for (int j = (int)path.size() - 1; j >= 0; --j) {
            dp[path[j]] = ++base; state[path[j]] = 2; max_len = max(max_len, base);
        }
    }
    return {false, max_len};
}

void pm(uint32_t m, int n) {
    cout << "{"; bool f = true;
    for (int i = 0; i < n; ++i) if ((m >> i) & 1) { if (!f) cout << ","; cout << i; f = false; }
    cout << "}";
}

int main() {
    mt19937_64 rng(54321);
    const long long WVALS[5] = {1, 3, 10, 100, 1000};

    cout << "=== 1. SA for Oriented All-WHIS(H[A]) minA Cycle at n=6,7 ===\n";
    for (int n : {6, 7}) {
        bool found = false; int gml = 0;
        for (int restart = 0; restart < 80 && !found; ++restart) {
            Digraph H(n);
            for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) if ((rng() % 100) < 60) H.set_pair(u, v, 1 + (rng() % 2));
            for (int u = 0; u < n; ++u) H.w[u] = WVALS[rng() % 5];
            auto [hc, cur_len, cyc] = eval_whis_sg(H, false);
            if (hc) { found = true; cout << "  FOUND n=" << n << " len=" << cyc.size() << "!\n"; break; }
            for (int step = 0; step < 120 && !found; ++step) {
                bool mut_w = (rng() % 3 == 0);
                int u = rng() % n, v = rng() % n;
                long long old_w = H.w[u]; int old_st = 0;
                if (mut_w) H.w[u] = WVALS[rng() % 5];
                else { while (v == u) v = rng() % n; old_st = H.get_pair(u, v); H.set_pair(u, v, rng() % 3); }
                auto [hc2, len2, cyc2] = eval_whis_sg(H, false);
                gml = max(gml, len2);
                if (hc2) {
                    found = true;
                    cout << "  !!! FOUND ORIENTED All-WHIS minA CYCLE at n=" << n << " len=" << cyc2.size() << "!\n  cycle: ";
                    for (auto s : cyc2) { pm(s, n); cout << " -> "; }
                    cout << "(repeat)\n  w: "; for (int i = 0; i < n; ++i) cout << H.w[i] << (i+1<n?",":"\n");
                    cout << "  arcs: ";
                    for (int a = 0; a < n; ++a) for (int b = 0; b < n; ++b) if ((H.out_mask[a]>>b)&1) cout << a << "->" << b << " ";
                    cout << "\n";
                    break;
                }
                double temp = 0.6 * (1.0 - step / 120.0) + 0.05;
                if (len2 >= cur_len || ((rng() % 10000) / 10000.0) < exp((len2 - cur_len) / temp)) cur_len = len2;
                else { if (mut_w) H.w[u] = old_w; else H.set_pair(u, v, old_st); }
            }
        }
        if (!found) cout << "  n=" << n << " oriented All-WHIS minA: 0 cycles in 9.6k SA evals (max_len=" << gml << ")\n";
    }

    cout << "\n=== 2. SA for Oriented (Digon-Free) det_lane56 var=1 minA Cycle (n=7..10) ===\n";
    bool found_od = false; int gml_od = 0;
    for (int restart = 0; restart < 100 && !found_od; ++restart) {
        int n = 7 + (restart % 4);
        Digraph H(n);
        for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) if ((rng() % 100) < 55) H.set_pair(u, v, 1 + (rng() % 2));
        for (int u = 0; u < n; ++u) H.w[u] = WVALS[rng() % 5];
        vector<uint32_t> cyc;
        auto [hc, cur_len] = eval_det(H, false, 1, cyc);
        if (hc) found_od = true;
        for (int step = 0; step < 150 && !found_od; ++step) {
            bool mut_w = (rng() % 3 == 0);
            int u = rng() % n, v = rng() % n;
            long long old_w = H.w[u]; int old_st = 0;
            if (mut_w) H.w[u] = WVALS[rng() % 5];
            else { while (v == u) v = rng() % n; old_st = H.get_pair(u, v); H.set_pair(u, v, rng() % 3); }
            auto [hc2, len2] = eval_det(H, false, 1, cyc);
            gml_od = max(gml_od, len2);
            if (hc2) {
                found_od = true;
                cout << "  !!! FOUND ORIENTED DET-MINDIFF minA CYCLE at n=" << n << " len=" << cyc.size() << "!\n  cycle: ";
                for (auto s : cyc) { pm(s, n); cout << " -> "; }
                cout << "(repeat)\n  w: "; for (int i = 0; i < n; ++i) cout << H.w[i] << (i+1<n?",":"\n");
                cout << "  arcs: ";
                for (int a = 0; a < n; ++a) for (int b = 0; b < n; ++b) if ((H.out_mask[a]>>b)&1) cout << a << "->" << b << " ";
                cout << "\n";
                break;
            }
            double temp = 0.6 * (1.0 - step / 150.0) + 0.05;
            if (len2 >= cur_len || ((rng() % 10000) / 10000.0) < exp((len2 - cur_len) / temp)) cur_len = len2;
            else { if (mut_w) H.w[u] = old_w; else H.set_pair(u, v, old_st); }
        }
    }
    if (!found_od) cout << "  No oriented det-mindiff cycle in 15k SA evals (max_len=" << gml_od << ")\n";

    cout << "\n=== 3. SA for Cograph All-WHIS(H[A]) minA Cycle (n=6..9) ===\n";
    bool found_cog = false; int gml_cog = 0;
    for (int restart = 0; restart < 80 && !found_cog; ++restart) {
        int n = 6 + (restart % 4);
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
        auto [hc, cur_len, cyc] = eval_whis_sg(H, false);
        if (hc) found_cog = true;
        for (int step = 0; step < 120 && !found_cog; ++step) {
            bool mut_w = (rng() % 3 == 0);
            int idx = rng() % edges.size(), u = rng() % n;
            long long old_w = H.w[u]; int old_st = 0;
            if (mut_w) H.w[u] = WVALS[rng() % 5];
            else { auto [a, b] = edges[idx]; old_st = H.get_pair(a, b); H.set_pair(a, b, 1 + (rng() % (allow_digon ? 3 : 2))); }
            auto [hc2, len2, cyc2] = eval_whis_sg(H, false);
            gml_cog = max(gml_cog, len2);
            if (hc2) {
                found_cog = true;
                cout << "  !!! FOUND COGRAPH All-WHIS minA CYCLE at n=" << n << " digon=" << allow_digon << " len=" << cyc2.size() << "!\n  cycle: ";
                for (auto s : cyc2) { pm(s, n); cout << " -> "; }
                cout << "(repeat)\n";
                break;
            }
            double temp = 0.6 * (1.0 - step / 120.0) + 0.05;
            if (len2 >= cur_len || ((rng() % 10000) / 10000.0) < exp((len2 - cur_len) / temp)) cur_len = len2;
            else { if (mut_w) H.w[u] = old_w; else { auto [a, b] = edges[idx]; H.set_pair(a, b, old_st); } }
        }
    }
    if (!found_cog) cout << "  Cograph All-WHIS minA: 0 cycles in 9.6k SA evals (max_len=" << gml_cog << ")\n";
    return 0;
}
