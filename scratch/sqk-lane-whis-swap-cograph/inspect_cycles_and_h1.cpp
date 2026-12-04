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

struct HallResult { bool ok; long long deficit; uint32_t minA, maxA; };

HallResult check_hall(const Digraph &H, uint32_t S) {
    uint32_t all = (1u << H.n) - 1u;
    uint32_t C = H.closed_out(S);
    uint32_t U = all & ~C;
    if (U == 0) return {true, 0, 0, 0};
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
    long long flow = dinic.max_flow(SRC, SNK);
    long long def = H.weight(U) - flow;
    if (def == 0) return {true, 0, 0, 0};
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
    return {false, def, minA, maxA};
}

void pm(uint32_t m, int n) {
    cout << "{";
    bool f = true;
    for (int i = 0; i < n; ++i) if ((m >> i) & 1) { if (!f) cout << ","; cout << i; f = false; }
    cout << "}";
}

int main() {
    // 1. Inspect the n=7 All-Lane56Peel cycle!
    cout << "=== Inspecting n=7 Cycle ===\n";
    Digraph G7(7);
    G7.w = {1, 10, 100, 100, 100, 1, 1};
    vector<pair<int,int>> arcs7 = {
        {0,1},{0,3},{0,5},{1,0},{1,3},{1,5},{2,1},{2,3},{2,5},
        {3,0},{3,1},{3,2},{3,4},{3,5},{3,6},{4,1},{4,2},{4,3},{4,6},
        {5,4},{5,6},{6,0},{6,1},{6,2}
    };
    for (auto [u,v] : arcs7) G7.add_arc(u, v);
    for (uint32_t S : {1u<<5, 1u<<1, 1u<<6}) {
        auto hr = check_hall(G7, S);
        cout << "  S="; pm(S, 7);
        cout << " C="; pm(G7.closed_out(S), 7);
        cout << " U="; pm(((1u<<7)-1) & ~G7.closed_out(S), 7);
        cout << " def=" << hr.deficit << " minA="; pm(hr.minA, 7);
        cout << " maxA="; pm(hr.maxA, 7); cout << "\n";
    }

    // 2. Inspect the n=10 All-WHIS(H[A]) cycle!
    cout << "\n=== Inspecting n=10 Cycle ===\n";
    Digraph G10(10);
    G10.w = {3,1,100,1000,3,3,3,1000,1000,1};
    vector<pair<int,int>> arcs10 = {
        {0,9},{1,2},{1,3},{1,4},{2,0},{2,5},{2,6},{2,7},{3,1},{3,2},{3,4},{3,5},{3,7},
        {4,0},{4,1},{4,3},{4,7},{4,9},{5,2},{5,8},{5,9},{6,1},{6,5},{6,8},
        {7,1},{7,2},{7,4},{7,8},{7,9},{8,3},{8,5},{8,6},{9,5},{9,7}
    };
    for (auto [u,v] : arcs10) G10.add_arc(u, v);
    for (uint32_t S : {(1u<<0)|(1u<<6), 1u<<2, 1u<<1}) {
        auto hr = check_hall(G10, S);
        cout << "  S="; pm(S, 10);
        cout << " C="; pm(G10.closed_out(S), 10);
        cout << " U="; pm(((1u<<10)-1) & ~G10.closed_out(S), 10);
        cout << " def=" << hr.deficit << " minA="; pm(hr.minA, 10);
        cout << " maxA="; pm(hr.maxA, 10); cout << "\n";
    }

    // 3. Find and print the 1/4000 cograph where H1 failed!
    cout << "\n=== Finding Cograph H1 Failure ===\n";
    mt19937_64 rng(42);
    uniform_real_distribution<double> uni(0.0, 1.0);
    for (int t = 0; t < 20000; ++t) {
        int n = 4 + (t % 7);
        int mid = 1 + (rng() % (n - 1));
        Digraph H(n);
        double pd = (t % 3 == 0) ? 0.2 : 0.0;
        function<void(int, int, bool)> build = [&](int l, int r, bool is_join) {
            int len = r - l;
            if (len <= 1) return;
            int m = (l == 0 && r == n) ? mid : (l + 1 + (rng() % (len - 1)));
            if (is_join) {
                for (int u = l; u < m; ++u)
                    for (int v = m; v < r; ++v) {
                        if (uni(rng) < pd) { H.add_arc(u, v); H.add_arc(v, u); }
                        else if (uni(rng) < 0.5) H.add_arc(u, v);
                        else H.add_arc(v, u);
                    }
            }
            build(l, m, !is_join);
            build(m, r, !is_join);
        };
        build(0, n, true);
        int wm = t % 3;
        for (int u = 0; u < n; ++u) {
            if (wm == 0) H.w[u] = 1;
            else if (wm == 1) H.w[u] = 1 + (rng() % 50);
            else { int r = rng() % 4; H.w[u] = (r == 0 ? 1 : (r == 1 ? 10 : (r == 2 ? 100 : 1000))); }
        }
        uint32_t V1 = (1u << mid) - 1u;
        uint32_t V2 = ((1u << n) - 1u) & ~V1;
        Digraph D1 = H.induced(V1);
        Digraph D2 = H.induced(V2);
        bool ok_h1 = false;
        vector<uint32_t> good_qks;
        for (uint32_t Q = 1; Q < (1u << n); ++Q) {
            if (!H.is_qk(Q) || !check_hall(H, Q).ok) continue;
            good_qks.push_back(Q);
            if ((Q & V2) == 0 && D1.is_qk(Q)) ok_h1 = true;
            if ((Q & V1) == 0 && D2.is_qk(Q >> mid)) ok_h1 = true;
        }
        if (!ok_h1) {
            cout << "FOUND H1 failure at t=" << t << " n=" << n << " mid=" << mid << "\n";
            cout << "  weights: "; for (int i = 0; i < n; ++i) cout << H.w[i] << (i+1<n?",":"\n");
            cout << "  WH-WLQKs of H: ";
            for (auto Q : good_qks) { pm(Q, n); cout << " "; } cout << "\n";
            cout << "  arcs: ";
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if ((H.out_mask[u] >> v) & 1) cout << u << "->" << v << " ";
            cout << "\n";
            break;
        }
    }
    return 0;
}
