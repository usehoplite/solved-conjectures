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
        vector<int> path;
        int cur = i;
        while (cur != -1 && state[cur] == 0) {
            state[cur] = 1; path.push_back(cur); cur = nxt[cur];
        }
        if (cur != -1 && state[cur] == 1) {
            cyc_out.clear(); bool in = false;
            for (int x : path) { if (x == cur) in = true; if (in) cyc_out.push_back(iss[x]); }
            return {true, 999};
        }
        int base = (cur == -1) ? 0 : dp[cur];
        for (int j = (int)path.size() - 1; j >= 0; --j) {
            dp[path[j]] = ++base;
            state[path[j]] = 2;
            max_len = max(max_len, base);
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
    cout << "=== 1. Inspecting G8_ori (8-vertex oriented cycle) ===\n";
    Digraph G8(8);
    G8.w = {1000,100,3,3,10,3,1000,1};
    vector<pair<int,int>> arcs8 = {
        {0,1},{0,5},{0,7},{1,3},{1,4},{2,4},{2,5},{2,6},
        {3,0},{3,2},{3,4},{4,0},{4,5},{4,7},{5,1},{6,0},{6,1},{6,5},{7,2},{7,3},{7,6}
    };
    for (auto [u,v] : arcs8) G8.add_arc(u, v);
    // Verify digon-free
    int digons = 0;
    for (int u = 0; u < 8; ++u) for (int v = u+1; v < 8; ++v) if (((G8.out_mask[u]>>v)&1) && ((G8.out_mask[v]>>u)&1)) digons++;
    cout << "  G8 digons=" << digons << "\n";
    for (uint32_t S : {1u<<3, 1u<<7, 1u<<4, 1u<<2}) {
        auto hr = check_hall(G8, S);
        cout << "  S="; pm(S, 8); cout << " C="; pm(G8.closed_out(S), 8);
        cout << " def=" << hr.deficit << " minA="; pm(hr.minA, 8); cout << " maxA="; pm(hr.maxA, 8);
        cout << " det0="; pm(det_lane56(G8, hr.minA, 0), 8);
        cout << " det1="; pm(det_lane56(G8, hr.minA, 1), 8);
        cout << " det2="; pm(det_lane56(G8, hr.minA, 2), 8);
        cout << "\n";
    }
    for (int var : {0, 1, 2}) {
        vector<uint32_t> cyc;
        auto [hc, ml] = eval_det(G8, false, var, cyc);
        cout << "  G8 det_lane56 var=" << var << " minA: cycle=" << hc << " max_len=" << ml << "\n";
    }

    cout << "\n=== 2. SA Hunt for DETERMINISTIC Lane56 Swap Cycle (var=0 max-diff, minA, oriented) ===\n";
    mt19937_64 rng(999);
    const long long WVALS[5] = {1, 3, 10, 100, 1000};
    bool found_det = false;
    int global_ml = 0;
    for (int restart = 0; restart < 120 && !found_det; ++restart) {
        int n = 7 + (restart % 4);
        Digraph H(n);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((rng() % 100) < 55) H.set_pair(u, v, 1 + (rng() % 2));
        for (int u = 0; u < n; ++u) H.w[u] = WVALS[rng() % 5];
        vector<uint32_t> cyc;
        auto [hc, cur_len] = eval_det(H, false, 0, cyc);
        if (hc) { found_det = true; }
        for (int step = 0; step < 200 && !found_det; ++step) {
            bool mut_w = (rng() % 3 == 0);
            int u = rng() % n, v = rng() % n;
            long long old_w = H.w[u]; int old_st = 0;
            if (mut_w) H.w[u] = WVALS[rng() % 5];
            else { while (v == u) v = rng() % n; old_st = H.get_pair(u, v); H.set_pair(u, v, rng() % 3); }
            auto [hc2, len2] = eval_det(H, false, 0, cyc);
            global_ml = max(global_ml, len2);
            if (hc2) {
                found_det = true;
                cout << "  !!! FOUND ORIENTED DET-MAXDIFF LANE56 minA CYCLE at n=" << n << " len=" << cyc.size() << "!\n  cycle: ";
                for (auto s : cyc) { pm(s, n); cout << " -> "; }
                cout << "(repeat)\n  w: "; for (int i = 0; i < n; ++i) cout << H.w[i] << (i+1<n?",":"\n");
                cout << "  arcs: ";
                for (int a = 0; a < n; ++a) for (int b = 0; b < n; ++b) if ((H.out_mask[a]>>b)&1) cout << a << "->" << b << " ";
                cout << "\n";
                break;
            }
            double temp = 0.6 * (1.0 - step / 200.0) + 0.05;
            if (len2 >= cur_len || ((rng() % 10000) / 10000.0) < exp((len2 - cur_len) / temp)) cur_len = len2;
            else { if (mut_w) H.w[u] = old_w; else H.set_pair(u, v, old_st); }
        }
    }
    if (!found_det) cout << "  No oriented det-maxdiff cycle found in 24k SA evals (max_len=" << global_ml << ")\n";

    cout << "\n=== 3. Exhaustive ALL-Start-QK QK-Hall-Swap on Cographs (2000 top-joins n=4..9) ===\n";
    uniform_real_distribution<double> uni(0.0, 1.0);
    int cog_cyc = 0, cog_max_st = 0, cog_total_qks = 0;
    for (int t = 0; t < 2000; ++t) {
        int n = 4 + (t % 6);
        Digraph H(n);
        double pd = (t % 3 == 0) ? 0.2 : 0.0;
        function<void(int, int, bool)> build = [&](int l, int r, bool is_join) {
            int len = r - l; if (len <= 1) return;
            int m = l + 1 + (rng() % (len - 1));
            if (is_join) {
                for (int u = l; u < m; ++u)
                    for (int v = m; v < r; ++v) {
                        if (uni(rng) < pd) { H.add_arc(u, v); H.add_arc(v, u); }
                        else if (uni(rng) < 0.5) H.add_arc(u, v);
                        else H.add_arc(v, u);
                    }
            }
            build(l, m, !is_join); build(m, r, !is_join);
        };
        build(0, n, true);
        int wm = t % 3;
        for (int u = 0; u < n; ++u) {
            if (wm == 0) H.w[u] = 1;
            else if (wm == 1) H.w[u] = 1 + (rng() % 50);
            else { int r = rng() % 4; H.w[u] = (r == 0 ? 1 : (r == 1 ? 10 : (r == 2 ? 100 : 1000))); }
        }
        uint32_t all = (1u << n) - 1u;
        for (uint32_t S0 = 1; S0 < (1u << n); ++S0) {
            if (!H.is_qk(S0)) continue;
            cog_total_qks++;
            unordered_set<uint32_t> seen;
            uint32_t S = S0; int steps = 0;
            while (true) {
                if (seen.count(S)) { cog_cyc++; break; }
                seen.insert(S);
                uint32_t C = H.closed_out(S), C2 = H.closed_out(C);
                if (C2 != all) {
                    uint32_t Z = all & ~C2;
                    Digraph HZ = H.induced(Z);
                    uint32_t qz = 0;
                    for (uint32_t q = 1; q < (1u << HZ.n); ++q) if (HZ.is_qk(q) && check_hall(HZ, q).ok) { qz = q; break; }
                    uint32_t QZ = 0; int idx = 0;
                    for (int u = 0; u < n; ++u) if ((Z >> u) & 1) { if ((qz >> idx) & 1) QZ |= (1u << u); idx++; }
                    S = (S & ~H.undir_nb(QZ)) | QZ;
                    steps++; continue;
                }
                auto hr = check_hall(H, S);
                if (hr.ok) { cog_max_st = max(cog_max_st, steps); break; }
                uint32_t A = hr.minA;
                Digraph HA = H.induced(A);
                uint32_t qa = 0;
                for (uint32_t q = 1; q < (1u << HA.n); ++q) if (HA.is_qk(q) && check_hall(HA, q).ok) { qa = q; break; }
                uint32_t QA = 0; int idx = 0;
                for (int u = 0; u < n; ++u) if ((A >> u) & 1) { if ((qa >> idx) & 1) QA |= (1u << u); idx++; }
                S = (S & ~H.undir_nb(QA)) | QA;
                steps++;
                if (steps > 40) { cog_cyc++; break; }
            }
        }
    }
    cout << "Cograph QK-Hall-Swap across " << cog_total_qks << " starting QKs: cycles=" << cog_cyc << " max_steps=" << cog_max_st << "\n";
    return 0;
}
