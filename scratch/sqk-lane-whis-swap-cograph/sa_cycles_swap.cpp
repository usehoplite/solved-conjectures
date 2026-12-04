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
    void set_pair(int u, int v, int state) {
        // state: 0=none, 1=u->v, 2=v->u, 3=digon
        out_mask[u] &= ~(1u << v); in_mask[v] &= ~(1u << u);
        out_mask[v] &= ~(1u << u); in_mask[u] &= ~(1u << v);
        undir_mask[u] &= ~(1u << v); undir_mask[v] &= ~(1u << u);
        if (state == 1 || state == 3) add_arc(u, v);
        if (state == 2 || state == 3) add_arc(v, u);
    }
    int get_pair(int u, int v) const {
        int a = (out_mask[u] >> v) & 1;
        int b = (out_mask[v] >> u) & 1;
        return a + 2 * b;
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

struct HallResult {
    bool ok;
    uint32_t minA, maxA;
};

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
        } else {
            dinic.add_edge(u, SNK, H.w[u]);
        }
    }
    long long flow = dinic.max_flow(SRC, SNK);
    if (flow == H.weight(U)) return {true, 0, 0};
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

// mode: 1=Maximal-Lemma1, 2=All-WHIS(H[A]), 3=All-Lane56Peel
vector<uint32_t> get_IAs(const Digraph &H, uint32_t A, int mode) {
    vector<int> verts;
    for (int u = 0; u < H.n; ++u) if ((A >> u) & 1) verts.push_back(u);
    int k = verts.size();
    long long wA = H.weight(A);
    vector<uint32_t> res;
    if (mode == 3) {
        set<uint32_t> uniq;
        function<void(uint32_t, uint32_t)> peel = [&](uint32_t rem, uint32_t cur) {
            if (!rem) { uniq.insert(cur); return; }
            if (uniq.size() > 32) return;
            uint32_t tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                uint32_t outv = (H.out_mask[v] | (1u << v)) & rem;
                uint32_t rv = (H.in_mask[v] & ~outv) & rem;
                if (H.weight(outv) > H.weight(rv))
                    peel(rem & ~(H.undir_mask[v] | (1u << v)), cur | (1u << v));
                tmp &= tmp - 1;
            }
        };
        peel(A, 0);
        return vector<uint32_t>(uniq.begin(), uniq.end());
    }
    Digraph sub = (mode == 2) ? H.induced(A) : Digraph(0);
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if (idx == k) {
            if (mode == 1) {
                if ((A & ~forb) != 0) return;
                uint32_t cov = H.closed_out(cur) & A;
                if (2 * H.weight(cov) > wA) res.push_back(cur);
            } else if (mode == 2) {
                uint32_t sm = 0;
                for (int i = 0; i < k; ++i) if ((cur >> verts[i]) & 1) sm |= (1u << i);
                if (check_hall(sub, sm).ok) res.push_back(cur);
            }
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, forb);
        if (!((forb >> v) & 1)) dfs(idx + 1, cur | (1u << v), forb | H.undir_mask[v] | (1u << v));
    };
    dfs(0, 0, 0);
    return res;
}

// Returns {has_cycle, longest_path_len, cycle_nodes}
tuple<bool, int, vector<uint32_t>> eval_state_graph(const Digraph &H, bool use_maxA, int mode) {
    int n = H.n;
    vector<uint32_t> iss;
    for (uint32_t m = 0; m < (1u << n); ++m) if (H.is_indep(m)) iss.push_back(m);
    unordered_map<uint32_t, int> id;
    for (int i = 0; i < (int)iss.size(); ++i) id[iss[i]] = i;
    int N = iss.size();
    vector<vector<int>> adj(N);
    for (int i = 0; i < N; ++i) {
        HallResult hr = check_hall(H, iss[i]);
        if (hr.ok) continue;
        uint32_t A = use_maxA ? hr.maxA : hr.minA;
        auto IAs = get_IAs(H, A, mode);
        for (uint32_t IA : IAs) {
            uint32_t B = iss[i] & H.undir_nb(IA);
            uint32_t nxt = (iss[i] & ~B) | IA;
            adj[i].push_back(id[nxt]);
        }
    }
    vector<int> color(N, 0), parent(N, -1), dp(N, -1);
    vector<uint32_t> cyc;
    function<int(int)> dfs = [&](int u) -> int {
        color[u] = 1;
        int best = 0;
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
        color[u] = 2;
        dp[u] = best;
        return best;
    };
    int max_len = 0;
    for (int i = 0; i < N; ++i) {
        if (color[i] == 0) {
            int r = dfs(i);
            if (r == -1) return {true, 999, cyc};
            max_len = max(max_len, r);
        }
    }
    return {false, max_len, {}};
}

void print_digraph_cycle(const Digraph &H, const vector<uint32_t> &cyc, const string &label) {
    cout << "!!! CYCLE FOUND [" << label << "] n=" << H.n << " len=" << cyc.size() << " !!!\n  cycle: ";
    for (auto s : cyc) {
        cout << "{";
        bool f = true;
        for (int i = 0; i < H.n; ++i) if ((s >> i) & 1) { if (!f) cout << ","; cout << i; f = false; }
        cout << "} -> ";
    }
    cout << "(repeat)\n  weights: ";
    for (int i = 0; i < H.n; ++i) cout << H.w[i] << (i + 1 < H.n ? "," : "\n");
    cout << "  arcs: ";
    for (int u = 0; u < H.n; ++u)
        for (int v = 0; v < H.n; ++v)
            if ((H.out_mask[u] >> v) & 1) cout << u << "->" << v << " ";
    cout << "\n";
}

int main() {
    mt19937_64 rng(12345);
    const long long WVALS[5] = {1, 3, 10, 100, 1000};
    const char* mnames[4] = {"", "Maximal-Lemma1", "All-WHIS(H[A])", "All-Lane56Peel"};

    for (int mode : {1, 3, 2}) {
        for (int ua = 0; ua < 2; ++ua) {
            bool found_cyc = false;
            int global_max_len = 0;
            int total_evals = 0;
            for (int restart = 0; restart < 40 && !found_cyc; ++restart) {
                int n = 7 + (restart % 4); // 7..10
                Digraph H(n);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if ((rng() % 100) < 50) H.set_pair(u, v, 1 + (rng() % 3));
                for (int u = 0; u < n; ++u) H.w[u] = WVALS[rng() % 5];

                auto [has_c, cur_len, cyc] = eval_state_graph(H, ua == 1, mode);
                total_evals++;
                if (has_c) {
                    print_digraph_cycle(H, cyc, string(mnames[mode]) + (ua ? " maxA" : " minA"));
                    found_cyc = true; break;
                }
                global_max_len = max(global_max_len, cur_len);

                for (int step = 0; step < 150 && !found_cyc; ++step) {
                    // Mutate 1 arc or 1 weight
                    bool mut_w = (rng() % 3 == 0);
                    int u = rng() % n, v = rng() % n;
                    long long old_w = H.w[u];
                    int old_st = 0;
                    if (mut_w) {
                        H.w[u] = WVALS[rng() % 5];
                    } else {
                        while (v == u) v = rng() % n;
                        old_st = H.get_pair(u, v);
                        H.set_pair(u, v, rng() % 4);
                    }
                    auto [hc2, len2, cyc2] = eval_state_graph(H, ua == 1, mode);
                    total_evals++;
                    if (hc2) {
                        print_digraph_cycle(H, cyc2, string(mnames[mode]) + (ua ? " maxA" : " minA"));
                        found_cyc = true; break;
                    }
                    global_max_len = max(global_max_len, len2);
                    double temp = 0.6 * (1.0 - step / 150.0) + 0.05;
                    if (len2 >= cur_len || ((rng() % 10000) / 10000.0) < exp((len2 - cur_len) / temp)) {
                        cur_len = len2;
                    } else {
                        if (mut_w) H.w[u] = old_w;
                        else H.set_pair(u, v, old_st);
                    }
                }
            }
            cout << "[" << mnames[mode] << " " << (ua ? "maxA" : "minA") << "] evals=" << total_evals
                 << " found_cycle=" << found_cyc << " max_path_len=" << global_max_len << "\n";
        }
    }
    return 0;
}
