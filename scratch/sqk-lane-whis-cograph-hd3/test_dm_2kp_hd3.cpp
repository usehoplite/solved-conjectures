#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev; int cap; };
    int N;
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : N(n), g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, int cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q;
        level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) if (e.cap > 0 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push(e.to); }
        }
        return level[t] >= 0;
    }
    int dfs(int u, int t, int pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto &e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                int tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) { e.cap -= tr; g[e.to][e.rev].cap += tr; return tr; }
            }
        }
        return 0;
    }
    int max_flow(int s, int t) {
        int flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (int pushed = dfs(s, t, 1e9)) flow += pushed;
        }
        return flow;
    }
};

// Compute a QK of induced subgraph mask via Chvatal-Lovasz
uint32_t cl_qk(int n, const vector<uint32_t>& out, const vector<uint32_t>& in, uint32_t mask) {
    if (mask == 0) return 0;
    int v = __builtin_ctz(mask);
    uint32_t rem = mask & ~(out[v] | (1u << v));
    uint32_t Q = cl_qk(n, out, in, rem);
    if ((Q & in[v]) == 0) Q |= (1u << v);
    return Q;
}

// Compute an out-kernel of a DAG (acyclic induced subgraph mask)
uint32_t dag_ok(int n, const vector<uint32_t>& out, const vector<uint32_t>& in, uint32_t mask) {
    uint32_t K = 0;
    while (mask) {
        // Find a source in mask (or sink? Out-kernel: N^+[K] = V, so pick a SOURCE in mask, delete N^+[s]!)
        int s = -1;
        uint32_t tmp = mask;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((in[u] & mask) == 0) { s = u; break; }
        }
        if (s == -1) return 0; // not DAG
        K |= (1u << s);
        mask &= ~(out[s] | (1u << s));
    }
    return K;
}

// Check Hd3(D, Q)
bool check_hd3(int n, const vector<uint32_t>& adjU, uint32_t Q) {
    vector<uint32_t> d3(n);
    for (int i = 0; i < n; ++i) {
        uint32_t cur = 1u << i;
        for (int s = 0; s < 3; ++s) {
            uint32_t nx = cur, t = cur;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; nx |= adjU[u]; }
            cur = nx;
        }
        d3[i] = cur;
    }
    vector<int> qv, rv;
    for (int i = 0; i < n; ++i) if (Q & (1u << i)) qv.push_back(i); else rv.push_back(i);
    int L = qv.size(), R = rv.size();
    Dinic d(L + R + 2);
    int S = L + R, T = L + R + 1;
    for (int i = 0; i < L; ++i) {
        d.add_edge(S, i, 1);
        for (int j = 0; j < R; ++j) if (d3[qv[i]] & (1u << rv[j])) d.add_edge(i, L + j, 1);
    }
    for (int j = 0; j < R; ++j) d.add_edge(L + j, T, 1);
    return d.max_flow(S, T) == L;
}

int main() {
    mt19937_64 rng(20261204);
    int tested = 0, dm_hd3_fails = 0, dm_hd2_fails = 0;
    // Generate 10,000 random source-free 2-acyclic (2-KP) digraphs n=10..22 (high diameter / sparse + sink leaves!)
    for (int it = 0; it < 10000; ++it) {
        int n = 10 + (it % 13); // 10..22
        int n1 = n / 2;
        vector<uint32_t> out(n, 0), in(n, 0), adjU(n, 0);
        auto add = [&](int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); adjU[u] |= (1u << v); adjU[v] |= (1u << u); };
        // A1 = [0, n1) DAG (arcs u->v only for u < v), A2 = [n1, n) DAG (arcs u->v only for u < v)
        // Cross arcs between A1 and A2 arbitrary!
        double p_in = 0.25, p_cross = 0.20 + 0.30 * (it % 3) / 2.0;
        for (int u = 0; u < n1; ++u)
            for (int v = u + 1; v < n1; ++v)
                if (uniform_real_distribution<double>(0, 1)(rng) < p_in) add(u, v);
        for (int u = n1; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (uniform_real_distribution<double>(0, 1)(rng) < p_in) add(u, v);
        for (int u = 0; u < n1; ++u)
            for (int v = n1; v < n; ++v)
                if (uniform_real_distribution<double>(0, 1)(rng) < p_cross) {
                    if (rng() & 1) add(u, v); else add(v, u);
                }
        // Ensure source-free by adding an incoming cross-arc to any source
        for (int u = 0; u < n1; ++u) if (in[u] == 0) add(n1 + (rng() % (n - n1)), u);
        for (int v = n1; v < n; ++v) if (in[v] == 0) add(rng() % n1, v);

        // Dulmage-Mendelsohn on (A1, A2; E_U(A1, A2))
        Dinic d(n + 2);
        int S = n, T = n + 1;
        for (int u = 0; u < n1; ++u) {
            d.add_edge(S, u, 1);
            for (int v = n1; v < n; ++v) if (adjU[u] & (1u << v)) d.add_edge(u, v, 100);
        }
        for (int v = n1; v < n; ++v) d.add_edge(v, T, 1);
        d.max_flow(S, T);
        vector<int> vis(n + 2, 0);
        queue<int> q; vis[S] = 1; q.push(S);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : d.g[u]) if (e.cap > 0 && !vis[e.to]) { vis[e.to] = 1; q.push(e.to); }
        }
        uint32_t C = 0;
        for (int u = 0; u < n1; ++u) if (vis[u]) C |= (1u << u);
        for (int v = n1; v < n; ++v) if (!vis[v]) C |= (1u << v);

        // Universal OKP 1-Cover QK: W = V \ N^+[C], Q_W = QK(D[W]), K' = OK(D[C \ N^+(Q_W)])
        uint32_t NC = C, tmp = C;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; NC |= out[u]; }
        uint32_t all = (1u << n) - 1u;
        uint32_t W = all & ~NC;
        uint32_t QW = cl_qk(n, out, in, W);
        uint32_t NQW = 0; tmp = QW;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; NQW |= out[u]; }
        uint32_t Kp = dag_ok(n, out, in, C & ~NQW);
        uint32_t Q = QW | Kp;

        tested++;
        if (!check_hd3(n, adjU, Q)) {
            dm_hd3_fails++;
            if (dm_hd3_fails <= 2) {
                cout << "  DM-QK Hd3 FAIL at n=" << n << " |Q|=" << __builtin_popcount(Q)
                     << " |QW|=" << __builtin_popcount(QW) << " |Kp|=" << __builtin_popcount(Kp) << "\n";
            }
        }
    }
    cout << "[DM + OKP-1-Cover QK on 2-acyclic (2-KP) n=10..22] tested=" << tested
         << " dm_hd3_fails=" << dm_hd3_fails << "\n";
    return 0;
}
