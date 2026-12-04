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
        queue<int> q;
        level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) {
                if (e.cap > 0 && level[e.to] < 0) {
                    level[e.to] = level[u] + 1;
                    q.push(e.to);
                }
            }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); cid++) {
            auto &e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                long long tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) {
                    e.cap -= tr;
                    g[e.to][e.rev].cap += tr;
                    return tr;
                }
            }
        }
        return 0;
    }
    long long max_flow(int s, int t) {
        long long flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (long long pushed = dfs(s, t, (1LL << 60))) flow += pushed;
        }
        return flow;
    }
};

struct Digraph {
    int n;
    vector<uint64_t> out_mask;
    vector<uint64_t> undir_mask;
    vector<long long> w;
};

struct HallResult {
    bool ok;
    long long deficit;
    uint64_t A, K, C, U;
    long long cov;
};

HallResult check_hall(const Digraph &H, uint64_t S) {
    int n = H.n;
    uint64_t C = S;
    for (int i = 0; i < n; i++) if ((S >> i) & 1) C |= H.out_mask[i];
    uint64_t all = (1ULL << n) - 1;
    uint64_t U = all & ~C;
    long long cov = 0, wU = 0;
    for (int i = 0; i < n; i++) {
        if ((C >> i) & 1) cov += H.w[i];
        else wU += H.w[i];
    }
    if (wU == 0) return {true, 0, 0, 0, C, U, cov};
    int src = n, snk = n + 1;
    Dinic dinic(n + 2);
    const long long INF = (1LL << 55);
    for (int u = 0; u < n; u++) {
        if ((U >> u) & 1) {
            dinic.add_edge(src, u, H.w[u]);
            uint64_t nbrs = H.undir_mask[u] & C;
            for (int c = 0; c < n; c++) if ((nbrs >> c) & 1) dinic.add_edge(u, c, INF);
        } else {
            dinic.add_edge(u, snk, H.w[u]);
        }
    }
    long long flow = dinic.max_flow(src, snk);
    if (flow == wU) return {true, 0, 0, 0, C, U, cov};
    vector<int> vis(n + 2, 0);
    queue<int> q;
    vis[src] = 1; q.push(src);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : dinic.g[u]) {
            if (e.cap > 0 && !vis[e.to]) { vis[e.to] = 1; q.push(e.to); }
        }
    }
    uint64_t A = 0, NU_A_C = 0;
    for (int u = 0; u < n; u++) if (((U >> u) & 1) && vis[u]) {
        A |= (1ULL << u);
        NU_A_C |= (H.undir_mask[u] & C);
    }
    return {false, wU - flow, A, C & ~NU_A_C, C, U, cov};
}

int best_in_clique(const Digraph &H, uint64_t M) {
    int best = -1; long long best_w = -1;
    for (int i = 0; i < H.n; i++) if ((M >> i) & 1) {
        uint64_t cov = (1ULL << i) | (H.out_mask[i] & M);
        long long cw = 0;
        for (int j = 0; j < H.n; j++) if ((cov >> j) & 1) cw += H.w[j];
        if (cw > best_w) { best_w = cw; best = i; }
    }
    return best;
}

long long w_of(const Digraph &H, uint64_t M) {
    long long s = 0; for (int i = 0; i < H.n; i++) if ((M >> i) & 1) s += H.w[i]; return s;
}

int main() {
    mt19937_64 rng(987654321ULL);
    int trials = 50000, fails_4cand = 0, fails_any_A1A2 = 0;
    for (int t = 0; t < trials; t++) {
        int n1 = 2 + rng() % 6;
        int n2 = 2 + rng() % 6;
        int n = n1 + n2;
        Digraph H; H.n = n;
        H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
        for (int i = 0; i < n1; i++)
            for (int j = i + 1; j < n1; j++) {
                H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
            }
        for (int i = n1; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
            }
        double p = uniform_real_distribution<double>(0.1, 1.0)(rng);
        for (int i = 0; i < n1; i++)
            for (int j = n1; j < n; j++)
                if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                    H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                    if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
                }
        for (int i = 0; i < n; i++) H.w[i] = (rng() % 3 == 0) ? 1 : (10 + rng() % 100);

        uint64_t K1 = (1ULL << n1) - 1;
        uint64_t K2 = ((1ULL << n) - 1) ^ K1;
        long long w1 = w_of(H, K1), w2 = w_of(H, K2);
        int best_x = -1; long long best_xw = -1;
        int best_y = -1; long long best_yw = -1;
        vector<int> A1, A2;
        for (int i = 0; i < n1; i++) {
            if (2 * w_of(H, ((1ULL << i) | H.out_mask[i]) & K1) >= w1) {
                A1.push_back(i);
                long long c = w_of(H, (1ULL << i) | H.out_mask[i]);
                if (c > best_xw) { best_xw = c; best_x = i; }
            }
        }
        for (int i = n1; i < n; i++) {
            if (2 * w_of(H, ((1ULL << i) | H.out_mask[i]) & K2) >= w2) {
                A2.push_back(i);
                long long c = w_of(H, (1ULL << i) | H.out_mask[i]);
                if (c > best_yw) { best_yw = c; best_y = i; }
            }
        }

        auto test_v = [&](int v) -> bool {
            auto hr = check_hall(H, 1ULL << v);
            if (hr.ok) return true;
            uint64_t non_adj = hr.A & ~H.undir_mask[v] & ~(1ULL << v);
            if (non_adj) {
                int b = best_in_clique(H, non_adj);
                if (check_hall(H, (1ULL << v) | (1ULL << b)).ok) return true;
            }
            return false;
        };

        if (!test_v(best_x) && !test_v(best_y)) {
            fails_4cand++;
            bool any_ok = false;
            for (int v : A1) if (test_v(v)) { any_ok = true; break; }
            for (int v : A2) if (!any_ok && test_v(v)) { any_ok = true; break; }
            if (!any_ok) fails_any_A1A2++;
        }
    }
    cout << "Co-bipartite trials=" << trials
         << ", 4-cand fails=" << fails_4cand
         << ", any A1/A2 {v} or {v,b*} fails=" << fails_any_A1A2 << "\n";
    return 0;
}
