#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int N;
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : N(n), g(n), level(n), ptr(n) {}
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
                if (e.cap > 0 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push(e.to); }
            }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto &e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                long long tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) { e.cap -= tr; g[e.to][e.rev].cap += tr; return tr; }
            }
        }
        return 0;
    }
    long long max_flow(int s, int t) {
        long long flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (long long pushed = dfs(s, t, (long long)4e18)) flow += pushed;
        }
        return flow;
    }
};

pair<bool, uint32_t> check_wh_with_violator(int n, const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t C) {
    uint32_t U = ((1u << n) - 1u) ^ C;
    if (U == 0) return {true, 0};
    int S = n, T = n + 1;
    Dinic d(n + 2);
    long long need = 0;
    const long long INF = (long long)1e15;
    for (int u = 0; u < n; ++u) {
        if (U & (1u << u)) {
            if (m[u] > 0) {
                d.add_edge(S, u, m[u]);
                need += m[u];
                uint32_t nbrs = adjU[u] & C;
                while (nbrs) {
                    int v = __builtin_ctz(nbrs); nbrs &= nbrs - 1;
                    d.add_edge(u, v, INF);
                }
            }
        } else {
            if (m[u] > 0) d.add_edge(u, T, m[u]);
        }
    }
    if (need == 0) return {true, 0};
    if (d.max_flow(S, T) == need) return {true, 0};
    vector<int> vis(n + 2, 0);
    queue<int> q;
    vis[S] = 1; q.push(S);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : d.g[u]) if (e.cap > 0 && !vis[e.to]) { vis[e.to] = 1; q.push(e.to); }
    }
    uint32_t A = 0;
    for (int u = 0; u < n; ++u) if ((U & (1u << u)) && vis[u]) A |= (1u << u);
    return {false, A};
}

uint32_t lane56_is(int n, const vector<uint32_t>& out, const vector<uint32_t>& in,
                   const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t mask) {
    uint32_t S = 0;
    while (mask) {
        int best_v = -1;
        long long best_val = (long long)-4e18;
        uint32_t tmp = mask;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            uint32_t Np = (out[v] | (1u << v)) & mask;
            uint32_t R = (in[v] & ~Np) & mask;
            long long val = 0;
            for (int u = 0; u < n; ++u) {
                if (Np & (1u << u)) val += m[u];
                if (R & (1u << u)) val -= m[u];
            }
            if (val > best_val) { best_val = val; best_v = v; }
        }
        S |= (1u << best_v);
        mask &= ~(adjU[best_v] | (1u << best_v));
    }
    return S;
}

pair<bool, int> run_swap(int n, const vector<uint32_t>& out, const vector<uint32_t>& in,
                         const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t S) {
    uint32_t all = (1u << n) - 1u;
    set<uint32_t> seen;
    int steps = 0;
    while (steps < 60) {
        uint32_t cov = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov |= out[u]; }
        auto [pass, A] = check_wh_with_violator(n, adjU, m, cov);
        if (pass) return {true, steps};
        if (seen.count(S)) return {false, steps};
        seen.insert(S);
        uint32_t NA = 0; tmp = A;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; NA |= adjU[u]; }
        uint32_t B = NA & cov;
        uint32_t I_A = lane56_is(n, out, in, adjU, m, A);
        uint32_t S_new = (S & ~B) | I_A;
        uint32_t forbid = S_new; tmp = S_new;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; forbid |= adjU[u]; }
        S_new |= lane56_is(n, out, in, adjU, m, all & ~forbid);
        S = S_new;
        steps++;
    }
    return {false, steps};
}

int main() {
    mt19937_64 rng(55555);
    static const long long W[7] = {1, 2, 5, 10, 100, 1000, 10000};

    for (int n : {6, 8, 10, 12}) {
        vector<uint32_t> out(n, 0), in(n, 0), adjU(n, 0);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((rng() % 100) < 40) {
                    adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                    if (rng() & 1) { out[u] |= (1u << v); in[v] |= (1u << u); }
                    else { out[v] |= (1u << u); in[u] |= (1u << v); }
                }
        vector<long long> m(n);
        for (int u = 0; u < n; ++u) m[u] = W[rng() % 7];
        uint32_t all = (1u << n) - 1u;
        auto [ok0, cur_st] = run_swap(n, out, in, adjU, m, lane56_is(n, out, in, adjU, m, all));
        int best_st = cur_st;
        bool found_cyc = !ok0;
        for (int it = 0; it < 20000 && !found_cyc; ++it) {
            auto out_b = out, in_b = in, adj_b = adjU; auto m_b = m;
            int mv = rng() % 3;
            if (mv == 0) {
                int u = rng() % n, v = rng() % n;
                if (u != v) {
                    if (adjU[u] & (1u << v)) {
                        if (out[u] & (1u << v)) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); out[v] |= (1u << u); in[u] |= (1u << v); }
                        else { out[v] &= ~(1u << u); in[u] &= ~(1u << v); out[u] |= (1u << v); in[v] |= (1u << u); }
                    } else {
                        adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                        out[u] |= (1u << v); in[v] |= (1u << u);
                    }
                }
            } else if (mv == 1) {
                int u = rng() % n;
                m[u] = W[rng() % 7];
            } else {
                int u = rng() % n, v = rng() % n;
                if (u != v) {
                    if (adjU[u] & (1u << v)) {
                        adjU[u] &= ~(1u << v); adjU[v] &= ~(1u << u);
                        out[u] &= ~(1u << v); in[v] &= ~(1u << u);
                        out[v] &= ~(1u << u); in[u] &= ~(1u << v);
                    } else {
                        adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                        out[u] |= (1u << v); in[v] |= (1u << u);
                    }
                }
            }
            auto [ok, st] = run_swap(n, out, in, adjU, m, lane56_is(n, out, in, adjU, m, all));
            if (!ok) {
                found_cyc = true;
                cout << "!!! CYCLE FOUND at n=" << n << " steps=" << st << " !!!\n";
                cout << "m=["; for (int i = 0; i < n; ++i) cout << m[i] << (i+1<n?",":""); cout << "]\narcs=[";
                bool f = true;
                for (int a = 0; a < n; ++a) for (int b = 0; b < n; ++b) if (out[a] & (1u << b)) {
                    if (!f) cout << ","; f = false; cout << "(" << a << "," << b << ")";
                }
                cout << "]\n";
                break;
            }
            if (st >= cur_st || (rng() % 100) < 10) {
                cur_st = st; best_st = max(best_st, st);
            } else { out = out_b; in = in_b; adjU = adj_b; m = m_b; }
        }
        if (!found_cyc) cout << "[Swap-Cycle SA n=" << n << "] 20000 iters: 0 cycles! max_steps=" << best_st << "\n";
    }
    return 0;
}
