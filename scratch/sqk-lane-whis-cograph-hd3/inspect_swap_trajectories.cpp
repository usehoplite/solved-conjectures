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
            for (auto &e : g[u]) if (e.cap > 0 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push(e.to); }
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

tuple<bool, uint32_t, long long> check_wh_detail(int n, const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t C) {
    uint32_t U = ((1u << n) - 1u) ^ C;
    if (U == 0) return {true, 0, 0};
    int S = n, T = n + 1;
    Dinic d(n + 2);
    long long need = 0;
    const long long INF = (long long)1e15;
    for (int u = 0; u < n; ++u) {
        if (U & (1u << u)) {
            if (m[u] > 0) {
                d.add_edge(S, u, m[u]); need += m[u];
                uint32_t nbrs = adjU[u] & C;
                while (nbrs) { int v = __builtin_ctz(nbrs); nbrs &= nbrs - 1; d.add_edge(u, v, INF); }
            }
        } else if (m[u] > 0) d.add_edge(u, T, m[u]);
    }
    if (need == 0) return {true, 0, 0};
    long long f = d.max_flow(S, T);
    if (f == need) return {true, 0, 0};
    vector<int> vis(n + 2, 0);
    queue<int> q;
    vis[S] = 1; q.push(S);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : d.g[u]) if (e.cap > 0 && !vis[e.to]) { vis[e.to] = 1; q.push(e.to); }
    }
    uint32_t A = 0;
    for (int u = 0; u < n; ++u) if ((U & (1u << u)) && vis[u]) A |= (1u << u);
    return {false, A, need - f};
}

uint32_t lane56_is(int n, const vector<uint32_t>& out, const vector<uint32_t>& in,
                   const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t mask) {
    uint32_t S = 0;
    while (mask) {
        int best_v = -1; long long best_val = (long long)-4e18;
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

int main() {
    mt19937_64 rng(11111);
    static const long long W[6] = {1, 3, 10, 100, 1000, 10000};
    int deficit_inc = 0, mS_dec = 0, mC_dec = 0, total_steps = 0, printed = 0;

    for (int it = 0; it < 20000; ++it) {
        int n = 6 + (it % 6);
        vector<uint32_t> out(n, 0), in(n, 0), adjU(n, 0);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((rng() % 100) < 40) {
                    adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                    if (rng() & 1) { out[u] |= (1u << v); in[v] |= (1u << u); }
                    else { out[v] |= (1u << u); in[u] |= (1u << v); }
                }
        vector<long long> m(n);
        for (int u = 0; u < n; ++u) m[u] = W[rng() % 6];
        uint32_t all = (1u << n) - 1u;
        uint32_t S = lane56_is(n, out, in, adjU, m, all);
        vector<tuple<uint32_t, long long, long long, long long>> traj;
        for (int st = 0; st < 20; ++st) {
            uint32_t cov = S, tmp = S;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov |= out[u]; }
            long long mS = 0, mC = 0;
            for (int u = 0; u < n; ++u) { if (S & (1u << u)) mS += m[u]; if (cov & (1u << u)) mC += m[u]; }
            auto [pass, A, def] = check_wh_detail(n, adjU, m, cov);
            traj.push_back({S, mS, mC, def});
            if (pass) break;
            total_steps++;
            uint32_t NA = 0; tmp = A;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; NA |= adjU[u]; }
            uint32_t B = NA & cov;
            uint32_t I_A = lane56_is(n, out, in, adjU, m, A);
            S = (S & ~B) | I_A;
        }
        for (size_t i = 1; i < traj.size(); ++i) {
            if (get<3>(traj[i]) >= get<3>(traj[i-1])) deficit_inc++;
            if (get<1>(traj[i]) <= get<1>(traj[i-1])) mS_dec++;
            if (get<2>(traj[i]) <= get<2>(traj[i-1])) mC_dec++;
        }
        if (traj.size() >= 4 && printed < 5) {
            printed++;
            cout << "Trajectory #" << printed << " (n=" << n << ", steps=" << traj.size()-1 << "):\n";
            for (size_t i = 0; i < traj.size(); ++i) {
                cout << "  st=" << i << " S=" << get<0>(traj[i]) << " m(S)=" << get<1>(traj[i])
                     << " m(C)=" << get<2>(traj[i]) << " def=" << get<3>(traj[i]) << "\n";
            }
        }
    }
    cout << "[Monotonicity Check over " << total_steps << " swap steps] deficit_nondec=" << deficit_inc
         << " m(S)_noninc=" << mS_dec << " m(C)_noninc=" << mC_dec << "\n";
    return 0;
}
