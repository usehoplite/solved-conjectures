#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int N;
    vector<vector<Edge>> G;
    vector<int> level, ptr;
    Dinic(int n) : N(n), G(n), level(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        G[u].push_back({v, (int)G[v].size(), cap});
        G[v].push_back({u, (int)G[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q;
        level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : G[u]) if (e.cap > 0 && level[e.to] < 0) {
                level[e.to] = level[u] + 1; q.push(e.to);
            }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)G[u].size(); ++cid) {
            auto &e = G[u][cid];
            if (level[e.to] != level[u] + 1 || e.cap == 0) continue;
            long long tr = dfs(e.to, t, min(pushed, e.cap));
            if (tr == 0) continue;
            e.cap -= tr; G[e.to][e.rev].cap += tr;
            return tr;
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
    vector<uint32_t> out, in, und;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0), und(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        und[u] |= (1u << v); und[v] |= (1u << u);
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t res = S, x = S;
        while (x) { int u = __builtin_ctz(x); res |= out[u]; x &= x - 1; }
        return res;
    }
};

long long wh_def(const Digraph &H, const vector<long long> &m, uint32_t S) {
    uint32_t cov = H.closed_out(S);
    uint32_t all = (1u << H.n) - 1;
    uint32_t unc = all & ~cov;
    long long m_unc = 0;
    for (int u = 0; u < H.n; ++u) if ((unc >> u) & 1u) m_unc += m[u];
    if (m_unc == 0) return 0;
    int s = H.n, t = H.n + 1;
    Dinic dinic(H.n + 2);
    const long long INF = (1LL << 50);
    for (int u = 0; u < H.n; ++u) {
        if (((unc >> u) & 1u) && m[u] > 0) {
            dinic.add_edge(s, u, m[u]);
            uint32_t nb = H.und[u] & cov;
            while (nb) {
                int c = __builtin_ctz(nb); nb &= nb - 1;
                if (m[c] > 0) dinic.add_edge(u, c, INF);
            }
        }
        if (((cov >> u) & 1u) && m[u] > 0) dinic.add_edge(u, t, m[u]);
    }
    return m_unc - dinic.max_flow(s, t);
}

void enum_is(const Digraph &H, int idx, uint32_t cur, uint32_t avail, vector<uint32_t> &res) {
    res.push_back(cur);
    uint32_t a = avail;
    while (a) {
        int u = __builtin_ctz(a); a &= a - 1;
        avail &= ~(1u << u);
        enum_is(H, u + 1, cur | (1u << u), avail & ~H.und[u], res);
    }
}

int main() {
    mt19937_64 rng(777777ULL);
    int tested = 0, any_is_fail = 0, max_cov_fail = 0;
    for (int t = 0; t < 5000; ++t) {
        int n = 4 + (rng() % 8); // n = 4..11
        Digraph H(n);
        double p = 0.15 + 0.65 * ((t % 6) / 5.0);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((double)(rng() % 1000) / 1000.0 < p) {
                    int r = rng() % 3;
                    if (r == 0) H.add_arc(u, v);
                    else if (r == 1) H.add_arc(v, u);
                    else { H.add_arc(u, v); H.add_arc(v, u); }
                }
        vector<long long> m(n);
        for (int i = 0; i < n; ++i) m[i] = (rng() % 4 == 0) ? 0 : (1 + rng() % 500);
        vector<uint32_t> isets;
        enum_is(H, 0, 0, (1u << n) - 1, isets);

        long long best_cov = -1;
        uint32_t best_S = 0;
        bool any_ok = false;
        for (uint32_t S : isets) {
            uint32_t cov = H.closed_out(S);
            long long mc = 0;
            for (int i = 0; i < n; ++i) if ((cov >> i) & 1u) mc += m[i];
            if (mc > best_cov) { best_cov = mc; best_S = S; }
            if (!any_ok && wh_def(H, m, S) == 0) any_ok = true;
        }
        tested++;
        if (!any_ok) { any_is_fail++; cout << "ANY-IS WH FAIL at n=" << n << "!\n"; break; }
        if (wh_def(H, m, best_S) > 0) {
            max_cov_fail++;
            if (max_cov_fail <= 3) {
                cout << "max_cov_IS failed at n=" << n << " (def=" << wh_def(H, m, best_S) << ")\n";
            }
        }
    }
    cout << "[Weighted-Hall-IS] tested=" << tested
         << " any_IS_fails=" << any_is_fail
         << " max_cov_IS_fails=" << max_cov_fail << "\n";
    return 0;
}
