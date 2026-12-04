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
        for (int &cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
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
            while (long long pushed = dfs(s, t, (long long)4e18)) flow += pushed;
        }
        return flow;
    }
};

bool check_wh(int n, const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t C) {
    uint32_t U = ((1u << n) - 1u) ^ C;
    if (U == 0) return true;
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
                    int v = __builtin_ctz(nbrs);
                    nbrs &= nbrs - 1;
                    d.add_edge(u, v, INF);
                }
            }
        } else {
            if (m[u] > 0) d.add_edge(u, T, m[u]);
        }
    }
    return need == 0 || d.max_flow(S, T) == need;
}

// Generate random cograph adjacency matrix (undirected) on [l, r)
void gen_cograph(int l, int r, vector<uint32_t>& adjU, mt19937_64& rng, bool force_join = false) {
    int sz = r - l;
    if (sz <= 1) return;
    int mid = l + 1 + (rng() % (sz - 1));
    bool is_join = force_join || (rng() & 1);
    gen_cograph(l, mid, adjU, rng, false);
    gen_cograph(mid, r, adjU, rng, false);
    if (is_join) {
        for (int u = l; u < mid; ++u)
            for (int v = mid; v < r; ++v) {
                adjU[u] |= (1u << v);
                adjU[v] |= (1u << u);
            }
    }
}

vector<uint32_t> all_qks(int n, const vector<uint32_t>& out, const vector<uint32_t>& adjU) {
    vector<uint32_t> qks;
    uint32_t all = (1u << n) - 1u;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t forbid, uint32_t cov1) {
        if (idx == n) {
            if (Q == 0) return;
            uint32_t cov2 = cov1;
            uint32_t tmp = cov1;
            while (tmp) {
                int u = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                cov2 |= out[u];
            }
            if (cov2 == all) qks.push_back(Q);
            return;
        }
        if (!(forbid & (1u << idx))) {
            dfs(idx + 1, Q | (1u << idx), forbid | adjU[idx] | (1u << idx), cov1 | out[idx] | (1u << idx));
        }
        dfs(idx + 1, Q, forbid, cov1);
    };
    dfs(0, 0, 0, 0);
    return qks;
}

int main() {
    mt19937_64 rng(999);
    int total = 0, non_okp = 0, wh_fail = 0, maxcov_fail = 0, plain_fail = 0;
    int plain_but_not_wh = 0;

    for (int it = 0; it < 4000; ++it) {
        int n = 5 + (it % 7); // 5..11
        vector<uint32_t> adjU(n, 0), out(n, 0);
        gen_cograph(0, n, adjU, rng, true); // force top-level join
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (adjU[u] & (1u << v)) {
                    int r = rng() % 10;
                    if (r < 4) out[u] |= (1u << v);
                    else if (r < 8) out[v] |= (1u << u);
                    else { out[u] |= (1u << v); out[v] |= (1u << u); } // 20% digons
                }
        vector<long long> m(n);
        static const long long W[5] = {1, 3, 10, 100, 1000};
        for (int u = 0; u < n; ++u) m[u] = W[rng() % 5];
        long long tot_m = accumulate(m.begin(), m.end(), 0LL);

        auto qks = all_qks(n, out, adjU);
        uint32_t all = (1u << n) - 1u;
        bool has_ok = false, has_wh = false, has_plain = false;
        long long best_cov = -1;
        vector<uint32_t> max_cov_qks;
        for (uint32_t Q : qks) {
            uint32_t cov = Q;
            uint32_t tmp = Q;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov |= out[u]; }
            if (cov == all) has_ok = true;
            long long cm = 0;
            for (int u = 0; u < n; ++u) if (cov & (1u << u)) cm += m[u];
            if (2 * cm >= tot_m) has_plain = true;
            bool wh = check_wh(n, adjU, m, cov);
            if (wh) has_wh = true;
            if (2 * cm >= tot_m && !wh) plain_but_not_wh++;
            if (cm > best_cov) { best_cov = cm; max_cov_qks = {cov}; }
            else if (cm == best_cov) max_cov_qks.push_back(cov);
        }
        total++;
        if (!has_ok) non_okp++;
        if (!has_wh) wh_fail++;
        if (!has_plain) plain_fail++;
        bool any_maxcov_wh = false;
        for (uint32_t cov : max_cov_qks) if (check_wh(n, adjU, m, cov)) any_maxcov_wh = true;
        if (!any_maxcov_wh) {
            maxcov_fail++;
            if (maxcov_fail <= 2) {
                cout << "  Sample maxcov_fail n=" << n << " m=[";
                for (int i = 0; i < n; ++i) cout << m[i] << (i+1<n?",":"");
                cout << "] best_cov=" << best_cov << "/" << tot_m << "\n";
            }
        }
    }
    cout << "[Cographs top-join n=5..11] total=" << total << " non_okp=" << non_okp
         << " wh_fail=" << wh_fail << " plain_fail=" << plain_fail
         << " maxcov_fail=" << maxcov_fail << " plain_but_not_wh_qks=" << plain_but_not_wh << "\n";
    return 0;
}
