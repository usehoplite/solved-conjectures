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

struct HallResult { bool ok; uint32_t minA; };

HallResult check_hall(const Digraph &H, uint32_t S) {
    uint32_t all = (1u << H.n) - 1u;
    uint32_t C = H.closed_out(S);
    uint32_t U = all & ~C;
    if (U == 0) return {true, 0};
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
    if (flow == H.weight(U)) return {true, 0};
    auto reach = dinic.reachable(SRC);
    uint32_t minA = 0;
    for (int u = 0; u < H.n; ++u) if (((U >> u) & 1) && reach[u]) minA |= (1u << u);
    return {false, minA};
}

// Find ANY WH-WLQK of a small cograph by brute force (representing induction hypothesis!)
uint32_t find_wh_wlqk(const Digraph &H) {
    for (uint32_t Q = 1; Q < (1u << H.n); ++Q) {
        if (H.is_qk(Q) && check_hall(H, Q).ok) return Q;
    }
    return 0;
}

// Map mask in induced(A) back to H
uint32_t lift_mask(uint32_t A, uint32_t sub_m, int n) {
    uint32_t res = 0;
    int idx = 0;
    for (int u = 0; u < n; ++u) {
        if ((A >> u) & 1) {
            if ((sub_m >> idx) & 1) res |= (1u << u);
            idx++;
        }
    }
    return res;
}

// Test Candidate A on cograph H:
// Start from any QK (or empty set).
// Step: if S is not a QK of H, let Z = V \ N++[S], pick Q_Z = WH-WLQK(H[Z]), set S <- (S \ N_U(Q_Z)) U Q_Z.
// Else if S fails Hall, let A = minA, pick Q_A = WH-WLQK(H[A]), set S <- (S \ N_U(Q_A)) U Q_A.
// Check if this ALWAYS terminates and what max steps it takes!
int test_qk_hall_swap(const Digraph &H, uint32_t S0) {
    uint32_t all = (1u << H.n) - 1u;
    unordered_set<uint32_t> seen;
    uint32_t S = S0;
    int steps = 0;
    while (true) {
        if (seen.count(S)) return -1; // cycle!
        seen.insert(S);
        uint32_t C = H.closed_out(S);
        uint32_t C2 = H.closed_out(C);
        if (C2 != all) {
            uint32_t Z = all & ~C2;
            Digraph HZ = H.induced(Z);
            uint32_t qz = find_wh_wlqk(HZ);
            if (!qz) return -2;
            uint32_t QZ = lift_mask(Z, qz, H.n);
            S = (S & ~H.undir_nb(QZ)) | QZ;
            steps++;
            continue;
        }
        HallResult hr = check_hall(H, S);
        if (hr.ok) return steps;
        uint32_t A = hr.minA;
        Digraph HA = H.induced(A);
        uint32_t qa = find_wh_wlqk(HA);
        if (!qa) return -2;
        uint32_t QA = lift_mask(A, qa, H.n);
        S = (S & ~H.undir_nb(QA)) | QA;
        steps++;
        if (steps > 100) return -1;
    }
}

int main() {
    mt19937_64 rng(777);
    uniform_real_distribution<double> uni(0.0, 1.0);
    int n_tests = 5000;
    int cycles = 0, max_steps = 0;
    int z_repair_preserves_hall_fail = 0;
    int single_step_from_whis_ok = 0, whis_not_qk_cnt = 0;

    for (int t = 0; t < n_tests; ++t) {
        int n = 4 + (t % 7); // 4..10
        Digraph H(n);
        double pd = (t % 3 == 0) ? 0.2 : 0.0;
        function<void(int, int, bool)> build = [&](int l, int r, bool is_join) {
            int len = r - l;
            if (len <= 1) return;
            int m = l + 1 + (rng() % (len - 1));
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
        int st = test_qk_hall_swap(H, 0);
        if (st < 0) cycles++;
        else max_steps = max(max_steps, st);

        // Also test: if S is ANY WH-IS of H that is NOT a QK, and we do Z-repair S' = (S \ N_U(QZ)) U QZ,
        // does S' ALWAYS stay a WH-IS of H?!
        uint32_t all = (1u << n) - 1u;
        for (uint32_t S = 1; S < (1u << n); ++S) {
            if (!H.is_indep(S)) continue;
            uint32_t C = H.closed_out(S);
            uint32_t C2 = H.closed_out(C);
            if (C2 == all) continue;
            if (!check_hall(H, S).ok) continue;
            whis_not_qk_cnt++;
            uint32_t Z = all & ~C2;
            Digraph HZ = H.induced(Z);
            uint32_t qz = find_wh_wlqk(HZ);
            uint32_t QZ = lift_mask(Z, qz, n);
            uint32_t S2 = (S & ~H.undir_nb(QZ)) | QZ;
            if (!check_hall(H, S2).ok) z_repair_preserves_hall_fail++;
            else single_step_from_whis_ok++;
            break; // one per graph
        }
    }
    cout << "Cograph QK-Hall-Swap (5000 top-joins n=4..10): cycles=" << cycles << " max_steps=" << max_steps << "\n";
    cout << "Z-repair of non-QK WH-IS: tested=" << whis_not_qk_cnt
         << " still_WH=" << single_step_from_whis_ok
         << " broke_WH=" << z_repair_preserves_hall_fail << "\n";
    return 0;
}
