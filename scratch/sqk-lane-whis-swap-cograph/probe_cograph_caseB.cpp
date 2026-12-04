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

bool passes_hall(const Digraph &H, uint32_t S) {
    uint32_t all = (1u << H.n) - 1u;
    uint32_t C = H.closed_out(S);
    uint32_t U = all & ~C;
    if (U == 0) return true;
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
    return dinic.max_flow(SRC, SNK) == H.weight(U);
}

uint32_t lift_mask(uint32_t A, uint32_t sub_m, int n) {
    uint32_t res = 0; int idx = 0;
    for (int u = 0; u < n; ++u) if ((A >> u) & 1) { if ((sub_m >> idx) & 1) res |= (1u << u); idx++; }
    return res;
}

// Corrected Join-QK Lifting: pick Q in WH-WLQK(D_side) maximizing cov in H;
// if Z = V_other \ N^+_H(C_side) != 0, lift to max-cov WH-WLQK(H[Z])!
uint32_t best_lifted(const Digraph &H, uint32_t V_side, uint32_t V_other) {
    Digraph D = H.induced(V_side);
    uint32_t bestQ = 0; long long best_cov = -1;
    for (uint32_t q = 1; q < (1u << D.n); ++q) {
        if (!D.is_qk(q) || !passes_hall(D, q)) continue;
        uint32_t Q = lift_mask(V_side, q, H.n);
        long long cw = H.weight(H.closed_out(Q));
        if (cw > best_cov) { best_cov = cw; bestQ = Q; }
    }
    uint32_t C_side = H.closed_out(bestQ) & V_side;
    uint32_t Z = V_other & ~H.closed_out(C_side);
    if (Z == 0) return bestQ;
    Digraph HZ = H.induced(Z);
    uint32_t bestQZ = 0; long long best_cov2 = -1;
    for (uint32_t qz = 1; qz < (1u << HZ.n); ++qz) {
        if (!HZ.is_qk(qz) || !passes_hall(HZ, qz)) continue;
        uint32_t QZ = lift_mask(Z, qz, H.n);
        long long cw = H.weight(H.closed_out(QZ));
        if (cw > best_cov2) { best_cov2 = cw; bestQZ = QZ; }
    }
    return bestQZ;
}

int main() {
    mt19937_64 rng(2026);
    uniform_real_distribution<double> uni(0.0, 1.0);
    int total = 20000;
    int qk_err = 0, heavy_fail = 0, both_fail = 0;
    int maxcov_plain_fail = 0; // does max-cov QK EVER fail Plain WLQK >= 1/2?

    for (int t = 0; t < total; ++t) {
        int n = 4 + (t % 7); // 4..10
        int mid = 1 + (rng() % (n - 1));
        Digraph H(n);
        double pd = (t % 3 == 0) ? 0.2 : 0.0;
        function<void(int, int, bool)> build = [&](int l, int r, bool is_join) {
            int len = r - l; if (len <= 1) return;
            int m = (l == 0 && r == n) ? mid : (l + 1 + (rng() % (len - 1)));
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
        uint32_t V1 = (1u << mid) - 1u;
        uint32_t V2 = ((1u << n) - 1u) & ~V1;
        uint32_t Q1s = best_lifted(H, V1, V2);
        uint32_t Q2s = best_lifted(H, V2, V1);
        if (!H.is_qk(Q1s) || !H.is_qk(Q2s)) qk_err++;
        bool p1 = passes_hall(H, Q1s);
        bool p2 = passes_hall(H, Q2s);
        if (!p1 && !p2) both_fail++;
        if (H.weight(V1) >= H.weight(V2)) { if (!p1) heavy_fail++; }
        else { if (!p2) heavy_fail++; }

        long long best_qk_cov = -1, tot_w = H.weight((1u << n) - 1u);
        for (uint32_t Q = 1; Q < (1u << n); ++Q) {
            if (H.is_qk(Q)) best_qk_cov = max(best_qk_cov, H.weight(H.closed_out(Q)));
        }
        if (2 * best_qk_cov < tot_w) maxcov_plain_fail++;
    }
    cout << "Tested " << total << " top-join cographs:\n";
    cout << "  Corrected Join-QK Lifting QK errors: " << qk_err << "\n";
    cout << "  Heavy-side best-lifted fails WH-WLQK: " << heavy_fail << "/" << total << "\n";
    cout << "  BOTH best-lifted fail WH-WLQK: " << both_fail << "/" << total << "\n";
    cout << "  Max-cov QK fails Plain WLQK >= 1/2: " << maxcov_plain_fail << "/" << total << "\n";
    return 0;
}
