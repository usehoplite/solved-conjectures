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

long long hall_deficit_sub(const Digraph &H, uint64_t sub, uint64_t S) {
    int n = H.n;
    uint64_t C = S;
    for (int i = 0; i < n; i++) if ((S >> i) & 1) C |= (H.out_mask[i] & sub);
    uint64_t U = sub & ~C;
    long long wU = 0;
    for (int i = 0; i < n; i++) if ((U >> i) & 1) wU += H.w[i];
    if (wU == 0) return 0;
    int src = n, snk = n + 1;
    Dinic dinic(n + 2);
    const long long INF = (1LL << 55);
    for (int u = 0; u < n; u++) {
        if ((U >> u) & 1) {
            dinic.add_edge(src, u, H.w[u]);
            uint64_t nbrs = H.undir_mask[u] & C;
            for (int c = 0; c < n; c++) if ((nbrs >> c) & 1) dinic.add_edge(u, c, INF);
        } else if ((C >> u) & 1) {
            dinic.add_edge(u, snk, H.w[u]);
        }
    }
    return wU - dinic.max_flow(src, snk);
}

long long cov_w(const Digraph &H, uint64_t S) {
    uint64_t C = S;
    for (int i = 0; i < H.n; i++) if ((S >> i) & 1) C |= H.out_mask[i];
    long long s = 0;
    for (int i = 0; i < H.n; i++) if ((C >> i) & 1) s += H.w[i];
    return s;
}

uint64_t N2(const Digraph &H, uint64_t sub, uint64_t S) {
    uint64_t C = S;
    for (int i = 0; i < H.n; i++) if ((S >> i) & 1) C |= (H.out_mask[i] & sub);
    uint64_t R = C;
    for (int i = 0; i < H.n; i++) if ((C >> i) & 1) R |= (H.out_mask[i] & sub);
    return R;
}

void enum_QKs(const Digraph &H, uint64_t sub, vector<uint64_t> &out) {
    vector<int> verts;
    for (int i = 0; i < H.n; i++) if ((sub >> i) & 1) verts.push_back(i);
    int k = verts.size();
    function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t S, uint64_t forb) {
        if (idx == k) {
            if (N2(H, sub, S) == sub) out.push_back(S);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, S, forb);
        if (!((forb >> v) & 1)) dfs(idx + 1, S | (1ULL << v), forb | H.undir_mask[v]);
    };
    dfs(0, 0, 0);
}

void sa_break_cograph_B2(mt19937_64 &rng) {
    cout << "=== Targeted SA on Cograph Case-B Subcase B2 ===\n";
    int b2_seen = 0, b2_broken = 0;
    for (int r = 0; r < 400; r++) {
        int n1 = 5 + (r % 4); // 5..8
        int n2 = 2 + (r % 3); // 2..4
        int n = n1 + n2;
        Digraph H; H.n = n;
        H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
        // D1 = disjoint union of 2 or 3 parts (including transitive/C3/etc)
        int parts = 2 + (r % 2);
        vector<int> cid(n1);
        for (int i = 0; i < n1; i++) cid[i] = (i < parts) ? i : (rng() % parts);
        for (int i = 0; i < n1; i++)
            for (int j = i + 1; j < n1; j++)
                if (cid[i] == cid[j]) {
                    H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                    if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
                }
        for (int i = n1; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
            }
        for (int i = 0; i < n1; i++)
            for (int j = n1; j < n; j++) {
                H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
            }
        for (int i = 0; i < n1; i++) H.w[i] = (rng() % 3 == 0) ? 1 : (30 + rng() % 80);
        for (int i = n1; i < n; i++) H.w[i] = 10 + rng() % 60;

        uint64_t all = (1ULL << n) - 1;
        uint64_t V1 = (1ULL << n1) - 1;

        auto eval = [&](const Digraph &D) -> tuple<long long, long long, bool> {
            long long w1 = 0, w2 = 0;
            for (int i = 0; i < n1; i++) w1 += D.w[i];
            for (int i = n1; i < n; i++) w2 += D.w[i];
            if (w1 <= w2) return {-1000000, -1000000, false};
            vector<uint64_t> qH, q1;
            enum_QKs(D, all, qH);
            long long max_cov = -1;
            for (uint64_t Q : qH) max_cov = max(max_cov, cov_w(D, Q));
            long long b2_margin = w1 - max_cov; // > 0 means Subcase B2!
            if (b2_margin <= 0) return {b2_margin, 0, false};
            enum_QKs(D, V1, q1);
            long long best_wh1_def = (1LL << 60);
            for (uint64_t Q1 : q1) {
                if (hall_deficit_sub(D, V1, Q1) != 0) continue;
                long long d = (N2(D, all, Q1) == all) ? hall_deficit_sub(D, all, Q1) : (w1 + w2);
                best_wh1_def = min(best_wh1_def, d);
            }
            return {b2_margin, best_wh1_def, best_wh1_def > 0};
        };

        auto [bm, wd, brk] = eval(H);
        for (int step = 0; step < 200; step++) {
            if (bm > 0) b2_seen++;
            if (brk) {
                b2_broken++;
                if (b2_broken <= 3) {
                    long long w1 = 0, w2 = 0;
                    for (int i = 0; i < n1; i++) w1 += H.w[i];
                    for (int i = n1; i < n; i++) w2 += H.w[i];
                    cout << "  !!! BROKE SUBCASE B2! n1=" << n1 << " n2=" << n2
                         << " w1=" << w1 << " w2=" << w2 << " b2_margin=" << bm
                         << " min_wh1_def=" << wd << "\n";
                    cout << "      w=[";
                    for (int i = 0; i < n; i++) cout << H.w[i] << (i+1<n?",":"");
                    cout << "]\n";
                }
                break;
            }
            Digraph H2 = H;
            if (rng() % 2 == 0) {
                int u = rng() % n, v = rng() % n;
                if (u != v && ((H2.undir_mask[u] >> v) & 1)) {
                    if ((H2.out_mask[u] >> v) & 1) { H2.out_mask[u] &= ~(1ULL << v); H2.out_mask[v] |= (1ULL << u); }
                    else { H2.out_mask[v] &= ~(1ULL << u); H2.out_mask[u] |= (1ULL << v); }
                }
            } else {
                int u = rng() % n;
                H2.w[u] = max(1LL, H2.w[u] + (long long)(rng() % 41) - 20);
            }
            auto [nbm, nwd, nbrk] = eval(H2);
            if (nbrk || (nbm > 0 && nwd > wd) || (bm <= 0 && nbm >= bm) || (nbm > 0 && nwd == wd && nbm >= bm)) {
                H = H2; bm = nbm; wd = nwd; brk = nbrk;
            }
        }
    }
    cout << "SA finished: b2_seen=" << b2_seen << ", b2_broken=" << b2_broken << "\n";
}

int main() {
    mt19937_64 rng(2026120401ULL);
    sa_break_cograph_B2(rng);
    return 0;
}
