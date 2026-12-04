#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in, und;
    vector<long long> w;
    long long wV;
    void init(int N) {
        n = N;
        out.assign(n, 0); in.assign(n, 0); und.assign(n, 0);
        w.assign(n, 1); wV = n;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v); in[v] |= (1ULL << u);
        und[u] |= (1ULL << v); und[v] |= (1ULL << u);
    }
    void recompute_wV() {
        wV = 0; for (int i = 0; i < n; i++) wV += w[i];
    }
    uint64_t cov_mask(uint64_t S) const {
        uint64_t C = S, tmp = S;
        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; C |= out[v]; }
        return C;
    }
    uint64_t dom2_mask(uint64_t S) const {
        uint64_t C = cov_mask(S), C2 = C, tmp = C & ~S;
        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; C2 |= out[v]; }
        return C2;
    }
    bool is_qk(uint64_t S) const {
        return dom2_mask(S) == ((1ULL << n) - 1);
    }
    long long weight(uint64_t mask) const {
        long long s = 0;
        while (mask) { int v = __builtin_ctzll(mask); mask &= mask - 1; s += w[v]; }
        return s;
    }
};

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int N;
    vector<vector<Edge>> g;
    vector<int> lvl, ptr;
    Dinic(int n) : N(n), g(n), lvl(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(lvl.begin(), lvl.end(), -1);
        queue<int> q; lvl[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) if (e.cap > 0 && lvl[e.to] < 0) { lvl[e.to] = lvl[u] + 1; q.push(e.to); }
        }
        return lvl[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (!pushed || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); cid++) {
            auto &e = g[u][cid];
            if (e.cap > 0 && lvl[e.to] == lvl[u] + 1) {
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
            while (long long pushed = dfs(s, t, (1LL << 60))) flow += pushed;
        }
        return flow;
    }
};

long long hall_deficit(const Digraph &H, uint64_t S) {
    uint64_t all = (1ULL << H.n) - 1;
    uint64_t C = H.cov_mask(S);
    uint64_t U = all & ~C;
    int s = H.n, t = H.n + 1;
    Dinic d(H.n + 2);
    long long wU = 0;
    const long long INF = (1LL << 55);
    for (int u = 0; u < H.n; u++) {
        if (U & (1ULL << u)) {
            d.add_edge(s, u, H.w[u]);
            wU += H.w[u];
            uint64_t nb = H.und[u] & C;
            while (nb) { int c = __builtin_ctzll(nb); nb &= nb - 1; d.add_edge(u, c, INF); }
        } else {
            d.add_edge(u, t, H.w[u]);
        }
    }
    return wU - d.max_flow(s, t);
}

struct CotreeNode {
    bool is_leaf, is_join;
    int v;
    vector<CotreeNode> ch;
    uint64_t mask;
};

CotreeNode build_cotree(vector<int> verts, bool must_join, mt19937_64 &rng) {
    CotreeNode node;
    node.mask = 0; for (int x : verts) node.mask |= (1ULL << x);
    if (verts.size() == 1) { node.is_leaf = true; node.is_join = false; node.v = verts[0]; return node; }
    node.is_leaf = false; node.is_join = must_join;
    int k = uniform_int_distribution<int>(2, min((int)verts.size(), 5))(rng);
    vector<vector<int>> parts(k);
    for (int i = 0; i < k; i++) parts[i].push_back(verts[i]);
    for (int i = k; i < (int)verts.size(); i++) parts[rng() % k].push_back(verts[i]);
    for (int i = 0; i < k; i++) node.ch.push_back(build_cotree(parts[i], !must_join, rng));
    return node;
}

void add_cotree_edges(const CotreeNode &node, Digraph &H, mt19937_64 &rng, double digon_p) {
    if (node.is_leaf) return;
    for (auto &c : node.ch) add_cotree_edges(c, H, rng, digon_p);
    if (node.is_join) {
        for (size_t i = 0; i < node.ch.size(); i++) {
            for (size_t j = i + 1; j < node.ch.size(); j++) {
                uint64_t m1 = node.ch[i].mask;
                while (m1) {
                    int u = __builtin_ctzll(m1); m1 &= m1 - 1;
                    uint64_t m2 = node.ch[j].mask;
                    while (m2) {
                        int v = __builtin_ctzll(m2); m2 &= m2 - 1;
                        double r = uniform_real_distribution<double>(0, 1)(rng);
                        if (r < digon_p) { H.add_arc(u, v); H.add_arc(v, u); }
                        else if (rng() & 1) H.add_arc(u, v);
                        else H.add_arc(v, u);
                    }
                }
            }
        }
    }
}

// Algo 3: Weighted Chvatal-Lovasz picking v maximizing m(v) / m(N^+[v]) (or minimizing m(N^+(v)) - m(v))
uint64_t algo_wcl(const Digraph &H, uint64_t alive, int mode) {
    if (alive == 0) return 0;
    int best_v = -1;
    double best_score = -1e100;
    uint64_t m = alive;
    while (m) {
        int v = __builtin_ctzll(m); m &= m - 1;
        long long w_out = H.weight((H.out[v] | (1ULL << v)) & alive);
        long long w_in = H.weight((H.in[v] | (1ULL << v)) & alive);
        double sc;
        if (mode == 0) sc = (double)H.w[v] / (double)w_out; // max m(v)/m(N^+[v])
        else if (mode == 1) sc = (double)(H.w[v] - (w_out - H.w[v])); // max m(v) - m(N^+(v))
        else if (mode == 2) sc = (double)w_in / (double)w_out; // max m(N^-[v])/m(N^+[v])
        else sc = (double)w_out; // max m(N^+[v])
        if (sc > best_score) { best_score = sc; best_v = v; }
    }
    uint64_t next_alive = alive & ~(H.out[best_v] | (1ULL << best_v));
    uint64_t Q = algo_wcl(H, next_alive, mode);
    if ((H.cov_mask(Q) & (1ULL << best_v)) == 0) Q |= (1ULL << best_v);
    return Q;
}

int main() {
    mt19937_64 rng(2026120496ULL);
    int trials = 30000;
    int plain_fail[4] = {0, 0, 0, 0};
    int wh_fail[4] = {0, 0, 0, 0};
    double worst_ratio[4] = {1.0, 1.0, 1.0, 1.0};

    for (int t = 0; t < trials; t++) {
        int n = 7 + (t % 9); // 7..15
        vector<int> verts(n); iota(verts.begin(), verts.end(), 0);
        CotreeNode root = build_cotree(verts, true, rng);
        Digraph H; H.init(n);
        add_cotree_edges(root, H, rng, (t % 3 == 0) ? 0.15 : 0.0);
        for (int i = 0; i < n; i++) {
            int r = t % 3;
            if (r == 0) H.w[i] = uniform_int_distribution<long long>(1, 100)(rng);
            else if (r == 1) H.w[i] = 1LL << uniform_int_distribution<int>(0, 10)(rng);
            else H.w[i] = uniform_int_distribution<long long>(1, 5)(rng);
        }
        if (t % 2 == 0 && !root.ch[0].is_leaf) {
            uint64_t m0 = root.ch[0].mask;
            while (m0) { int v = __builtin_ctzll(m0); m0 &= m0 - 1; H.w[v] *= 10; }
        }
        H.recompute_wV();
        uint64_t all = (1ULL << n) - 1;

        for (int mode = 0; mode < 4; mode++) {
            uint64_t Q = algo_wcl(H, all, mode);
            long long cov = H.weight(H.cov_mask(Q));
            double ratio = (double)cov / H.wV;
            worst_ratio[mode] = min(worst_ratio[mode], ratio);
            if (cov * 2 < H.wV) plain_fail[mode]++;
            if (hall_deficit(H, Q) > 0) wh_fail[mode]++;
        }
    }
    const char* names[4] = {"max m(v)/m(N^+[v])", "max m(v)-m(N^+(v))", "max m(N^-[v])/m(N^+[v])", "max m(N^+[v])"};
    for (int mode = 0; mode < 4; mode++) {
        cout << "[WCL " << names[mode] << "] plain_fail=" << plain_fail[mode]
             << " wh_fail=" << wh_fail[mode]
             << " worst_ratio=" << worst_ratio[mode] << "\n";
    }
    return 0;
}
