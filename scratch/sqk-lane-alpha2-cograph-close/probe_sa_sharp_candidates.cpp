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
    bool is_qk(uint64_t S) const { return dom2_mask(S) == ((1ULL << n) - 1); }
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

struct HallRes { long long deficit; uint64_t minA; };

HallRes check_hall_sub(const Digraph &H, uint64_t sub, uint64_t S) {
    uint64_t C = H.cov_mask(S) & sub;
    uint64_t U = sub & ~C;
    int s = H.n, t = H.n + 1;
    Dinic d(H.n + 2);
    long long wU = 0;
    const long long INF = (1LL << 55);
    for (int u = 0; u < H.n; u++) {
        if (!(sub & (1ULL << u))) continue;
        if (U & (1ULL << u)) {
            d.add_edge(s, u, H.w[u]);
            wU += H.w[u];
            uint64_t nb = H.und[u] & C;
            while (nb) { int c = __builtin_ctzll(nb); nb &= nb - 1; d.add_edge(u, c, INF); }
        } else {
            d.add_edge(u, t, H.w[u]);
        }
    }
    long long mf = d.max_flow(s, t);
    long long def = wU - mf;
    vector<bool> vis(H.n + 2, false);
    queue<int> q; vis[s] = true; q.push(s);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : d.g[u]) if (e.cap > 0 && !vis[e.to]) { vis[e.to] = true; q.push(e.to); }
    }
    uint64_t minA = 0;
    for (int u = 0; u < H.n; u++) if ((U & (1ULL << u)) && vis[u]) minA |= (1ULL << u);
    return {def, minA};
}

HallRes check_hall(const Digraph &H, uint64_t S) {
    return check_hall_sub(H, (1ULL << H.n) - 1, S);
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

void enum_is(const Digraph &H, int idx, uint64_t avail, uint64_t cur, vector<uint64_t> &res) {
    if (cur) res.push_back(cur);
    uint64_t m = avail >> idx;
    while (m) {
        int off = __builtin_ctzll(m);
        int v = idx + off;
        m &= m - 1;
        uint64_t next_avail = avail & ~(H.und[v] | (1ULL << v));
        enum_is(H, v + 1, next_avail, cur | (1ULL << v), res);
    }
}

int main() {
    mt19937_64 rng(2026120502ULL);
    // TEST 1: Cograph Join: Does Q* = argmax_{Q in U_i WH-IS(D_i)} (m(N^+[Q]), |N^+[Q]|)
    // ALWAYS pass Plain-WLQK>=1/2, is_qk, and WH-WLQK(H)?
    int trials = 15000;
    int f_cov = 0, f_qk = 0, f_wh = 0;
    int f_qk_wh = 0; // among Q in U_i (WH-IS(D_i) cap Q(H)), argmax cov fails WH-WLQK?
    for (int t = 0; t < trials; t++) {
        int n = 6 + (t % 8); // 6..13
        vector<int> verts(n); iota(verts.begin(), verts.end(), 0);
        CotreeNode root = build_cotree(verts, true, rng);
        Digraph H; H.init(n);
        add_cotree_edges(root, H, rng, (t % 4 == 0) ? 0.15 : 0.0);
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

        uint64_t bestQ = 0; pair<long long, int> bestKey = {-1, -1};
        uint64_t bestQK = 0; pair<long long, int> bestQKKey = {-1, -1};
        for (auto &ch : root.ch) {
            vector<uint64_t> ISs;
            enum_is(H, 0, ch.mask, 0, ISs);
            for (uint64_t Q : ISs) {
                if (check_hall_sub(H, ch.mask, Q).deficit > 0) continue;
                uint64_t C = H.cov_mask(Q);
                pair<long long, int> key = {H.weight(C), __builtin_popcountll(C)};
                if (key > bestKey) { bestKey = key; bestQ = Q; }
                if (H.is_qk(Q) && key > bestQKKey) { bestQKKey = key; bestQK = Q; }
            }
        }
        if (bestKey.first * 2 < H.wV) f_cov++;
        if (!H.is_qk(bestQ)) f_qk++;
        if (!H.is_qk(bestQ) || check_hall(H, bestQ).deficit > 0) f_wh++;
        if (bestQK == 0 || check_hall(H, bestQK).deficit > 0) f_qk_wh++;
    }
    cout << "[Cograph argmax WH-IS(D_i)] trials=" << trials
         << " f_cov=" << f_cov << " f_qk=" << f_qk << " f_wh=" << f_wh
         << " f_qk_wh=" << f_qk_wh << "\n";
    return 0;
}
