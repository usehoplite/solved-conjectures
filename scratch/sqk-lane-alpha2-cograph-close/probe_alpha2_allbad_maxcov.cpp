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
    bool is_alpha2() const {
        for (int i = 0; i < n; i++) {
            uint64_t non_i = (~und[i]) & ((1ULL << n) - 1) & ~(1ULL << i);
            for (int j = i + 1; j < n; j++) {
                if (!(non_i & (1ULL << j))) continue;
                uint64_t non_ij = non_i & (~und[j]) & ~(1ULL << j);
                if (non_ij >> (j + 1)) return false;
            }
        }
        return true;
    }
    uint64_t cov_mask(uint64_t S) const {
        uint64_t C = S, tmp = S;
        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; C |= out[v]; }
        return C;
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

struct HallRes {
    long long deficit;
    uint64_t minA, maxA;
};

HallRes check_hall(const Digraph &H, uint64_t S) {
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
    vector<bool> rvis(H.n + 2, false);
    rvis[t] = true; q.push(t);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : d.g[u]) if (d.g[e.to][e.rev].cap > 0 && !rvis[e.to]) { rvis[e.to] = true; q.push(e.to); }
    }
    uint64_t maxA = 0;
    for (int u = 0; u < H.n; u++) if ((U & (1ULL << u)) && !rvis[u]) maxA |= (1ULL << u);
    return {def, minA, maxA};
}

Digraph gen_alpha2(int n, mt19937_64 &rng, int mode) {
    Digraph H; H.init(n);
    vector<uint64_t> comp(n, 0);
    if (mode == 0) {
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        double p = uniform_real_distribution<double>(0.2, 0.8)(rng);
        for (auto [u, v] : pairs) {
            if ((comp[u] & comp[v]) == 0 && uniform_real_distribution<double>(0, 1)(rng) < p) {
                comp[u] |= (1ULL << v); comp[v] |= (1ULL << u);
            }
        }
    } else if (mode == 1) {
        int a = n / 2;
        double p = uniform_real_distribution<double>(0.3, 0.9)(rng);
        for (int i = 0; i < a; i++) for (int j = a; j < n; j++)
            if (uniform_real_distribution<double>(0, 1)(rng) < p) { comp[i] |= (1ULL << j); comp[j] |= (1ULL << i); }
    } else {
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            int d = ((i % 5) - (j % 5) + 5) % 5;
            if (d == 1 || d == 4) { comp[i] |= (1ULL << j); comp[j] |= (1ULL << i); }
        }
    }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        if (comp[i] & (1ULL << j)) continue;
        if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i);
    }
    for (int i = 0; i < n; i++) H.w[i] = uniform_int_distribution<long long>(1, 30)(rng);
    H.recompute_wV();
    return H;
}

int main() {
    mt19937_64 rng(2026120498ULL);
    int allbad_seen = 0, allbad_maxcov_fail = 0, allbad_maxcov_is_singleton = 0;
    int size2_maxcov_fail = 0, size2_maxpair_fail = 0;
    bool printed_ab_fail = false, printed_s2_fail = false;

    for (int restart = 0; restart < 300; restart++) {
        int n = 7 + (restart % 7); // 7..13
        Digraph H = gen_alpha2(n, rng, restart % 3);

        auto eval = [&](const Digraph &D) -> tuple<long long, int, bool, long long, int> {
            int bad = 0;
            for (int s = 0; s < D.n; s++) {
                auto hr = check_hall(D, 1ULL << s);
                if (hr.deficit > 0 && (D.und[s] & hr.minA)) bad++;
            }
            uint64_t bestIS = 0, bestPair = 0;
            long long bestISCov = -1, bestPairCov = -1;
            for (int i = 0; i < D.n; i++) {
                long long c = D.weight(D.cov_mask(1ULL << i));
                if (c > bestISCov) { bestISCov = c; bestIS = (1ULL << i); }
                for (int j = i + 1; j < D.n; j++) {
                    if (!(D.und[i] & (1ULL << j))) {
                        uint64_t P = (1ULL << i) | (1ULL << j);
                        long long pc = D.weight(D.cov_mask(P));
                        if (pc > bestISCov) { bestISCov = pc; bestIS = P; }
                        if (pc > bestPairCov) { bestPairCov = pc; bestPair = P; }
                    }
                }
            }
            long long defIS = check_hall(D, bestIS).deficit;
            long long defPair = bestPair ? check_hall(D, bestPair).deficit : 0;
            int sz = __builtin_popcountll(bestIS);
            long long sc = bad * 10000LL + defIS * 500LL + defPair * 500LL;
            return {sc, bad, defIS > 0, defPair, sz};
        };

        auto [cur_sc, cur_bad, cur_f, cur_dp, cur_sz] = eval(H);
        for (int step = 0; step < 250; step++) {
            Digraph cand = H;
            int op = rng() % 3;
            if (op == 0) {
                int u = rng() % n, v = rng() % n;
                if (u != v && (cand.und[u] & (1ULL << v))) {
                    bool uv = cand.out[u] & (1ULL << v);
                    cand.out[u] &= ~(1ULL << v); cand.in[v] &= ~(1ULL << u);
                    cand.out[v] &= ~(1ULL << u); cand.in[u] &= ~(1ULL << v);
                    if (uv) cand.add_arc(v, u); else cand.add_arc(u, v);
                }
            } else if (op == 1) {
                int u = rng() % n;
                cand.w[u] = max(1LL, min(200LL, cand.w[u] + uniform_int_distribution<long long>(-10, 15)(rng)));
                cand.recompute_wV();
            } else {
                int u = rng() % n, v = rng() % n;
                if (u != v) {
                    if (cand.und[u] & (1ULL << v)) {
                        cand.out[u] &= ~(1ULL << v); cand.in[v] &= ~(1ULL << u);
                        cand.out[v] &= ~(1ULL << u); cand.in[u] &= ~(1ULL << v);
                        cand.und[u] &= ~(1ULL << v); cand.und[v] &= ~(1ULL << u);
                        if (!cand.is_alpha2()) continue;
                    } else {
                        cand.add_arc(u, v);
                    }
                }
            }
            auto [sc, bad, f, dp, sz] = eval(cand);
            if (bad == n) {
                allbad_seen++;
                if (sz == 1) allbad_maxcov_is_singleton++;
                if (f) {
                    allbad_maxcov_fail++;
                    if (!printed_ab_fail) {
                        printed_ab_fail = true;
                        cout << "FOUND ALL-BAD where maxcov_IS FAILS! n=" << n << " sz=" << sz << " dp=" << dp << "\n";
                    }
                }
            }
            if (sz == 2 && f) {
                size2_maxcov_fail++;
                if (!printed_s2_fail) {
                    printed_s2_fail = true;
                    cout << "FOUND size-2 maxcov_IS FAIL! n=" << n << " bad=" << bad << "\n";
                }
            }
            if (dp > 0) size2_maxpair_fail++;
            if (sc >= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < 0.08) {
                H = cand; cur_sc = sc;
            }
        }
    }
    cout << "[ALL-BAD MAXCOV SA] allbad_seen=" << allbad_seen
         << " allbad_maxcov_is_singleton=" << allbad_maxcov_is_singleton
         << " allbad_maxcov_fail=" << allbad_maxcov_fail
         << " size2_maxcov_fail=" << size2_maxcov_fail
         << " size2_maxpair_fail=" << size2_maxpair_fail << "\n";
    return 0;
}
