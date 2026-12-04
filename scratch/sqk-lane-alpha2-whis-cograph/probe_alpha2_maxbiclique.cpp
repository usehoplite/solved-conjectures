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

struct HallResult {
    bool ok;
    long long deficit;
    uint64_t A, K, C, U;
    long long cov;
};

HallResult check_hall(const Digraph &H, uint64_t S) {
    int n = H.n;
    uint64_t C = S;
    for (int i = 0; i < n; i++) if ((S >> i) & 1) C |= H.out_mask[i];
    uint64_t all = (1ULL << n) - 1;
    uint64_t U = all & ~C;
    long long cov = 0, wU = 0;
    for (int i = 0; i < n; i++) {
        if ((C >> i) & 1) cov += H.w[i];
        else wU += H.w[i];
    }
    if (wU == 0) return {true, 0, 0, 0, C, U, cov};
    int src = n, snk = n + 1;
    Dinic dinic(n + 2);
    const long long INF = (1LL << 55);
    for (int u = 0; u < n; u++) {
        if ((U >> u) & 1) {
            dinic.add_edge(src, u, H.w[u]);
            uint64_t nbrs = H.undir_mask[u] & C;
            for (int c = 0; c < n; c++) if ((nbrs >> c) & 1) dinic.add_edge(u, c, INF);
        } else {
            dinic.add_edge(u, snk, H.w[u]);
        }
    }
    long long flow = dinic.max_flow(src, snk);
    if (flow == wU) return {true, 0, 0, 0, C, U, cov};
    vector<int> vis(n + 2, 0);
    queue<int> q;
    vis[src] = 1; q.push(src);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : dinic.g[u]) {
            if (e.cap > 0 && !vis[e.to]) { vis[e.to] = 1; q.push(e.to); }
        }
    }
    uint64_t A = 0, NU_A_C = 0;
    for (int u = 0; u < n; u++) if (((U >> u) & 1) && vis[u]) {
        A |= (1ULL << u);
        NU_A_C |= (H.undir_mask[u] & C);
    }
    return {false, wU - flow, A, C & ~NU_A_C, C, U, cov};
}

long long cov_weight(const Digraph &H, uint64_t S) {
    uint64_t C = S;
    for (int i = 0; i < H.n; i++) if ((S >> i) & 1) C |= H.out_mask[i];
    long long s = 0;
    for (int i = 0; i < H.n; i++) if ((C >> i) & 1) s += H.w[i];
    return s;
}

int best_in_clique(const Digraph &H, uint64_t M) {
    int best = -1; long long best_w = -1;
    for (int i = 0; i < H.n; i++) if ((M >> i) & 1) {
        uint64_t cov = (1ULL << i) | (H.out_mask[i] & M);
        long long cw = 0;
        for (int j = 0; j < H.n; j++) if ((cov >> j) & 1) cw += H.w[j];
        if (cw > best_w) { best_w = cw; best = i; }
    }
    return best;
}

uint64_t best_global_pair(const Digraph &H, uint64_t A, uint64_t K) {
    uint64_t best = 0; long long bw = -1;
    for (int a = 0; a < H.n; a++) if ((A >> a) & 1)
        for (int k = 0; k < H.n; k++) if ((K >> k) & 1) {
            uint64_t p = (1ULL << a) | (1ULL << k);
            long long cw = cov_weight(H, p);
            if (cw > bw) { bw = cw; best = p; }
        }
    return best;
}

void test_handcrafted_local_bp_ce() {
    cout << "=== 1. Verify hand-crafted counterexample to local {a*,k*} ===\n";
    // A = T_9 (0..8), K = T_13 (9..21), s = 22, r = 23 (n = 24)
    int nA = 9, nK = 13;
    int n = nA + nK + 2;
    int s = nA + nK, r = nA + nK + 1;
    Digraph H; H.n = n;
    H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 10);
    H.w[s] = 1; H.w[r] = 70;
    auto add = [&](int u, int v) {
        H.out_mask[u] |= (1ULL << v);
        H.undir_mask[u] |= (1ULL << v);
        H.undir_mask[v] |= (1ULL << u);
    };
    // Regular tournament on A (0..8): i -> (i+d)%9 for d=1..4
    for (int i = 0; i < nA; i++)
        for (int d = 1; d <= 4; d++) add(i, (i + d) % nA);
    // Regular tournament on K (9..21): i -> 9+(i-9+d)%13 for d=1..6
    for (int i = 0; i < nK; i++)
        for (int d = 1; d <= 6; d++) add(nA + i, nA + (i + d) % nK);
    // s -> K, s -> r, A -> s
    for (int k = nA; k < nA + nK; k++) add(s, k);
    add(s, r);
    for (int a = 0; a < nA; a++) add(a, s);
    // r beats 0..4 in A (incl a*=0) and 9..13 in K (incl k*=9), loses to rest
    for (int a = 0; a < nA; a++) { if (a < 5) add(r, a); else add(a, r); }
    for (int k = 0; k < nK; k++) { if (k < 5) add(r, nA + k); else add(nA + k, r); }

    // Find maxcov IS
    uint64_t bestS = 0; long long bestC = -1;
    for (int i = 0; i < n; i++) {
        long long c = cov_weight(H, 1ULL << i);
        if (c > bestC) { bestC = c; bestS = (1ULL << i); }
        for (int j = i + 1; j < n; j++) if (!((H.undir_mask[i] >> j) & 1)) {
            long long c2 = cov_weight(H, (1ULL << i) | (1ULL << j));
            if (c2 > bestC) { bestC = c2; bestS = (1ULL << i) | (1ULL << j); }
        }
    }
    auto hr = check_hall(H, bestS);
    int a_star = best_in_clique(H, hr.A);
    int k_star = best_in_clique(H, hr.K);
    uint64_t S_local = (1ULL << a_star) | (1ULL << k_star);
    auto hr_local = check_hall(H, S_local);
    uint64_t S_glob = best_global_pair(H, hr.A, hr.K);
    auto hr_glob = check_hall(H, S_glob);
    long long wV = 0; for (auto x : H.w) wV += x;
    cout << "n=" << n << " wV=" << wV << " bestS_cov=" << bestC << " bestS_ok=" << hr.ok
         << " def0=" << hr.deficit << "\n";
    cout << "local {a*,k*}={" << a_star << "," << k_star << "} cov=" << hr_local.cov
         << " ok=" << hr_local.ok << " def=" << hr_local.deficit << "\n";
    cout << "global-best pair in A x K cov=" << hr_glob.cov
         << " ok=" << hr_glob.ok << " def=" << hr_glob.deficit << "\n";
}

void test_global_pair_sa(mt19937_64 &rng) {
    cout << "\n=== 2. Targeted SA to break global-best pair in (A,K) on alpha(H)<=2 ===\n";
    int glob1_fails = 0, glob_iter_fails = 0, maxcov_fails = 0;
    for (int r = 0; r < 500; r++) {
        int n = 7 + (r % 8);
        Digraph H; H.n = n;
        H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
        vector<uint64_t> comp(n, 0);
        if (r % 3 == 0) {
            // C5 blowup
            vector<int> p(n);
            for (int i = 0; i < n; i++) p[i] = (i < 5) ? i : (rng() % 5);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    int d = abs(p[i] - p[j]);
                    if (d == 1 || d == 4) { comp[i] |= (1ULL << j); comp[j] |= (1ULL << i); }
                }
        } else if (r % 3 == 1) {
            // Random maximal triangle-free
            vector<pair<int,int>> e;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) e.push_back({i, j});
            shuffle(e.begin(), e.end(), rng);
            for (auto [u, v] : e) if ((comp[u] & comp[v]) == 0) {
                comp[u] |= (1ULL << v); comp[v] |= (1ULL << u);
            }
        } else {
            // 2-clique + R (join of R with A u K)
            int nA = 2 + rng() % (n - 4);
            int nK = 2 + rng() % (n - nA - 1);
            for (int i = 0; i < nA; i++)
                for (int j = nA; j < nA + nK; j++) {
                    comp[i] |= (1ULL << j); comp[j] |= (1ULL << i);
                }
        }
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (!((comp[i] >> j) & 1)) {
                    H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                    if (rng() & 1) H.out_mask[i] |= (1ULL << j);
                    else H.out_mask[j] |= (1ULL << i);
                }
        for (int i = 0; i < n; i++) H.w[i] = 1 + rng() % 100;

        auto eval = [&](const Digraph &D) -> pair<long long, long long> {
            uint64_t bestS = 0; long long bestC = -1;
            for (int i = 0; i < D.n; i++) {
                long long c = cov_weight(D, 1ULL << i);
                if (c > bestC) { bestC = c; bestS = (1ULL << i); }
                for (int j = i + 1; j < D.n; j++) if (!((D.undir_mask[i] >> j) & 1)) {
                    long long c2 = cov_weight(D, (1ULL << i) | (1ULL << j));
                    if (c2 > bestC) { bestC = c2; bestS = (1ULL << i) | (1ULL << j); }
                }
            }
            auto hr = check_hall(D, bestS);
            if (hr.ok) return {0, 0};
            uint64_t Sg = best_global_pair(D, hr.A, hr.K);
            auto hrg = check_hall(D, Sg);
            return {hr.deficit, hrg.deficit};
        };

        auto [d0, d1] = eval(H);
        for (int step = 0; step < 250; step++) {
            if (d0 > 0) maxcov_fails++;
            if (d1 > 0) {
                glob1_fails++;
                if (glob1_fails <= 3) {
                    cout << "  !!! FOUND global-best-pair(A,K) 1-step FAIL! n=" << n
                         << " r%3=" << (r%3) << " def0=" << d0 << " def1=" << d1 << "\n";
                }
                // Try iterating global-best-pair
                uint64_t bestS = 0; long long bestC = -1;
                for (int i = 0; i < n; i++) {
                    long long c = cov_weight(H, 1ULL << i);
                    if (c > bestC) { bestC = c; bestS = (1ULL << i); }
                    for (int j = i + 1; j < n; j++) if (!((H.undir_mask[i] >> j) & 1)) {
                        long long c2 = cov_weight(H, (1ULL << i) | (1ULL << j));
                        if (c2 > bestC) { bestC = c2; bestS = (1ULL << i) | (1ULL << j); }
                    }
                }
                uint64_t cur = bestS;
                bool ok = false;
                for (int it = 0; it < 20; it++) {
                    auto hc = check_hall(H, cur);
                    if (hc.ok) { ok = true; break; }
                    if (hc.A == 0 || hc.K == 0) break;
                    cur = best_global_pair(H, hc.A, hc.K);
                }
                if (!ok) glob_iter_fails++;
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
            auto [nd0, nd1] = eval(H2);
            if (nd1 > d1 || (nd1 == d1 && nd0 >= d0)) { H = H2; d0 = nd0; d1 = nd1; }
        }
    }
    cout << "SA finished: maxcov_fails=" << maxcov_fails
         << ", glob1_fails=" << glob1_fails
         << ", glob_iter_fails=" << glob_iter_fails << "\n";
}

int main() {
    mt19937_64 rng(7777777ULL);
    test_handcrafted_local_bp_ce();
    test_global_pair_sa(rng);
    return 0;
}
