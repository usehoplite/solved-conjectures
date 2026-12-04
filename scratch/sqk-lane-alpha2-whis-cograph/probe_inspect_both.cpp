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
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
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

long long cov_w(const Digraph &H, uint64_t S) {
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

// 1. Test Hall-Violator Swap on alpha(H) <= 2 (can it EVER cycle?)
void test_alpha2_swap_cycles(mt19937_64 &rng) {
    cout << "=== 1. Test Hall-Violator Swap on alpha(H)<=2 ===\n";
    int cycles = 0, max_steps = 0, tested = 50000;
    for (int t = 0; t < tested; t++) {
        int n = 5 + (rng() % 8);
        Digraph H; H.n = n;
        H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
        vector<uint64_t> comp(n, 0);
        if (t % 2 == 0) {
            vector<int> p(n);
            for (int i = 0; i < n; i++) p[i] = (i < 5) ? i : (rng() % 5);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    int d = abs(p[i] - p[j]);
                    if (d == 1 || d == 4) { comp[i] |= (1ULL << j); comp[j] |= (1ULL << i); }
                }
        } else {
            vector<pair<int,int>> e;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) e.push_back({i, j});
            shuffle(e.begin(), e.end(), rng);
            for (auto [u, v] : e) if ((comp[u] & comp[v]) == 0) {
                comp[u] |= (1ULL << v); comp[v] |= (1ULL << u);
            }
        }
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (!((comp[i] >> j) & 1)) {
                    H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                    if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
                }
        for (int i = 0; i < n; i++) H.w[i] = 1 + rng() % 50;

        // Start from every singleton or maxcov IS
        uint64_t cur = 1ULL << (rng() % n);
        set<uint64_t> seen;
        int steps = 0;
        while (true) {
            auto hr = check_hall(H, cur);
            if (hr.ok) break;
            if (seen.count(cur)) {
                cycles++;
                if (cycles <= 3) {
                    cout << "  FOUND alpha<=2 Hall-Violator Swap CYCLE! n=" << n
                         << " steps=" << steps << " |cur|=" << __builtin_popcountll(cur) << "\n";
                }
                break;
            }
            seen.insert(cur);
            int a = best_in_clique(H, hr.A);
            // Standard Hall-Violator Swap: {a} U (cur \ N_U(a))
            uint64_t nxt = (1ULL << a) | (cur & ~H.undir_mask[a] & ~(1ULL << a));
            cur = nxt;
            steps++;
            if (steps > 50) { cycles++; break; }
        }
        max_steps = max(max_steps, steps);
    }
    cout << "Tested: " << tested << ", cycles=" << cycles << ", max_steps=" << max_steps << "\n";
}

// 2. Test explicit realization of our asymptotic obstruction to 1-step global-best pair in (A,K)
void test_global_pair_obstruction(mt19937_64 &rng) {
    cout << "\n=== 2. Test explicit obstruction to 1-step global-best pair in (A,K) ===\n";
    // A = T_nA (w=10), K = T_nK (w=10), R = T_nR (w=wR), s (w=1)
    // s -> K u R, A -> s
    // Every r in R beats pA of A and pK of K randomly
    int nA = 15, nK = 15, nR = 13;
    int n = nA + nK + nR + 1;
    int s = n - 1;
    int found = 0;
    for (int trial = 0; trial < 200; trial++) {
        Digraph H; H.n = n;
        H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 10);
        for (int i = nA + nK; i < nA + nK + nR; i++) H.w[i] = 10; // wA=150, wK=150, wR=130, wV=431
        H.w[s] = 1;
        auto add = [&](int u, int v) {
            H.out_mask[u] |= (1ULL << v);
            H.undir_mask[u] |= (1ULL << v);
            H.undir_mask[v] |= (1ULL << u);
        };
        for (int i = 0; i < nA; i++) for (int d = 1; d <= nA/2; d++) add(i, (i+d)%nA);
        for (int i = 0; i < nK; i++) for (int d = 1; d <= nK/2; d++) add(nA+i, nA+(i+d)%nK);
        for (int i = 0; i < nR; i++) for (int d = 1; d <= nR/2; d++) add(nA+nK+i, nA+nK+(i+d)%nR);
        for (int k = nA; k < nA + nK + nR; k++) add(s, k);
        for (int a = 0; a < nA; a++) add(a, s);
        // Each r in R beats 11 of 15 in A (110) and 10 of 15 in K (100) => cov(r) = 110+100+70 = 280 <= 281 = cov(s)!
        for (int r = 0; r < nR; r++) {
            int rv = nA + nK + r;
            vector<int> pa(nA), pk(nK);
            iota(pa.begin(), pa.end(), 0); iota(pk.begin(), pk.end(), 0);
            shuffle(pa.begin(), pa.end(), rng); shuffle(pk.begin(), pk.end(), rng);
            for (int i = 0; i < nA; i++) { if (i < 11) add(rv, pa[i]); else add(pa[i], rv); }
            for (int i = 0; i < nK; i++) { if (i < 10) add(rv, nA + pk[i]); else add(nA + pk[i], rv); }
        }
        // Check maxcov IS
        uint64_t bestS = 0; long long bestC = -1;
        for (int i = 0; i < n; i++) {
            long long c = cov_w(H, 1ULL << i);
            if (c > bestC) { bestC = c; bestS = (1ULL << i); }
            for (int j = i + 1; j < n; j++) if (!((H.undir_mask[i] >> j) & 1)) {
                long long c2 = cov_w(H, (1ULL << i) | (1ULL << j));
                if (c2 > bestC) { bestC = c2; bestS = (1ULL << i) | (1ULL << j); }
            }
        }
        auto hr = check_hall(H, bestS);
        if (!hr.ok) {
            uint64_t bestAK = 0; long long bAK = -1;
            for (int a = 0; a < n; a++) if ((hr.A >> a) & 1)
                for (int k = 0; k < n; k++) if ((hr.K >> k) & 1) {
                    long long c = cov_w(H, (1ULL << a) | (1ULL << k));
                    if (c > bAK) { bAK = c; bestAK = (1ULL << a) | (1ULL << k); }
                }
            auto hrAK = check_hall(H, bestAK);
            if (!hrAK.ok) {
                found++;
                long long wV = 0; for (auto x : H.w) wV += x;
                cout << "  !!! FOUND explicit obstruction to 1-step global-best pair in (A,K)!\n";
                cout << "      n=" << n << " wV=" << wV << " bestS_cov=" << bestC
                     << " bestAK_cov=" << bAK << " def_AK=" << hrAK.deficit << "\n";
                // Check if any r in R passes WH-IS!
                int r_pass = 0;
                for (int r = nA + nK; r < nA + nK + nR; r++)
                    if (check_hall(H, 1ULL << r).ok) r_pass++;
                cout << "      r in R passing WH-IS: " << r_pass << "/" << nR << "\n";
                break;
            }
        }
    }
    if (!found) cout << "  Not found in 200 random trials (bestAK_cov was >= wV/2 due to max over 225 pairs).\n";
}

int main() {
    mt19937_64 rng(42424242ULL);
    test_alpha2_swap_cycles(rng);
    test_global_pair_obstruction(rng);
    return 0;
}
