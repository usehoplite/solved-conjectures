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

long long w_of(const Digraph &H, uint64_t M) {
    long long s = 0; for (int i = 0; i < H.n; i++) if ((M >> i) & 1) s += H.w[i]; return s;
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

// Test 1: Inspect co-bipartite 4-cand failures + test maxcov over (A1 x K2) U (K1 x A2) U A1 U A2!
void test_cobip_clean_rule(mt19937_64 &rng) {
    cout << "=== 1. Co-bipartite clean rule test ===\n";
    int trials = 50000;
    int fail_best_xy_plus_nonadj = 0;
    int fail_maxcov_any_IS = 0;
    int fail_maxcov_among_A1A2_pairs = 0;
    for (int t = 0; t < trials; t++) {
        int n1 = 2 + rng() % 6;
        int n2 = 2 + rng() % 6;
        int n = n1 + n2;
        Digraph H; H.n = n;
        H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
        for (int i = 0; i < n1; i++)
            for (int j = i + 1; j < n1; j++) {
                H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
            }
        for (int i = n1; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
            }
        double p = uniform_real_distribution<double>(0.1, 1.0)(rng);
        for (int i = 0; i < n1; i++)
            for (int j = n1; j < n; j++)
                if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                    H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                    if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
                }
        for (int i = 0; i < n; i++) H.w[i] = (rng() % 3 == 0) ? 1 : (10 + rng() % 100);

        uint64_t K1 = (1ULL << n1) - 1;
        uint64_t K2 = ((1ULL << n) - 1) ^ K1;
        long long w1 = w_of(H, K1), w2 = w_of(H, K2);

        // Collect all ISs where at least one vertex is in A1 or A2
        uint64_t A1_mask = 0, A2_mask = 0;
        for (int i = 0; i < n1; i++) if (2 * w_of(H, ((1ULL << i) | H.out_mask[i]) & K1) >= w1) A1_mask |= (1ULL << i);
        for (int i = n1; i < n; i++) if (2 * w_of(H, ((1ULL << i) | H.out_mask[i]) & K2) >= w2) A2_mask |= (1ULL << i);

        uint64_t best_all = 0; long long bc_all = -1;
        uint64_t best_A = 0; long long bc_A = -1;
        for (int i = 0; i < n; i++) {
            uint64_t S = 1ULL << i;
            long long c = w_of(H, S | H.out_mask[i]);
            if (c > bc_all) { bc_all = c; best_all = S; }
            if ((S & (A1_mask | A2_mask)) && c > bc_A) { bc_A = c; best_A = S; }
            for (int j = i + 1; j < n; j++) if (!((H.undir_mask[i] >> j) & 1)) {
                uint64_t S2 = (1ULL << i) | (1ULL << j);
                long long c2 = w_of(H, S2 | H.out_mask[i] | H.out_mask[j]);
                if (c2 > bc_all) { bc_all = c2; best_all = S2; }
                if ((S2 & (A1_mask | A2_mask)) && c2 > bc_A) { bc_A = c2; best_A = S2; }
            }
        }
        if (!check_hall(H, best_all).ok) fail_maxcov_any_IS++;
        if (!check_hall(H, best_A).ok) fail_maxcov_among_A1A2_pairs++;

        // Also test: if best_all fails, take best_all U {b*}? No, test best_x/best_y maximizing m(N^+[v]) over A1/A2
        int bx = -1; long long bxw = -1;
        int by = -1; long long byw = -1;
        for (int i = 0; i < n1; i++) if ((A1_mask >> i) & 1) {
            long long c = w_of(H, (1ULL << i) | H.out_mask[i]);
            if (c > bxw) { bxw = c; bx = i; }
        }
        for (int i = n1; i < n; i++) if ((A2_mask >> i) & 1) {
            long long c = w_of(H, (1ULL << i) | H.out_mask[i]);
            if (c > byw) { byw = c; by = i; }
        }
        auto test_v = [&](int v) -> bool {
            auto hr = check_hall(H, 1ULL << v);
            if (hr.ok) return true;
            uint64_t non_adj = hr.A & ~H.undir_mask[v] & ~(1ULL << v);
            if (non_adj) {
                int b = best_in_clique(H, non_adj);
                if (check_hall(H, (1ULL << v) | (1ULL << b)).ok) return true;
            }
            return false;
        };
        if (!test_v(bx) && !test_v(by)) fail_best_xy_plus_nonadj++;
    }
    cout << "Trials: " << trials << "\n";
    cout << "  fail_maxcov_any_IS:           " << fail_maxcov_any_IS << "\n";
    cout << "  fail_maxcov_among_A1A2_pairs: " << fail_maxcov_among_A1A2_pairs << "\n";
    cout << "  fail_best_xy_plus_nonadj:     " << fail_best_xy_plus_nonadj << "\n";
}

// Test 2: Universal WH-IS SA attack on chi>=5 non-2-KP sparse/structured digraphs (n=10..13)
void test_chi5_whis_sa(mt19937_64 &rng) {
    cout << "\n=== 2. Targeted SA attack on Universal WH-IS (chi>=5, non-2-KP, n=10..13) ===\n";
    int min_pass_global = 1e9;
    for (int r = 0; r < 100; r++) {
        Digraph H;
        int n;
        if (r % 3 == 0) {
            // C5 bowtie C5 (n=10, chi=6, alpha=2)
            n = 10;
            H.n = n; H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
            for (int i = 0; i < 5; i++) {
                int j = (i + 1) % 5;
                H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                H.undir_mask[5+i] |= (1ULL << (5+j)); H.undir_mask[5+j] |= (1ULL << (5+i));
            }
            for (int i = 0; i < 5; i++)
                for (int j = 5; j < 10; j++) {
                    H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                }
        } else if (r % 3 == 1) {
            // K5 + sparse random attachment (n=11..13, chi>=5, alpha>=3)
            n = 11 + (r % 3);
            H.n = n; H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
            for (int i = 0; i < 5; i++)
                for (int j = i + 1; j < 5; j++) {
                    H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                }
            for (int i = 0; i < n; i++)
                for (int j = max(5, i + 1); j < n; j++)
                    if (rng() % 100 < 35) {
                        H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                    }
        } else {
            // 5-partite sparse (n=12, chi<=5, alpha>=3) + one K5
            n = 12;
            H.n = n; H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if ((i < 5 && j < 5) || (rng() % 100 < 45)) {
                        H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                    }
        }
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if ((H.undir_mask[i] >> j) & 1) {
                    if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
                }
        for (int i = 0; i < n; i++) H.w[i] = 1 + rng() % 50;

        auto count_pass = [&](const Digraph &D) -> int {
            int cnt = 0;
            function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t S, uint64_t forb) {
                if (idx == D.n) {
                    if (S && check_hall(D, S).ok) cnt++;
                    return;
                }
                dfs(idx + 1, S, forb);
                if (!((forb >> idx) & 1)) dfs(idx + 1, S | (1ULL << idx), forb | D.undir_mask[idx]);
            };
            dfs(0, 0, 0);
            return cnt;
        };

        int cur = count_pass(H);
        for (int step = 0; step < 80; step++) {
            if (cur == 0) {
                cout << "  !!! COUNTEREXAMPLE TO UNIVERSAL WH-IS FOUND! n=" << n << " r%3=" << (r%3) << "\n";
                return;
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
                H2.w[u] = max(1LL, H2.w[u] + (long long)(rng() % 31) - 15);
            }
            int np = count_pass(H2);
            if (np <= cur) { H = H2; cur = np; }
        }
        min_pass_global = min(min_pass_global, cur);
    }
    cout << "SA finished (100 restarts): min passing IS count = " << min_pass_global << "\n";
}

int main() {
    mt19937_64 rng(11223344ULL);
    test_cobip_clean_rule(rng);
    test_chi5_whis_sa(rng);
    return 0;
}
