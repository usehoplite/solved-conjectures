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

// Part 1: Test if 1-step BP {a*, k*} can EVER fail on alpha<=2 using adversarial weights/orientations
void test_alpha2_bp_adversarial(mt19937_64 &rng) {
    cout << "=== Part 1: Adversarial search on alpha<=2 BP {a*,k*} ===\n";
    int bp1_fails = 0, bp_iter_fails = 0, bp_cycle = 0;
    int trials = 200000;
    for (int t = 0; t < trials; t++) {
        int n = 5 + (rng() % 8); // n = 5..12
        Digraph H; H.n = n;
        H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
        vector<uint64_t> comp(n, 0);
        // Focus heavily on C5 blowups, Petersen, and random maximal triangle-free
        int mode = t % 3;
        if (mode == 0) {
            vector<int> p(n);
            for (int i = 0; i < n; i++) p[i] = (i < 5) ? i : (rng() % 5);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    int d = abs(p[i] - p[j]);
                    if (d == 1 || d == 4) { comp[i] |= (1ULL << j); comp[j] |= (1ULL << i); }
                }
        } else if (mode == 1) {
            vector<pair<int,int>> e;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) e.push_back({i, j});
            shuffle(e.begin(), e.end(), rng);
            for (auto [u, v] : e) if ((comp[u] & comp[v]) == 0) {
                comp[u] |= (1ULL << v); comp[v] |= (1ULL << u);
            }
        } else {
            // Random bipartite complement
            int a = 2 + rng() % (n - 3);
            for (int i = 0; i < a; i++)
                for (int j = a; j < n; j++)
                    if (rng() % 3 != 0) { comp[i] |= (1ULL << j); comp[j] |= (1ULL << i); }
        }
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (!((comp[i] >> j) & 1)) {
                    H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                    if (rng() & 1) H.out_mask[i] |= (1ULL << j);
                    else H.out_mask[j] |= (1ULL << i);
                }
        // Extreme bimodal weights to trigger maxcov_IS failure frequently
        for (int i = 0; i < n; i++) {
            int r = rng() % 4;
            if (r == 0) H.w[i] = 1;
            else if (r == 1) H.w[i] = 10;
            else if (r == 2) H.w[i] = 100;
            else H.w[i] = 1000;
        }
        // Find maxcov IS
        uint64_t bestS = 0; long long bestC = -1;
        for (int i = 0; i < n; i++) {
            uint64_t S = (1ULL << i);
            uint64_t C = S | H.out_mask[i];
            long long cw = 0; for (int k = 0; k < n; k++) if ((C >> k) & 1) cw += H.w[k];
            if (cw > bestC) { bestC = cw; bestS = S; }
            for (int j = i + 1; j < n; j++) if (!((H.undir_mask[i] >> j) & 1)) {
                uint64_t S2 = (1ULL << i) | (1ULL << j);
                uint64_t C2 = S2 | H.out_mask[i] | H.out_mask[j];
                long long cw2 = 0; for (int k = 0; k < n; k++) if ((C2 >> k) & 1) cw2 += H.w[k];
                if (cw2 > bestC) { bestC = cw2; bestS = S2; }
            }
        }
        auto hr = check_hall(H, bestS);
        if (!hr.ok) {
            int a = best_in_clique(H, hr.A);
            int k = best_in_clique(H, hr.K);
            uint64_t S1 = (1ULL << a) | (1ULL << k);
            auto hr1 = check_hall(H, S1);
            if (!hr1.ok) {
                bp1_fails++;
                if (bp1_fails <= 3) {
                    cout << "  FOUND 1-step BP fail! n=" << n << " mode=" << mode
                         << " def0=" << hr.deficit << " def1=" << hr1.deficit << "\n";
                }
                // Try iterating BP
                set<uint64_t> seen;
                seen.insert(bestS);
                uint64_t cur = S1;
                bool ok = false;
                for (int step = 0; step < 30; step++) {
                    auto hc = check_hall(H, cur);
                    if (hc.ok) { ok = true; break; }
                    if (seen.count(cur)) { bp_cycle++; break; }
                    seen.insert(cur);
                    int a2 = best_in_clique(H, hc.A);
                    int k2 = best_in_clique(H, hc.K);
                    cur = (1ULL << a2) | (1ULL << k2);
                }
                if (!ok) bp_iter_fails++;
            }
        }
    }
    cout << "Trials: " << trials << ", bp1_fails=" << bp1_fails
         << ", bp_iter_fails=" << bp_iter_fails << ", bp_cycles=" << bp_cycle << "\n";
}

// Part 2: Check universal WH-IS on general chi>=5, alpha>=3 digraphs via SA minimizing min_S deficit(S)
void test_general_whis_sa(mt19937_64 &rng) {
    cout << "=== Part 2: SA attack on Universal WH-IS (general digraphs n=8..13) ===\n";
    int restarts = 120;
    int global_best_min_def = 0;
    int global_best_pass_cnt = 1e9;

    for (int r = 0; r < restarts; r++) {
        int n = 8 + (r % 5); // n = 8..12
        Digraph H; H.n = n;
        H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
        double p = 0.55 + 0.05 * (r % 6);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                    H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                    if (rng() & 1) H.out_mask[i] |= (1ULL << j);
                    else H.out_mask[j] |= (1ULL << i);
                }
        for (int i = 0; i < n; i++) H.w[i] = 1 + rng() % 50;

        auto eval = [&](const Digraph &D) -> pair<int, long long> {
            // Enumerate all maximal IS (or all IS)
            int pass_cnt = 0;
            long long min_def = (1LL << 60);
            function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t S, uint64_t forb) {
                if (idx == D.n) {
                    if (S == 0) return;
                    auto hr = check_hall(D, S);
                    if (hr.ok) { pass_cnt++; min_def = 0; }
                    else if (hr.deficit < min_def) min_def = hr.deficit;
                    return;
                }
                dfs(idx + 1, S, forb);
                if (!((forb >> idx) & 1)) dfs(idx + 1, S | (1ULL << idx), forb | D.undir_mask[idx]);
            };
            dfs(0, 0, 0);
            return {pass_cnt, min_def};
        };

        auto [cur_pass, cur_def] = eval(H);
        for (int step = 0; step < 80; step++) {
            if (cur_pass == 0) {
                cout << "  !!! COUNTEREXAMPLE TO UNIVERSAL WH-IS FOUND! n=" << n
                     << " min_def=" << cur_def << "\n";
                return;
            }
            Digraph H2 = H;
            int op = rng() % 3;
            if (op == 0) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((H2.undir_mask[u] >> v) & 1) {
                    // flip arc
                    if ((H2.out_mask[u] >> v) & 1) {
                        H2.out_mask[u] &= ~(1ULL << v); H2.out_mask[v] |= (1ULL << u);
                    } else {
                        H2.out_mask[v] &= ~(1ULL << u); H2.out_mask[u] |= (1ULL << v);
                    }
                } else {
                    H2.undir_mask[u] |= (1ULL << v); H2.undir_mask[v] |= (1ULL << u);
                    H2.out_mask[u] |= (1ULL << v);
                }
            } else if (op == 1) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((H2.undir_mask[u] >> v) & 1) {
                    H2.undir_mask[u] &= ~(1ULL << v); H2.undir_mask[v] &= ~(1ULL << u);
                    H2.out_mask[u] &= ~(1ULL << v); H2.out_mask[v] &= ~(1ULL << u);
                }
            } else {
                int u = rng() % n;
                H2.w[u] = max(1LL, H2.w[u] + (long long)(rng() % 41) - 20);
            }
            auto [np, nd] = eval(H2);
            if (np < cur_pass || (np == cur_pass && nd >= cur_def)) {
                H = H2; cur_pass = np; cur_def = nd;
            }
        }
        if (cur_pass < global_best_pass_cnt) global_best_pass_cnt = cur_pass;
        if (cur_def > global_best_min_def) global_best_min_def = cur_def;
    }
    cout << "SA finished (" << restarts << " restarts): min passing IS count=" << global_best_pass_cnt
         << ", max min_def=" << global_best_min_def << "\n";
}

int main() {
    mt19937_64 rng(998244353ULL);
    test_alpha2_bp_adversarial(rng);
    test_general_whis_sa(rng);
    return 0;
}
