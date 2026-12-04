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

void sa_break_bp1(mt19937_64 &rng) {
    cout << "=== Exp A: Targeted SA to break 1-step BP {a*,k*} on alpha(H)<=2 ===\n";
    int found_bp1_fail = 0;
    int maxcov_fails_seen = 0;
    int bp_cov_below_half = 0;

    for (int r = 0; r < 400; r++) {
        int n = 6 + (r % 8);
        Digraph H; H.n = n;
        H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
        vector<uint64_t> comp(n, 0);
        if (r % 2 == 0) {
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
                    if (rng() & 1) H.out_mask[i] |= (1ULL << j);
                    else H.out_mask[j] |= (1ULL << i);
                }
        for (int i = 0; i < n; i++) H.w[i] = 1 + rng() % 100;

        auto eval = [&](const Digraph &D) -> tuple<long long, long long, bool, long long> {
            uint64_t bestS = 0; long long bestC = -1, wV = 0;
            for (int i = 0; i < D.n; i++) wV += D.w[i];
            for (int i = 0; i < D.n; i++) {
                uint64_t S = (1ULL << i);
                uint64_t C = S | D.out_mask[i];
                long long cw = 0; for (int k = 0; k < D.n; k++) if ((C >> k) & 1) cw += D.w[k];
                if (cw > bestC) { bestC = cw; bestS = S; }
                for (int j = i + 1; j < D.n; j++) if (!((D.undir_mask[i] >> j) & 1)) {
                    uint64_t S2 = (1ULL << i) | (1ULL << j);
                    uint64_t C2 = S2 | D.out_mask[i] | D.out_mask[j];
                    long long cw2 = 0; for (int k = 0; k < D.n; k++) if ((C2 >> k) & 1) cw2 += D.w[k];
                    if (cw2 > bestC) { bestC = cw2; bestS = S2; }
                }
            }
            auto hr = check_hall(D, bestS);
            if (hr.ok) return {0, 0, true, 1000000};
            int a = best_in_clique(D, hr.A);
            int k = best_in_clique(D, hr.K);
            uint64_t S1 = (1ULL << a) | (1ULL << k);
            auto hr1 = check_hall(D, S1);
            return {hr.deficit, hr1.deficit, hr1.ok, 2 * hr1.cov - wV};
        };

        auto [d0, d1, ok1, m1] = eval(H);
        for (int step = 0; step < 300; step++) {
            if (d0 > 0) maxcov_fails_seen++;
            if (d0 > 0 && m1 < 0) bp_cov_below_half++;
            if (!ok1) {
                found_bp1_fail++;
                if (found_bp1_fail <= 3) {
                    long long wV = 0; for (auto x : H.w) wV += x;
                    cout << "  !!! FOUND 1-step BP FAIL! n=" << n << " wV=" << wV
                         << " def0=" << d0 << " def1=" << d1 << " 2*bp_cov-wV=" << m1 << "\n";
                    cout << "      w=[";
                    for (int i = 0; i < n; i++) cout << H.w[i] << (i+1<n?",":"");
                    cout << "]\n";
                    uint64_t bestS = 0; long long bestC = -1;
                    for (int i = 0; i < n; i++) {
                        uint64_t C = (1ULL << i) | H.out_mask[i];
                        long long cw = 0; for (int k = 0; k < n; k++) if ((C >> k) & 1) cw += H.w[k];
                        if (cw > bestC) { bestC = cw; bestS = (1ULL << i); }
                        for (int j = i + 1; j < n; j++) if (!((H.undir_mask[i] >> j) & 1)) {
                            uint64_t C2 = (1ULL << i) | (1ULL << j) | H.out_mask[i] | H.out_mask[j];
                            long long cw2 = 0; for (int k = 0; k < n; k++) if ((C2 >> k) & 1) cw2 += H.w[k];
                            if (cw2 > bestC) { bestC = cw2; bestS = (1ULL << i) | (1ULL << j); }
                        }
                    }
                    auto hr = check_hall(H, bestS);
                    int ak_pass = 0, ak_tot = 0;
                    for (int a = 0; a < n; a++) if ((hr.A >> a) & 1)
                        for (int k = 0; k < n; k++) if ((hr.K >> k) & 1) {
                            ak_tot++;
                            if (check_hall(H, (1ULL << a) | (1ULL << k)).ok) ak_pass++;
                        }
                    cout << "      A x K pairs passing WH-IS: " << ak_pass << "/" << ak_tot << "\n";
                }
                break;
            }
            Digraph H2 = H;
            if (rng() % 2 == 0) {
                int u = rng() % n, v = rng() % n;
                if (u != v && ((H2.undir_mask[u] >> v) & 1)) {
                    if ((H2.out_mask[u] >> v) & 1) {
                        H2.out_mask[u] &= ~(1ULL << v); H2.out_mask[v] |= (1ULL << u);
                    } else {
                        H2.out_mask[v] &= ~(1ULL << u); H2.out_mask[u] |= (1ULL << v);
                    }
                }
            } else {
                int u = rng() % n;
                int r2 = rng() % 3;
                if (r2 == 0) H2.w[u] = max(1LL, H2.w[u] + (long long)(rng() % 41) - 20);
                else if (r2 == 1) H2.w[u] = max(1LL, H2.w[u] * 2);
                else H2.w[u] = max(1LL, H2.w[u] / 2);
                if (H2.w[u] > 10000) H2.w[u] = 10000;
            }
            auto [nd0, nd1, nok1, nm1] = eval(H2);
            bool accept = false;
            if (nd1 > d1) accept = true;
            else if (nd1 == d1 && nd0 > 0 && d0 == 0) accept = true;
            else if (nd1 == d1 && nd0 > 0 && d0 > 0 && nm1 <= m1) accept = true;
            else if (nd1 == d1 && nd0 >= d0 && (rng() % 10 == 0)) accept = true;
            if (accept) { H = H2; d0 = nd0; d1 = nd1; ok1 = nok1; m1 = nm1; }
        }
    }
    cout << "SA finished: maxcov_fails_seen=" << maxcov_fails_seen
         << ", bp_cov_below_half=" << bp_cov_below_half
         << ", found_bp1_fail=" << found_bp1_fail << "\n";
}

void test_cograph_join_maxcov_qk(mt19937_64 &rng) {
    cout << "=== Exp B: Adversarial SA on Join Cograph global_max_cov_QK ===\n";
    int n = 7;
    Digraph H; H.n = n;
    H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0);
    H.w = {50, 50, 50, 1, 1, 75, 75};
    auto add_arc = [&](int u, int v) {
        H.out_mask[u] |= (1ULL << v);
        H.undir_mask[u] |= (1ULL << v);
        H.undir_mask[v] |= (1ULL << u);
    };
    add_arc(0,1); add_arc(1,2); add_arc(2,0);
    add_arc(3,4);
    add_arc(5,6);
    for (int u : {0,1,2,3}) { add_arc(5, u); add_arc(6, u); }
    add_arc(4, 5); add_arc(4, 6);

    uint64_t all = (1ULL << n) - 1;
    cout << "H_{7,B} QKs:\n";
    for (uint64_t S = 1; S < (1ULL << n); S++) {
        bool is = true;
        for (int i = 0; i < n; i++) if ((S >> i) & 1) if (H.undir_mask[i] & S) is = false;
        if (!is) continue;
        uint64_t C = S;
        for (int i = 0; i < n; i++) if ((S >> i) & 1) C |= H.out_mask[i];
        uint64_t R = C;
        for (int i = 0; i < n; i++) if ((C >> i) & 1) R |= H.out_mask[i];
        if (R == all) {
            auto hr = check_hall(H, S);
            cout << "  Q={";
            bool first = true;
            for (int i = 0; i < n; i++) if ((S >> i) & 1) { if (!first) cout << ","; cout << i; first = false; }
            cout << "} cov=" << hr.cov << " WH=" << hr.ok << "\n";
        }
    }

    int join_maxcov_wh_fails = 0;
    for (int r = 0; r < 200; r++) {
        int m = 6 + (r % 5);
        int s1 = 3 + rng() % (m - 3);
        Digraph D; D.n = m;
        D.out_mask.assign(m, 0); D.undir_mask.assign(m, 0); D.w.assign(m, 1);
        int c1 = 1 + rng() % (s1 - 1);
        auto add_rand_clique = [&](int l, int rr) {
            for (int i = l; i < rr; i++)
                for (int j = i + 1; j < rr; j++) {
                    D.undir_mask[i] |= (1ULL << j); D.undir_mask[j] |= (1ULL << i);
                    if (rng() & 1) D.out_mask[i] |= (1ULL << j); else D.out_mask[j] |= (1ULL << i);
                }
        };
        add_rand_clique(0, c1);
        add_rand_clique(c1, s1);
        add_rand_clique(s1, m);
        for (int i = 0; i < s1; i++)
            for (int j = s1; j < m; j++) {
                D.undir_mask[i] |= (1ULL << j); D.undir_mask[j] |= (1ULL << i);
                if (rng() & 1) D.out_mask[i] |= (1ULL << j); else D.out_mask[j] |= (1ULL << i);
            }
        for (int i = 0; i < m; i++) D.w[i] = (rng() % 3 == 0) ? 1 : (10 + rng() % 100);

        auto eval_join = [&](const Digraph &G) -> long long {
            uint64_t full = (1ULL << G.n) - 1;
            uint64_t bq = 0; long long bc = -1; int bs = -1;
            for (uint64_t S = 1; S < (1ULL << G.n); S++) {
                bool is = true;
                for (int i = 0; i < G.n; i++) if ((S >> i) & 1) if (G.undir_mask[i] & S) { is = false; break; }
                if (!is) continue;
                uint64_t C = S;
                for (int i = 0; i < G.n; i++) if ((S >> i) & 1) C |= G.out_mask[i];
                uint64_t R = C;
                for (int i = 0; i < G.n; i++) if ((C >> i) & 1) R |= G.out_mask[i];
                if (R == full) {
                    long long cw = 0; for (int i = 0; i < G.n; i++) if ((C >> i) & 1) cw += G.w[i];
                    int cs = __builtin_popcountll(C);
                    if (cw > bc || (cw == bc && cs > bs)) { bc = cw; bs = cs; bq = S; }
                }
            }
            return check_hall(G, bq).deficit;
        };

        long long cur_d = eval_join(D);
        for (int step = 0; step < 150; step++) {
            if (cur_d > 0) {
                join_maxcov_wh_fails++;
                if (join_maxcov_wh_fails <= 3) {
                    cout << "  FOUND join global_max_cov_QK WH-fail! m=" << m << " def=" << cur_d << "\n";
                }
                break;
            }
            Digraph D2 = D;
            if (rng() % 2 == 0) {
                int u = rng() % m, v = rng() % m;
                if (u != v && ((D2.undir_mask[u] >> v) & 1)) {
                    if ((D2.out_mask[u] >> v) & 1) { D2.out_mask[u] &= ~(1ULL << v); D2.out_mask[v] |= (1ULL << u); }
                    else { D2.out_mask[v] &= ~(1ULL << u); D2.out_mask[u] |= (1ULL << v); }
                }
            } else {
                int u = rng() % m;
                D2.w[u] = max(1LL, D2.w[u] + (long long)(rng() % 41) - 20);
            }
            long long nd = eval_join(D2);
            if (nd >= cur_d) { D = D2; cur_d = nd; }
        }
    }
    cout << "Join global_max_cov_QK WH-fails found: " << join_maxcov_wh_fails << "/200\n";
}

int main() {
    mt19937_64 rng(123456789ULL);
    sa_break_bp1(rng);
    test_cograph_join_maxcov_qk(rng);
    return 0;
}
