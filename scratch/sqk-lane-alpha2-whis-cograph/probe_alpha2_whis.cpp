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
    uint64_t A;
    uint64_t K;
    uint64_t C;
    uint64_t U;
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
            if (e.cap > 0 && !vis[e.to]) {
                vis[e.to] = 1; q.push(e.to);
            }
        }
    }
    uint64_t A = 0, NU_A_C = 0;
    for (int u = 0; u < n; u++) {
        if (((U >> u) & 1) && vis[u]) {
            A |= (1ULL << u);
            NU_A_C |= (H.undir_mask[u] & C);
        }
    }
    uint64_t K = C & ~NU_A_C;
    return {false, wU - flow, A, K, C, U, cov};
}

bool is_clique(const Digraph &H, uint64_t M) {
    for (int i = 0; i < H.n; i++) if ((M >> i) & 1) {
        if ((H.undir_mask[i] & (M & ~(1ULL << i))) != (M & ~(1ULL << i))) return false;
    }
    return true;
}

Digraph gen_alpha2(int n, mt19937_64 &rng, int mode) {
    Digraph H;
    H.n = n;
    H.out_mask.assign(n, 0);
    H.undir_mask.assign(n, 0);
    H.w.assign(n, 1);

    vector<uint64_t> comp(n, 0);
    if (mode == 0) {
        vector<pair<int,int>> edges;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) edges.push_back({i, j});
        shuffle(edges.begin(), edges.end(), rng);
        double p = uniform_real_distribution<double>(0.2, 1.0)(rng);
        for (auto [u, v] : edges) {
            if ((comp[u] & comp[v]) == 0 && uniform_real_distribution<double>(0, 1)(rng) < p) {
                comp[u] |= (1ULL << v);
                comp[v] |= (1ULL << u);
            }
        }
    } else if (mode == 1) {
        vector<int> part(n);
        for (int i = 0; i < n; i++) part[i] = rng() % 5;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int d = abs(part[i] - part[j]);
                if (d == 1 || d == 4) {
                    if (rng() % 10 < 9) {
                        comp[i] |= (1ULL << j);
                        comp[j] |= (1ULL << i);
                    }
                }
            }
    } else if (mode == 2) {
        int a = 1 + rng() % (n - 1);
        double p = uniform_real_distribution<double>(0.3, 1.0)(rng);
        for (int i = 0; i < a; i++)
            for (int j = a; j < n; j++)
                if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                    comp[i] |= (1ULL << j);
                    comp[j] |= (1ULL << i);
                }
    } else {
        static const int pet_edges[15][2] = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {5,7},{7,9},{9,6},{6,8},{8,5},
            {0,5},{1,6},{2,7},{3,8},{4,9}
        };
        int pet_adj[10][10] = {};
        for (auto &e : pet_edges) pet_adj[e[0]][e[1]] = pet_adj[e[1]][e[0]] = 1;
        vector<int> part(n);
        for (int i = 0; i < n; i++) part[i] = i % 10;
        if (n > 10) for (int i = 10; i < n; i++) part[i] = rng() % 10;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (pet_adj[part[i]][part[j]]) {
                    comp[i] |= (1ULL << j);
                    comp[j] |= (1ULL << i);
                }
    }

    bool allow_digons = (rng() % 3 == 0);
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (!((comp[i] >> j) & 1)) {
                H.undir_mask[i] |= (1ULL << j);
                H.undir_mask[j] |= (1ULL << i);
                int r = allow_digons ? (rng() % 5) : (rng() % 2);
                if (r == 0 || r == 2) H.out_mask[i] |= (1ULL << j);
                else if (r == 1 || r == 3) H.out_mask[j] |= (1ULL << i);
                else { H.out_mask[i] |= (1ULL << j); H.out_mask[j] |= (1ULL << i); }
            }
        }
    }

    int wmode = rng() % 4;
    for (int i = 0; i < n; i++) {
        if (wmode == 0) H.w[i] = 1 + rng() % 20;
        else if (wmode == 1) H.w[i] = 1 + (rng() % 1000);
        else if (wmode == 2) H.w[i] = (rng() % 3 == 0) ? (1 + rng() % 5) : (50 + rng() % 100);
        else H.w[i] = 1LL << (rng() % 12);
    }
    return H;
}

vector<uint64_t> all_IS_alpha2(const Digraph &H) {
    vector<uint64_t> res;
    for (int i = 0; i < H.n; i++) res.push_back(1ULL << i);
    for (int i = 0; i < H.n; i++)
        for (int j = i + 1; j < H.n; j++)
            if (!((H.undir_mask[i] >> j) & 1))
                res.push_back((1ULL << i) | (1ULL << j));
    return res;
}

long long cov_weight(const Digraph &H, uint64_t S) {
    uint64_t C = S;
    for (int i = 0; i < H.n; i++) if ((S >> i) & 1) C |= H.out_mask[i];
    long long s = 0;
    for (int i = 0; i < H.n; i++) if ((C >> i) & 1) s += H.w[i];
    return s;
}

int best_in_clique(const Digraph &H, uint64_t M) {
    int best = -1;
    long long best_w = -1;
    for (int i = 0; i < H.n; i++) if ((M >> i) & 1) {
        uint64_t cov = (1ULL << i) | (H.out_mask[i] & M);
        long long cw = 0;
        for (int j = 0; j < H.n; j++) if ((cov >> j) & 1) cw += H.w[j];
        if (cw > best_w) { best_w = cw; best = i; }
    }
    return best;
}

int main() {
    mt19937_64 rng(20261204ULL);
    int total = 50000;
    int whis_fail = 0;
    int maxcov_fail = 0;
    int maxcov_size2_fail = 0;
    int bp_step1_pass = 0;
    int bp_iter_pass = 0;
    int bp_best_pair_AK_pass = 0;
    int bp_any_pair_AK_pass = 0;
    int bp_any_in_A_or_K_pass = 0;
    int maxcov_fail_printed = 0;

    for (int t = 0; t < total; t++) {
        int n = 6 + (rng() % 11);
        int mode = t % 4;
        Digraph H = gen_alpha2(n, rng, mode);
        auto ISs = all_IS_alpha2(H);

        uint64_t best_S = 0;
        long long best_cov = -1;
        uint64_t best_S2 = 0;
        long long best_cov2 = -1;
        bool any_whis = false;
        for (uint64_t S : ISs) {
            long long c = cov_weight(H, S);
            if (c > best_cov) { best_cov = c; best_S = S; }
            if (__builtin_popcountll(S) == 2 && c > best_cov2) { best_cov2 = c; best_S2 = S; }
        }

        auto hr = check_hall(H, best_S);
        if (hr.ok) {
            any_whis = true;
        } else {
            maxcov_fail++;
            uint64_t passing_S = 0;
            for (uint64_t S : ISs) {
                if (check_hall(H, S).ok) { any_whis = true; passing_S = S; break; }
            }
            if (!any_whis) whis_fail++;

            assert(hr.A != 0 && hr.K != 0);
            assert(is_clique(H, hr.A) && is_clique(H, hr.K));

            int a_star = best_in_clique(H, hr.A);
            int k_star = best_in_clique(H, hr.K);
            uint64_t S_bp = (1ULL << a_star) | (1ULL << k_star);
            auto hr_bp = check_hall(H, S_bp);
            if (hr_bp.ok) bp_step1_pass++;

            uint64_t cur = best_S;
            bool iter_ok = false;
            for (int step = 0; step < 20; step++) {
                auto hcur = check_hall(H, cur);
                if (hcur.ok) { iter_ok = true; break; }
                int a1 = best_in_clique(H, hcur.A);
                int k1 = best_in_clique(H, hcur.K);
                cur = (1ULL << a1) | (1ULL << k1);
            }
            if (iter_ok) bp_iter_pass++;

            uint64_t best_ak = 0; long long best_ak_cov = -1;
            bool any_ak_ok = false;
            for (int a = 0; a < n; a++) if ((hr.A >> a) & 1)
                for (int k = 0; k < n; k++) if ((hr.K >> k) & 1) {
                    uint64_t p = (1ULL << a) | (1ULL << k);
                    long long c = cov_weight(H, p);
                    if (c > best_ak_cov) { best_ak_cov = c; best_ak = p; }
                    if (!any_ak_ok && check_hall(H, p).ok) any_ak_ok = true;
                }
            if (check_hall(H, best_ak).ok) bp_best_pair_AK_pass++;
            if (any_ak_ok) bp_any_pair_AK_pass++;

            bool any_hit = false;
            for (uint64_t S : ISs) {
                if ((S & (hr.A | hr.K)) && check_hall(H, S).ok) { any_hit = true; break; }
            }
            if (any_hit) bp_any_in_A_or_K_pass++;

            if (maxcov_fail_printed < 5) {
                maxcov_fail_printed++;
                long long wV = 0, wA = 0, wK = 0;
                for (int i = 0; i < n; i++) {
                    wV += H.w[i];
                    if ((hr.A >> i) & 1) wA += H.w[i];
                    if ((hr.K >> i) & 1) wK += H.w[i];
                }
                cout << "maxcov_IS fail #" << maxcov_fail_printed
                     << " (n=" << n << ", mode=" << mode << ", wV=" << wV
                     << ", best_cov=" << best_cov << ", |S|=" << __builtin_popcountll(best_S)
                     << ", wA=" << wA << ", wK=" << wK << ", wA+wK=" << (wA+wK)
                     << ", def=" << hr.deficit
                     << ", bp1_ok=" << hr_bp.ok << ", bestAK_ok=" << check_hall(H, best_ak).ok
                     << ", anyAK_ok=" << any_ak_ok << ", bp_cov=" << cov_weight(H, S_bp)
                     << ", passS_cov=" << (passing_S ? cov_weight(H, passing_S) : -1)
                     << ")\n";
            }
        }
        if (best_S2 != 0 && !check_hall(H, best_S2).ok) maxcov_size2_fail++;
    }

    cout << "\n=== Summary over " << total << " random alpha(H)<=2 digraphs ===\n";
    cout << "WH-IS total failures: " << whis_fail << "\n";
    cout << "maxcov_IS failures: " << maxcov_fail << "\n";
    cout << "maxcov_size2_IS failures: " << maxcov_size2_fail << "\n";
    cout << "On maxcov_IS failures (" << maxcov_fail << "):\n";
    cout << "  bp {a*,k*} 1-step pass: " << bp_step1_pass << "/" << maxcov_fail << "\n";
    cout << "  bp {a*,k*} iter<=20 pass: " << bp_iter_pass << "/" << maxcov_fail << "\n";
    cout << "  best global-cov pair in A x K pass: " << bp_best_pair_AK_pass << "/" << maxcov_fail << "\n";
    cout << "  ANY pair in A x K pass: " << bp_any_pair_AK_pass << "/" << maxcov_fail << "\n";
    cout << "  ANY IS intersecting A U K pass: " << bp_any_in_A_or_K_pass << "/" << maxcov_fail << "\n";
    return 0;
}
