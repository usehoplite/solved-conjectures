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

bool check_hall_sub(const Digraph &H, uint64_t sub, uint64_t S) {
    int n = H.n;
    uint64_t C = S;
    for (int i = 0; i < n; i++) if ((S >> i) & 1) C |= (H.out_mask[i] & sub);
    uint64_t U = sub & ~C;
    long long wU = 0;
    for (int i = 0; i < n; i++) if ((U >> i) & 1) wU += H.w[i];
    if (wU == 0) return true;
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
    return dinic.max_flow(src, snk) == wU;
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

void test_cograph_caseB_dichotomy(mt19937_64 &rng) {
    cout << "=== Test 1: Cograph Case-B Dichotomy (Subcase B2: max_cov_QK < m(V1)) ===\n";
    int total_B = 0, total_B2 = 0;
    int B2_some_D1_whqk_pass = 0;
    int B2_every_D1_whqk_pass = 0;
    int B2_some_D1_whqk_not_HQK = 0;
    int B2_fail_all_D1_whqk = 0;

    for (int t = 0; t < 30000; t++) {
        int n1 = 4 + rng() % 5;
        int n2 = 1 + rng() % 4;
        int n = n1 + n2;
        Digraph H; H.n = n;
        H.out_mask.assign(n, 0); H.undir_mask.assign(n, 0); H.w.assign(n, 1);
        int parts = 2 + (rng() % 2);
        vector<int> comp_id(n1);
        for (int i = 0; i < n1; i++) comp_id[i] = (i < parts) ? i : (rng() % parts);
        for (int i = 0; i < n1; i++)
            for (int j = i + 1; j < n1; j++)
                if (comp_id[i] == comp_id[j]) {
                    H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                    if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
                }
        bool d2_union = (rng() & 1);
        for (int i = n1; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (!d2_union || (i % 2 == j % 2)) {
                    H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                    if (rng() & 1) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
                }
        for (int i = 0; i < n1; i++)
            for (int j = n1; j < n; j++) {
                H.undir_mask[i] |= (1ULL << j); H.undir_mask[j] |= (1ULL << i);
                int r = rng() % 4;
                if (r == 0) H.out_mask[i] |= (1ULL << j); else H.out_mask[j] |= (1ULL << i);
            }

        long long wV1 = 0, wV2 = 0;
        for (int i = 0; i < n1; i++) { H.w[i] = (rng() % 3 == 0) ? 1 : (20 + rng() % 100); wV1 += H.w[i]; }
        for (int i = n1; i < n; i++) { H.w[i] = 1 + rng() % 100; wV2 += H.w[i]; }
        if (wV1 <= wV2) continue;
        total_B++;

        uint64_t all = (1ULL << n) - 1;
        uint64_t V1 = (1ULL << n1) - 1;
        vector<uint64_t> qksH;
        enum_QKs(H, all, qksH);
        long long max_cov = -1;
        for (uint64_t Q : qksH) max_cov = max(max_cov, cov_w(H, Q));
        if (max_cov >= wV1) continue;
        total_B2++;

        vector<uint64_t> qks1;
        enum_QKs(H, V1, qks1);
        bool some_pass = false, every_pass = true;
        int wh1_cnt = 0;
        for (uint64_t Q1 : qks1) {
            if (!check_hall_sub(H, V1, Q1)) continue;
            wh1_cnt++;
            bool is_HQK = (N2(H, all, Q1) == all);
            if (!is_HQK) B2_some_D1_whqk_not_HQK++;
            if (is_HQK && check_hall_sub(H, all, Q1)) some_pass = true;
            else every_pass = false;
        }
        if (some_pass) B2_some_D1_whqk_pass++;
        else {
            B2_fail_all_D1_whqk++;
            if (B2_fail_all_D1_whqk <= 3) {
                cout << "  FOUND B2 where NO WH-WLQK(D1) passes WH-WLQK(H)! n1=" << n1
                     << " n2=" << n2 << " wV1=" << wV1 << " wV2=" << wV2
                     << " max_cov=" << max_cov << " wh1_cnt=" << wh1_cnt << "\n";
            }
        }
        if (every_pass && wh1_cnt > 0) B2_every_D1_whqk_pass++;
    }
    cout << "Case B tested: " << total_B << ", Subcase B2 (max_cov < wV1): " << total_B2 << "\n";
    cout << "  B2 some WH-WLQK(D1) passes WH-WLQK(H):  " << B2_some_D1_whqk_pass << "/" << total_B2 << "\n";
    cout << "  B2 EVERY WH-WLQK(D1) passes WH-WLQK(H): " << B2_every_D1_whqk_pass << "/" << total_B2 << "\n";
    cout << "  B2 fail all WH-WLQK(D1):                " << B2_fail_all_D1_whqk << "/" << total_B2 << "\n";
}

void test_alpha2_max_biclique(mt19937_64 &rng) {
    cout << "\n=== Test 2: alpha(H)<=2 Max-Weight Biclique (X,Y) -> global-best pair ===\n";
    int tested = 0, biclique_beats_maxcov = 0, pair_fail = 0;
    for (int t = 0; t < 20000; t++) {
        int n = 6 + (rng() % 7);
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
        for (int i = 0; i < n; i++) H.w[i] = (rng() % 3 == 0) ? 1 : (10 + rng() % 200);
        tested++;

        long long max_cov = -1;
        for (int i = 0; i < n; i++) {
            max_cov = max(max_cov, cov_w(H, 1ULL << i));
            for (int j = i + 1; j < n; j++) if (!((H.undir_mask[i] >> j) & 1))
                max_cov = max(max_cov, cov_w(H, (1ULL << i) | (1ULL << j)));
        }

        long long best_b = -1;
        uint64_t bestX = 0, bestY = 0;
        uint64_t all = (1ULL << n) - 1;
        for (uint64_t X = 1; X < (1ULL << n); X++) {
            uint64_t Y = all;
            long long wX = 0;
            for (int i = 0; i < n; i++) if ((X >> i) & 1) { Y &= comp[i]; wX += H.w[i]; }
            if (Y == 0) continue;
            long long wY = 0;
            for (int i = 0; i < n; i++) if ((Y >> i) & 1) wY += H.w[i];
            if (wX + wY > best_b) { best_b = wX + wY; bestX = X; bestY = Y; }
        }
        if (best_b > max_cov) {
            biclique_beats_maxcov++;
            uint64_t bp = 0; long long bpc = -1;
            for (int x = 0; x < n; x++) if ((bestX >> x) & 1)
                for (int y = 0; y < n; y++) if ((bestY >> y) & 1) {
                    uint64_t p = (1ULL << x) | (1ULL << y);
                    long long c = cov_w(H, p);
                    if (c > bpc) { bpc = c; bp = p; }
                }
            if (!check_hall_sub(H, all, bp)) {
                pair_fail++;
                if (pair_fail <= 3) {
                    cout << "  FOUND max-biclique global-best pair FAIL! n=" << n
                         << " max_cov=" << max_cov << " best_b=" << best_b << " bpc=" << bpc << "\n";
                }
            }
        }
    }
    cout << "Tested: " << tested << ", max-biclique > maxcov: " << biclique_beats_maxcov
         << ", global-best pair FAIL: " << pair_fail << "\n";
}

int main() {
    mt19937_64 rng(314159265ULL);
    test_cograph_caseB_dichotomy(rng);
    test_alpha2_max_biclique(rng);
    return 0;
}
