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

struct HallRes { long long deficit; uint64_t minA, maxA; };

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
    return {def, minA, 0};
}

HallRes check_hall(const Digraph &H, uint64_t S) {
    return check_hall_sub(H, (1ULL << H.n) - 1, S);
}

// PART 1: General alpha<=2 SA for:
// (a) all singletons fail with s in N_U(A_s) AND maxcov_IS fails WH-IS
// (b) maxcov_IS fails WH-IS AND global-best-pair in A x K fails WH-IS
void part1_alpha2(mt19937_64 &rng) {
    int maxcov_fails = 0, both_fail = 0, gbp_fails = 0;
    for (int restart = 0; restart < 400; restart++) {
        int n = 10 + (restart % 7); // 10..16
        Digraph H; H.init(n);
        vector<uint64_t> comp(n, 0);
        int kind = restart % 3;
        if (kind == 0) {
            // C5 blowup complement (triangle-free, non-bipartite!)
            vector<int> grp(n);
            for (int i = 0; i < n; i++) grp[i] = i % 5;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                int d = (grp[j] - grp[i] + 5) % 5;
                if ((d == 1 || d == 4) && (rng() % 100 < 75)) {
                    comp[i] |= (1ULL << j); comp[j] |= (1ULL << i);
                }
            }
        } else if (kind == 1) {
            // Bipartite complement
            int k1 = 3 + (rng() % (n - 5));
            for (int i = 0; i < k1; i++) for (int j = k1; j < n; j++) {
                if (rng() % 100 < 60) { comp[i] |= (1ULL << j); comp[j] |= (1ULL << i); }
            }
        } else {
            // Random triangle-free complement
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
            shuffle(pairs.begin(), pairs.end(), rng);
            for (auto [u, v] : pairs) {
                if ((comp[u] & comp[v]) == 0 && (rng() % 100 < 50)) {
                    comp[u] |= (1ULL << v); comp[v] |= (1ULL << u);
                }
            }
        }
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            if (comp[i] & (1ULL << j)) continue;
            if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i);
        }
        for (int i = 0; i < n; i++) H.w[i] = uniform_int_distribution<long long>(1, 100)(rng);
        H.recompute_wV();

        auto eval = [&](const Digraph &D) -> tuple<long long, long long, int> {
            uint64_t bestS = 0; long long bestCov = -1;
            for (int i = 0; i < D.n; i++) {
                long long c = D.weight(D.cov_mask(1ULL << i));
                if (c > bestCov) { bestCov = c; bestS = 1ULL << i; }
                for (int j = i + 1; j < D.n; j++) {
                    if (D.und[i] & (1ULL << j)) continue;
                    long long c2 = D.weight(D.cov_mask((1ULL << i) | (1ULL << j)));
                    if (c2 > bestCov) { bestCov = c2; bestS = (1ULL << i) | (1ULL << j); }
                }
            }
            auto hr = check_hall(D, bestS);
            int bad_s = 0;
            for (int s = 0; s < D.n; s++) {
                auto hs = check_hall(D, 1ULL << s);
                if (hs.deficit > 0) {
                    uint64_t nua = 0, t2 = hs.minA;
                    while (t2) { int v = __builtin_ctzll(t2); t2 &= t2 - 1; nua |= D.und[v]; }
                    if (nua & (1ULL << s)) bad_s++;
                }
            }
            if (hr.deficit == 0) return {0, 0, bad_s};
            uint64_t A = hr.minA;
            uint64_t C = D.cov_mask(bestS);
            uint64_t nuA = 0, tmp = A;
            while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; nuA |= D.und[v]; }
            uint64_t K = C & ~nuA;
            uint64_t bestP = 0; long long bestPCov = -1;
            uint64_t ta = A;
            while (ta) {
                int a = __builtin_ctzll(ta); ta &= ta - 1;
                uint64_t tk = K;
                while (tk) {
                    int k = __builtin_ctzll(tk); tk &= tk - 1;
                    long long cp = D.weight(D.cov_mask((1ULL << a) | (1ULL << k)));
                    if (cp > bestPCov) { bestPCov = cp; bestP = (1ULL << a) | (1ULL << k); }
                }
            }
            auto hrp = check_hall(D, bestP);
            return {hr.deficit, hrp.deficit, bad_s};
        };

        auto [d1, d2, bs] = eval(H);
        long long sc = bs * 50 + (d1 > 0 ? 500 + d1 : 0) + (d2 > 0 ? 10000 + d2 : 0);
        for (int step = 0; step < 250; step++) {
            if (d1 > 0) maxcov_fails++;
            if (d1 > 0 && bs == n) {
                both_fail++;
                if (both_fail == 1) {
                    cout << "FOUND ALL_S_IN_NU + MAXCOV_FAIL! n=" << n << " d1=" << d1 << " d2=" << d2 << "\n";
                    cout << "  w:"; for (int i = 0; i < n; i++) cout << " " << H.w[i]; cout << "\n";
                    cout << "  arcs:";
                    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (H.out[i] & (1ULL << j)) cout << " (" << i << "," << j << ")";
                    cout << "\n";
                }
            }
            if (d1 > 0 && d2 > 0) {
                gbp_fails++;
                if (gbp_fails == 1) {
                    cout << "FOUND GENERAL GBP FAIL! n=" << n << " d1=" << d1 << " d2=" << d2 << " bs=" << bs << "\n";
                    cout << "  w:"; for (int i = 0; i < n; i++) cout << " " << H.w[i]; cout << "\n";
                    cout << "  arcs:";
                    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (H.out[i] & (1ULL << j)) cout << " (" << i << "," << j << ")";
                    cout << "\n";
                }
                break;
            }
            Digraph cand = H;
            if (rng() & 1) {
                int u = rng() % n, v = rng() % n;
                if (u != v && (cand.und[u] & (1ULL << v))) {
                    bool uv = cand.out[u] & (1ULL << v);
                    cand.out[u] &= ~(1ULL << v); cand.in[v] &= ~(1ULL << u);
                    cand.out[v] &= ~(1ULL << u); cand.in[u] &= ~(1ULL << v);
                    if (uv) cand.add_arc(v, u); else cand.add_arc(u, v);
                }
            } else {
                int u = rng() % n;
                cand.w[u] = max(1LL, min(500LL, cand.w[u] + uniform_int_distribution<long long>(-20, 30)(rng)));
                cand.recompute_wV();
            }
            auto [nd1, nd2, nbs] = eval(cand);
            long long nsc = nbs * 50 + (nd1 > 0 ? 500 + nd1 : 0) + (nd2 > 0 ? 10000 + nd2 : 0);
            if (nsc >= sc || uniform_real_distribution<double>(0, 1)(rng) < 0.05) {
                H = cand; d1 = nd1; d2 = nd2; bs = nbs; sc = nsc;
            }
        }
    }
    cout << "[PART 1 General Alpha<=2] maxcov_fails=" << maxcov_fails
         << " all_s_bad_and_maxcov_fail=" << both_fail
         << " gbp_fails=" << gbp_fails << "\n";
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

// PART 2: Cograph Join: Test if U_i (WH-IS(D_i, m|_{D_i}) cap Q(H)) ALWAYS contains a WH-WLQK(H, m)!
void part2_cograph(mt19937_64 &rng) {
    int trials = 10000;
    int c2_fail = 0, c2_plain_fail = 0, any_wh_wlqk_fail = 0;
    for (int t = 0; t < trials; t++) {
        int n = 7 + (t % 7); // 7..13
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

        bool ok_c2 = false, ok_c2_plain = false, ok_any = false;
        for (auto &ch : root.ch) {
            vector<uint64_t> ISs;
            enum_is(H, 0, ch.mask, 0, ISs);
            for (uint64_t Q : ISs) {
                if (!H.is_qk(Q)) continue;
                bool wh_H = (check_hall(H, Q).deficit == 0);
                if (wh_H) ok_any = true;
                bool wh_Di = (check_hall_sub(H, ch.mask, Q).deficit == 0);
                if (wh_Di) {
                    if (H.weight(H.cov_mask(Q)) * 2 >= H.wV) ok_c2_plain = true;
                    if (wh_H) ok_c2 = true;
                }
            }
        }
        if (!ok_any) any_wh_wlqk_fail++;
        if (!ok_c2_plain) c2_plain_fail++;
        if (!ok_c2) {
            c2_fail++;
            if (c2_fail == 1) {
                cout << "FOUND COGRAPH C2 (WH-IS(D_i) cap Q(H)) FAIL! n=" << n << " ok_any=" << ok_any << "\n";
            }
        }
    }
    cout << "[PART 2 Cograph C2] trials=" << trials
         << " any_wh_wlqk_fail=" << any_wh_wlqk_fail
         << " c2_plain_fail=" << c2_plain_fail
         << " c2_fail=" << c2_fail << "\n";
}

int main() {
    mt19937_64 rng(2026120501ULL);
    part1_alpha2(rng);
    part2_cograph(rng);
    return 0;
}
