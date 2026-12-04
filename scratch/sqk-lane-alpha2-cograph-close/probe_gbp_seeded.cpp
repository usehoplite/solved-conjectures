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
    uint64_t minA, maxA, C, U;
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
    return {def, minA, maxA, C, U};
}

vector<uint64_t> all_IS_alpha2(const Digraph &H) {
    vector<uint64_t> res;
    for (int i = 0; i < H.n; i++) {
        res.push_back(1ULL << i);
        for (int j = i + 1; j < H.n; j++)
            if (!(H.und[i] & (1ULL << j))) res.push_back((1ULL << i) | (1ULL << j));
    }
    return res;
}

uint64_t compute_K(const Digraph &H, uint64_t A, uint64_t C) {
    uint64_t nu = 0, tmp = A;
    while (tmp) { int a = __builtin_ctzll(tmp); tmp &= tmp - 1; nu |= H.und[a]; }
    return C & ~nu;
}

// Build a proper H_{24,BP}-style seed where s is guaranteed to be maxcov_IS and FAIL Hall!
// A = regular tournament T_{nA}, K = regular tournament T_{nK}, R = {s, r1, ..., r_{nR-1}}
// s beats K and R; A beats s; R\{s} beats A and K (mostly) so pairs in A x K have LOW coverage on R!
Digraph build_hbp_seed(int nA, int nK, int nR, long long wA, long long wK, long long wS, long long wR, mt19937_64 &rng) {
    int n = nA + nK + nR;
    Digraph H; H.init(n);
    // Regular-ish tournaments on A and K
    for (int i = 0; i < nA; i++) for (int j = i + 1; j < nA; j++) {
        if ((j - i) <= nA / 2) H.add_arc(i, j); else H.add_arc(j, i);
    }
    for (int i = 0; i < nK; i++) for (int j = i + 1; j < nK; j++) {
        if ((j - i) <= nK / 2) H.add_arc(nA + i, nA + j); else H.add_arc(nA + j, nA + i);
    }
    int s = nA + nK;
    // s beats K and all other R; A beats s
    for (int a = 0; a < nA; a++) H.add_arc(a, s);
    for (int k = nA; k < nA + nK; k++) H.add_arc(s, k);
    for (int r = s + 1; r < n; r++) H.add_arc(s, r);
    // Other R form a tournament among themselves
    for (int i = s + 1; i < n; i++) for (int j = i + 1; j < n; j++) {
        if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i);
    }
    // Other R beat ALL of A and K! (Wait: if r beats ALL of A and K, then {r} might beat {s} in coverage!
    // To prevent {r} from beating {s}, we need m(N^+[r]) < m(N^+[s])!)
    for (int r = s + 1; r < n; r++) {
        for (int a = 0; a < nA; a++) {
            if (rng() % 5 != 0) H.add_arc(r, a); else H.add_arc(a, r);
        }
        for (int k = nA; k < nA + nK; k++) {
            if (rng() % 5 != 0) H.add_arc(r, k); else H.add_arc(k, r);
        }
    }
    for (int a = 0; a < nA; a++) H.w[a] = wA;
    for (int k = nA; k < nA + nK; k++) H.w[k] = wK;
    H.w[s] = wS;
    for (int r = s + 1; r < n; r++) H.w[r] = wR;
    H.recompute_wV();
    return H;
}

int main() {
    mt19937_64 rng(2026120495ULL);

    int maxcov_fails = 0, gbp_fails = 0, all_AK_fails = 0, whis_fails = 0;
    long long worst_gbp_margin = (1LL << 60);
    bool printed = false;

    for (int restart = 0; restart < 300; restart++) {
        int nA = 3 + 2 * (restart % 3); // 3, 5, 7
        int nK = 3 + 2 * ((restart / 3) % 3); // 3, 5, 7
        int nR = 2 + ((restart / 9) % 3); // 2, 3, 4
        Digraph H = build_hbp_seed(nA, nK, nR, 10, 10, 1, 30, rng);
        int n = H.n;

        auto eval = [&](const Digraph &D) -> tuple<long long, long long, long long, bool, bool> {
            auto ISs = all_IS_alpha2(D);
            uint64_t bestS = 0; long long bestCov = -1;
            for (uint64_t S : ISs) {
                long long c = D.weight(D.cov_mask(S));
                if (c > bestCov) { bestCov = c; bestS = S; }
            }
            auto hr = check_hall(D, bestS);
            if (hr.deficit == 0) {
                return {0, 0, (1LL << 50), false, false};
            }
            uint64_t A = hr.maxA;
            uint64_t K = compute_K(D, A, hr.C);
            uint64_t bestP = 0; long long bestPCov = -1;
            bool any_AK_pass = false;
            uint64_t tA = A;
            while (tA) {
                int a = __builtin_ctzll(tA); tA &= tA - 1;
                uint64_t tK = K;
                while (tK) {
                    int k = __builtin_ctzll(tK); tK &= tK - 1;
                    uint64_t P = (1ULL << a) | (1ULL << k);
                    long long pc = D.weight(D.cov_mask(P));
                    if (pc > bestPCov) { bestPCov = pc; bestP = P; }
                    if (!any_AK_pass && check_hall(D, P).deficit == 0) any_AK_pass = true;
                }
            }
            long long gbp_def = bestP ? check_hall(D, bestP).deficit : 0;
            long long margin = 2 * bestPCov - D.wV;
            long long score = 10000000LL + gbp_def * 100000LL - margin * 100LL + hr.deficit;
            return {score, gbp_def, margin, gbp_def > 0, !any_AK_pass};
        };

        auto [cur_sc, cur_gd, cur_m, cur_gf, cur_akf] = eval(H);
        for (int step = 0; step < 300; step++) {
            Digraph cand = H;
            int op = rng() % 2;
            if (op == 0) {
                int u = rng() % n, v = rng() % n;
                if (u != v && (cand.und[u] & (1ULL << v))) {
                    bool uv = cand.out[u] & (1ULL << v);
                    cand.out[u] &= ~(1ULL << v); cand.in[v] &= ~(1ULL << u);
                    cand.out[v] &= ~(1ULL << u); cand.in[u] &= ~(1ULL << v);
                    if (uv) cand.add_arc(v, u); else cand.add_arc(u, v);
                }
            } else {
                int u = rng() % n;
                cand.w[u] = max(1LL, min(500LL, cand.w[u] + uniform_int_distribution<long long>(-10, 20)(rng)));
                cand.recompute_wV();
            }
            auto [sc, gd, margin, gf, akf] = eval(cand);
            if (sc >= 10000000LL) {
                maxcov_fails++;
                worst_gbp_margin = min(worst_gbp_margin, margin);
            }
            if (gf) {
                gbp_fails++;
                if (akf) all_AK_fails++;
                bool any_p = false;
                for (uint64_t S : all_IS_alpha2(cand)) if (check_hall(cand, S).deficit == 0) { any_p = true; break; }
                if (!any_p) whis_fails++;
                if (!printed) {
                    printed = true;
                    cout << "FOUND GBP FAIL! n=" << n << " gbp_def=" << gd << " margin=" << margin << " all_AK_fail=" << akf << " whis_fail=" << !any_p << "\n";
                    cout << "  w:"; for (int i = 0; i < n; i++) cout << " " << cand.w[i]; cout << "\n";
                    cout << "  arcs:";
                    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (cand.out[i] & (1ULL << j)) cout << " (" << i << "," << j << ")";
                    cout << "\n";
                }
            }
            if (sc >= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < 0.08) {
                H = cand; cur_sc = sc;
            }
        }
    }
    cout << "[GBP SEEDED SA] maxcov_fails=" << maxcov_fails
         << " gbp_fails=" << gbp_fails
         << " all_AK_fails=" << all_AK_fails
         << " whis_fails=" << whis_fails
         << " worst_gbp_margin=" << worst_gbp_margin << "\n";
    return 0;
}
