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

void test_alpha2_gbp(mt19937_64 &rng) {
    int gbp_fails = 0, maxcov_fails = 0, all_s_bad_and_maxcov_fail = 0;
    // Seeded H_BP-like structure: (s + T_r) bowtie (T_a u T_k)
    for (int restart = 0; restart < 500; restart++) {
        int na = 3 + (restart % 4) * 2; // 3,5,7,9
        int nk = 3 + ((restart / 4) % 4) * 2; // 3,5,7,9
        int nr = 2 + (restart % 4); // 2..5
        int n = na + nk + nr;
        if (n > 24) continue;
        Digraph H; H.init(n);
        // T_a: 0..na-1, T_k: na..na+nk-1, R: na+nk..n-1
        // Non-edges ONLY between T_a and T_k (full biclique in complement => alpha=2!)
        for (int i = 0; i < na; i++) for (int j = i + 1; j < na; j++) {
            if ((j - i) <= na / 2) H.add_arc(i, j); else H.add_arc(j, i);
        }
        for (int i = 0; i < nk; i++) for (int j = i + 1; j < nk; j++) {
            if ((j - i) <= nk / 2) H.add_arc(na + i, na + j); else H.add_arc(na + j, na + i);
        }
        // R is a tournament
        for (int i = 0; i < nr; i++) for (int j = i + 1; j < nr; j++) {
            if (rng() & 1) H.add_arc(na + nk + i, na + nk + j);
            else H.add_arc(na + nk + j, na + nk + i);
        }
        // R <-> T_a, T_k: vertex s = na+nk has T_a -> s -> T_k and s -> R\{s}
        int s0 = na + nk;
        for (int i = 0; i < na; i++) H.add_arc(i, s0);
        for (int j = 0; j < nk; j++) H.add_arc(s0, na + j);
        for (int r = s0 + 1; r < n; r++) {
            H.out[r] &= ~(1ULL << s0); H.in[s0] &= ~(1ULL << r);
            H.add_arc(s0, r);
            for (int i = 0; i < na; i++) { if (rng() % 100 < 70) H.add_arc(r, i); else H.add_arc(i, r); }
            for (int j = 0; j < nk; j++) { if (rng() % 100 < 70) H.add_arc(r, na + j); else H.add_arc(na + j, r); }
        }
        for (int i = 0; i < na; i++) H.w[i] = 10;
        for (int j = 0; j < nk; j++) H.w[na + j] = 10;
        H.w[s0] = 1;
        for (int r = s0 + 1; r < n; r++) H.w[r] = uniform_int_distribution<long long>(15, 60)(rng);
        H.recompute_wV();

        auto eval = [&](const Digraph &D) -> tuple<long long, long long, bool> {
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
            if (hr.deficit == 0) return {0, 0, false};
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
            bool all_s_in_nu = true;
            for (int s = 0; s < D.n; s++) {
                auto hs = check_hall(D, 1ULL << s);
                if (hs.deficit == 0) { all_s_in_nu = false; break; }
                uint64_t nua = 0, t2 = hs.minA;
                while (t2) { int v = __builtin_ctzll(t2); t2 &= t2 - 1; nua |= D.und[v]; }
                if (!(nua & (1ULL << s))) { all_s_in_nu = false; break; }
            }
            return {hr.deficit, hrp.deficit, all_s_in_nu};
        };

        auto [d1, d2, all_bad] = eval(H);
        long long score = d1 * 10 + d2 * 1000;
        for (int step = 0; step < 250; step++) {
            if (d1 > 0) maxcov_fails++;
            if (d1 > 0 && all_bad) all_s_bad_and_maxcov_fail++;
            if (d1 > 0 && d2 > 0) {
                gbp_fails++;
                if (gbp_fails == 1) {
                    cout << "FOUND ALPHA<=2 GLOBAL-BEST-PAIR FAIL! n=" << H.n << " d1=" << d1 << " d2=" << d2 << " all_bad=" << all_bad << "\n";
                    cout << "  w:"; for (int i = 0; i < H.n; i++) cout << " " << H.w[i]; cout << "\n";
                    cout << "  arcs:";
                    for (int i = 0; i < H.n; i++) for (int j = 0; j < H.n; j++) if (H.out[i] & (1ULL << j)) cout << " (" << i << "," << j << ")";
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
                cand.w[u] = max(1LL, min(500LL, cand.w[u] + uniform_int_distribution<long long>(-15, 25)(rng)));
                cand.recompute_wV();
            }
            auto [nd1, nd2, nall] = eval(cand);
            long long nscore = nd1 * 10 + nd2 * 1000;
            if (nscore >= score || uniform_real_distribution<double>(0, 1)(rng) < 0.05) {
                H = cand; d1 = nd1; d2 = nd2; all_bad = nall; score = nscore;
            }
        }
    }
    cout << "[Alpha<=2 GBP SA] maxcov_fails=" << maxcov_fails
         << " all_s_bad_and_maxcov_fail=" << all_s_bad_and_maxcov_fail
         << " gbp_fails=" << gbp_fails << "\n";
}

int main() {
    mt19937_64 rng(2026120499ULL);
    test_alpha2_gbp(rng);
    return 0;
}
