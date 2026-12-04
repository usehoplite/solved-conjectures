#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

// For n <= 16, we can compute EXACT signed max deficit for any IS S using Dinic + exact subset check for small U,
// OR notice: for alpha <= 2, ANY Hall violator (or tightest near-violator A subset U with K = C \ N_U(A) != empty)
// has BOTH A and K cliques (or A = U if K = empty)!
// Wait: if K = empty, def(A) = w(A) - w(C) <= w(U) - w(C).
// If K != empty, A subset V \ N_U(K) and K subset V \ N_U(A) is a biclique in complement!
// Even simpler: for n <= 16, |U| <= 14 usually, or we can run Dinic with binary search / exact 2^|U| when |U| <= 12,
// and for |U| > 12 use Dinic + max over singletons and U!
struct Dinic {
    struct Edge { int to, rev; int64_t cap; };
    int N;
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : N(n), g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, int64_t c) {
        g[u].push_back({v, (int)g[v].size(), c});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        vector<int> q = {s};
        level[s] = 0;
        for (size_t i = 0; i < q.size(); ++i) {
            int u = q[i];
            for (const auto& e : g[u]) if (e.cap > 0 && level[e.to] < 0) {
                level[e.to] = level[u] + 1;
                q.push_back(e.to);
            }
        }
        return level[t] >= 0;
    }
    int64_t dfs(int u, int t, int64_t pushed) {
        if (u == t || pushed == 0) return pushed;
        for (int& cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto& e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                int64_t tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) { e.cap -= tr; g[e.to][e.rev].cap += tr; return tr; }
            }
        }
        return 0;
    }
    int64_t max_flow(int s, int t) {
        int64_t flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (int64_t pushed = dfs(s, t, (int64_t)1e15)) flow += pushed;
        }
        return flow;
    }
    uint32_t min_cut_reachable(int s) {
        uint32_t vis = 0;
        vector<int> q = {s};
        vis |= (1u << s);
        for (size_t i = 0; i < q.size(); ++i) {
            int u = q[i];
            for (const auto& e : g[u]) if (e.cap > 0 && !(vis & (1u << e.to))) {
                vis |= (1u << e.to);
                q.push_back(e.to);
            }
        }
        return vis;
    }
};

struct HallRes {
    int64_t def;      // >= 0 exact max deficit
    int64_t signed_d; // exact max_{nonempty A <= U} (w(A) - w(N_U(A) cap C)) when def == 0
    uint32_t min_A;
    int64_t cov;
};

HallRes check_hall_smooth(int n, const uint32_t* out, const uint32_t* uadj, const int64_t* w, uint32_t S, bool need_signed) {
    uint32_t C = S;
    for (int i = 0; i < n; ++i) if (S & (1u << i)) C |= out[i];
    uint32_t all = (1u << n) - 1;
    uint32_t U = all & ~C;
    int64_t wC = 0, wU = 0;
    for (int i = 0; i < n; ++i) {
        if (C & (1u << i)) wC += w[i];
        else wU += w[i];
    }
    if (U == 0) return {0, -wC, 0, wC};
    int src = n, snk = n + 1;
    Dinic d(n + 2);
    const int64_t INF = (int64_t)1e13;
    for (int u = 0; u < n; ++u) {
        if (U & (1u << u)) {
            d.add_edge(src, u, w[u]);
            uint32_t nb = uadj[u] & C;
            while (nb) { int c = __builtin_ctz(nb); nb &= nb - 1; d.add_edge(u, c, INF); }
        } else {
            d.add_edge(u, snk, w[u]);
        }
    }
    int64_t flow = d.max_flow(src, snk);
    int64_t def = wU - flow;
    if (def > 0) {
        uint32_t min_A = d.min_cut_reachable(src) & U;
        return {def, def, min_A, wC};
    }
    if (!need_signed) return {0, 0, 0, wC};
    // Compute signed_d: max over all nonempty A <= U of (w(A) - w(N_U(A) cap C))
    // For alpha <= 2, either N_U(A) cap C = C (best is A = U, value wU - wC),
    // OR K = C \ N_U(A) != empty: for each k in C, maximal A = U \ N_U(k) is a clique (or just test all non-empty cliques/subsets)!
    // Even better: for each k in C, let A_k = U \ N_U(k) (all vertices in U non-adjacent to k).
    // Any A with k in K must be subset of A_k! And since alpha<=2, for any a in A_k, N_U(a) contains everything non-adj to k...
    // Wait: just test A = U, plus for each k in C test A_k = U \ N_U(k), plus for each u in U test {u} and U \ N_U(K_u).
    int64_t best_sd = wU - wC;
    for (int k = 0; k < n; ++k) if (C & (1u << k)) {
        uint32_t Ak = U & ~uadj[k];
        if (!Ak) continue;
        uint32_t nb = 0;
        int64_t wA = 0;
        for (int a = 0; a < n; ++a) if (Ak & (1u << a)) { wA += w[a]; nb |= (uadj[a] & C); }
        int64_t wnb = 0;
        for (int c = 0; c < n; ++c) if (nb & (1u << c)) wnb += w[c];
        best_sd = max(best_sd, wA - wnb);
    }
    for (int u = 0; u < n; ++u) if (U & (1u << u)) {
        uint32_t nb = uadj[u] & C;
        int64_t wnb = 0;
        for (int c = 0; c < n; ++c) if (nb & (1u << c)) wnb += w[c];
        best_sd = max(best_sd, w[u] - wnb);
    }
    return {0, best_sd, 0, wC};
}

struct Graph {
    int n;
    uint32_t out[18];
    uint32_t uadj[18];
    int64_t w[18];
};

Graph make_alpha2(int n, mt19937_64& rng, int mode) {
    Graph G; G.n = n;
    uint32_t all = (1u << n) - 1;
    fill(G.out, G.out + 18, 0);
    uint32_t comp[18] = {0};
    if (mode == 0) {
        int split = uniform_int_distribution<int>(2, n - 2)(rng);
        double p = uniform_real_distribution<double>(0.3, 0.95)(rng);
        for (int i = 0; i < split; ++i)
            for (int j = split; j < n; ++j)
                if (bernoulli_distribution(p)(rng)) { comp[i] |= (1u << j); comp[j] |= (1u << i); }
    } else if (mode == 1) {
        // R bowtie (A u K) + extra non-edges
        int r = max(1, n / 4), a = (n - r) / 2, k = n - r - a;
        for (int i = r; i < r + a; ++i)
            for (int j = r + a; j < n; ++j) { comp[i] |= (1u << j); comp[j] |= (1u << i); }
    } else {
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        double p = uniform_real_distribution<double>(0.3, 0.8)(rng);
        for (auto [u, v] : pairs)
            if ((comp[u] & comp[v]) == 0 && bernoulli_distribution(p)(rng)) {
                comp[u] |= (1u << v); comp[v] |= (1u << u);
            }
    }
    for (int i = 0; i < n; ++i) G.uadj[i] = (all & ~comp[i]) & ~(1u << i);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (G.uadj[i] & (1u << j)) {
                if (rng() & 1) G.out[i] |= (1u << j);
                else G.out[j] |= (1u << i);
            }
    for (int i = 0; i < n; ++i) G.w[i] = 1 + (rng() % 100);
    return G;
}

int main() {
    mt19937_64 rng(940003);
    int64_t all_s_bad_cnt = 0;
    int64_t survA_ce = 0;
    int64_t max_signed_d_when_all_s_bad = -(int64_t)1e15;
    double max_signed_ratio_when_all_s_bad = -1e9;
    int64_t all_s_bad_maxcov_size1 = 0, all_s_bad_maxcov_size2 = 0;

    for (int rep = 0; rep < 300; ++rep) {
        int n = 7 + (rep % 10); // n = 7..16
        Graph G = make_alpha2(n, rng, rep % 3);
        auto eval = [&](const Graph& H) {
            int s_pass = 0, s_disj = 0;
            int64_t maxcov = -1;
            uint32_t maxS = 0;
            int64_t wV = 0;
            for (int i = 0; i < H.n; ++i) wV += H.w[i];
            for (int s = 0; s < H.n; ++s) {
                auto r = check_hall_smooth(H.n, H.out, H.uadj, H.w, 1u << s, false);
                if (r.cov > maxcov) { maxcov = r.cov; maxS = 1u << s; }
                if (r.def == 0) s_pass++;
                else if ((H.uadj[s] & r.min_A) == 0) s_disj++;
            }
            for (int i = 0; i < H.n; ++i)
                for (int j = i + 1; j < H.n; ++j)
                    if ((H.uadj[i] & (1u << j)) == 0) {
                        uint32_t C = (1u << i) | (1u << j) | H.out[i] | H.out[j];
                        int64_t cov = 0;
                        for (int k = 0; k < H.n; ++k) if (C & (1u << k)) cov += H.w[k];
                        if (cov > maxcov) { maxcov = cov; maxS = (1u << i) | (1u << j); }
                    }
            auto rm = check_hall_smooth(H.n, H.out, H.uadj, H.w, maxS, true);
            return tuple<int, int, int64_t, int64_t, uint32_t, int64_t>{s_pass, s_disj, rm.def, rm.signed_d, maxS, wV};
        };
        auto cur = eval(G);
        auto score = [&](const auto& t) -> double {
            auto [sp, sd, mdef, msig, mS, wV] = t;
            double sc = -40.0 * sp - 25.0 * sd;
            sc += 200.0 * (double)msig / max<int64_t>(1, wV);
            if (mdef > 0) sc += 150.0;
            return sc;
        };
        double cur_sc = score(cur);
        int steps = 1500;
        for (int step = 0; step < steps; ++step) {
            Graph nxt = G;
            int mv = rng() % 10;
            if (mv < 4) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !(nxt.uadj[u] & (1u << v))) continue;
                if (rng() & 1) { nxt.out[u] |= (1u << v); nxt.out[v] &= ~(1u << u); }
                else { nxt.out[v] |= (1u << u); nxt.out[u] &= ~(1u << v); }
            } else if (mv < 8) {
                int u = rng() % n;
                int wm = rng() % 3;
                if (wm == 0) nxt.w[u] = max<int64_t>(1, nxt.w[u] + (int64_t)(rng() % 31) - 15);
                else if (wm == 1) nxt.w[u] = max<int64_t>(1, (nxt.w[u] * (50 + (int64_t)(rng() % 150))) / 100);
                else nxt.w[u] = 1 + (rng() % 200);
            } else {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (nxt.uadj[u] & (1u << v)) {
                    uint32_t all = (1u << n) - 1;
                    if (((all & ~nxt.uadj[u]) & ~(1u << u)) & ((all & ~nxt.uadj[v]) & ~(1u << v))) continue;
                    nxt.uadj[u] &= ~(1u << v); nxt.uadj[v] &= ~(1u << u);
                    nxt.out[u] &= ~(1u << v); nxt.out[v] &= ~(1u << u);
                } else {
                    nxt.uadj[u] |= (1u << v); nxt.uadj[v] |= (1u << u);
                    if (rng() & 1) nxt.out[u] |= (1u << v); else nxt.out[v] |= (1u << u);
                }
            }
            auto ns = eval(nxt);
            auto [sp, sd, mdef, msig, mS, wV] = ns;
            if (sp == 0 && sd == 0) {
                all_s_bad_cnt++;
                if (__builtin_popcount(mS) == 1) all_s_bad_maxcov_size1++;
                else all_s_bad_maxcov_size2++;
                double rat = (double)msig / max<int64_t>(1, wV);
                if (rat > max_signed_ratio_when_all_s_bad) {
                    max_signed_ratio_when_all_s_bad = rat;
                    max_signed_d_when_all_s_bad = msig;
                }
                if (mdef > 0) {
                    survA_ce++;
                    if (survA_ce <= 3) {
                        cout << "=== SURVIVOR A COUNTEREXAMPLE! n=" << n << " mdef=" << mdef << " mS=" << mS << " wV=" << wV << " ===\n";
                        cout << "w = ["; for (int i = 0; i < n; ++i) cout << nxt.w[i] << (i+1<n?",":""); cout << "]\n";
                        cout << "out = ["; for (int i = 0; i < n; ++i) cout << nxt.out[i] << (i+1<n?",":""); cout << "]\n";
                    }
                }
            }
            double nsc = score(ns);
            double T = 12.0 * (1.0 - (double)step / steps) + 0.3;
            if (nsc >= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nsc - cur_sc) / T)) {
                G = nxt; cur = ns; cur_sc = nsc;
            }
        }
    }
    cout << "\n=== SMOOTH SURVIVOR A SA SUMMARY (450k steps, n=7..16) ===\n";
    cout << "all_s_bad_cnt = " << all_s_bad_cnt << " (|maxS|=1: " << all_s_bad_maxcov_size1
         << ", |maxS|=2: " << all_s_bad_maxcov_size2 << ")\n";
    cout << "survA_ce      = " << survA_ce << "\n";
    cout << "max_signed_ratio_when_all_s_bad = " << max_signed_ratio_when_all_s_bad
         << " (d=" << max_signed_d_when_all_s_bad << ")\n";
    return 0;
}
