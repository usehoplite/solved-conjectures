#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint64_t out[64], in[64], adj[64], reach2[64], in2[64], all_mask;
    void init(int n_) {
        n = n_;
        all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        for (int i = 0; i < n; ++i) out[i] = in[i] = adj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v); in[v] |= (1ULL << u);
        adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
    }
    void remove_pair(int u, int v) {
        out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u);
        out[v] &= ~(1ULL << u); in[u] &= ~(1ULL << v);
        adj[u] &= ~(1ULL << v); adj[v] &= ~(1ULL << u);
    }
    void precompute() {
        for (int i = 0; i < n; ++i) {
            uint64_t r = (1ULL << i) | out[i];
            uint64_t m = out[i];
            while (m) { int u = __builtin_ctzll(m); m &= m - 1; r |= out[u]; }
            reach2[i] = r;
        }
        for (int i = 0; i < n; ++i) in2[i] = 0;
        for (int i = 0; i < n; ++i) {
            uint64_t m = reach2[i];
            while (m) { int v = __builtin_ctzll(m); m &= m - 1; in2[v] |= (1ULL << i); }
        }
    }
    bool has_undir_k3() const {
        for (int u = 0; u < n; ++u) {
            uint64_t m = adj[u] >> (u + 1);
            int v = u + 1;
            while (m) {
                int tz = __builtin_ctzll(m);
                v += tz;
                if (adj[u] & adj[v]) return true;
                m >>= (tz + 1);
                v++;
            }
        }
        return false;
    }
    bool has_undir_k4() const {
        for (int u = 0; u < n; ++u) {
            uint64_t nu = adj[u] & (~0ULL << (u + 1));
            while (nu) {
                int v = __builtin_ctzll(nu); nu &= nu - 1;
                uint64_t common = adj[u] & adj[v] & (~0ULL << (v + 1));
                while (common) {
                    int w = __builtin_ctzll(common); common &= common - 1;
                    if (common & adj[w]) return true;
                }
            }
        }
        return false;
    }
};

// Compute max_{Q in Q(D)} |N^+[Q]| via fast branch-and-bound
struct MaxCovSolver {
    const Digraph& D;
    int best_cov;
    int count_best;
    MaxCovSolver(const Digraph& d) : D(d), best_cov(0), count_best(0) {}

    void extend(uint64_t cov1, uint64_t P) {
        int cur = __builtin_popcountll(cov1);
        if (P == 0) {
            if (cur > best_cov) { best_cov = cur; count_best = 1; }
            else if (cur == best_cov) count_best++;
            return;
        }
        // Upper bound: cov1 | union_{u in P} (u | out[u])
        uint64_t ub = cov1;
        uint64_t tmp = P;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; ub |= (1ULL << u) | D.out[u]; }
        if (__builtin_popcountll(ub) < best_cov) return;

        int v = __builtin_ctzll(P);
        uint64_t vbit = 1ULL << v;
        // Branch 1: include v
        extend(cov1 | vbit | D.out[v], P & ~D.adj[v] & ~vbit);
        // Branch 2: exclude v
        extend(cov1, P & ~vbit);
    }

    void dfs(uint64_t cov1, uint64_t cov2, uint64_t P) {
        if (cov2 == D.all_mask) { extend(cov1, P); return; }
        uint64_t rem = D.all_mask & ~cov2;
        int best_deg = 1000;
        uint64_t best_cands = 0;
        while (rem) {
            int v = __builtin_ctzll(rem); rem &= rem - 1;
            uint64_t cands = P & D.in2[v];
            if (cands == 0) return;
            int deg = __builtin_popcountll(cands);
            if (deg < best_deg) { best_deg = deg; best_cands = cands; if (deg == 1) break; }
        }
        uint64_t c = best_cands;
        while (c) {
            int u = __builtin_ctzll(c); c &= c - 1;
            uint64_t ubit = 1ULL << u;
            dfs(cov1 | ubit | D.out[u], cov2 | D.reach2[u], P & ~D.adj[u] & ~ubit);
            P &= ~ubit;
        }
    }

    pair<int,int> solve() {
        uint64_t cov1 = 0, cov2 = 0, P0 = D.all_mask;
        for (int v = 0; v < D.n; ++v) {
            if (D.in[v] == 0) {
                uint64_t b = 1ULL << v;
                cov1 |= b | D.out[v]; cov2 |= D.reach2[v];
                P0 &= (~D.adj[v] & ~b);
            }
        }
        dfs(cov1, cov2, P0);
        return {best_cov, count_best};
    }
};

int main(int argc, char** argv) {
    string mode = argv[1];
    if (mode == "--fixed") {
        // Read base undirected graph from stdin, minimize max_Q |N^+[Q]|
        int steps = atoi(argv[2]);
        uint64_t seed = strtoull(argv[3], nullptr, 10);
        int n, m;
        cin >> n >> m;
        vector<pair<int,int>> edges(m);
        for (int i = 0; i < m; ++i) cin >> edges[i].first >> edges[i].second;
        auto rng = [&]() -> uint64_t { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; };
        auto rdbl = [&]() -> double { return (rng() >> 11) * (1.0 / 9007199254740992.0); };

        vector<int> dir(m);
        for (int i = 0; i < m; ++i) dir[i] = rng() & 1;
        auto build = [&](const vector<int>& d) {
            Digraph D; D.init(n);
            for (int i = 0; i < m; ++i) {
                if (d[i] == 0) D.add_arc(edges[i].first, edges[i].second);
                else D.add_arc(edges[i].second, edges[i].first);
            }
            D.precompute();
            return D;
        };
        auto eval = [&](const Digraph& D) -> double {
            auto [bc, cnt] = MaxCovSolver(D).solve();
            // Tie-break by fewer max-cov QKs
            return (double)bc + 0.001 * log(1.0 + cnt);
        };
        Digraph curD = build(dir);
        double cur_e = eval(curD), best_e = cur_e;
        vector<int> best_dir = dir;
        int best_bc = (int)floor(best_e);

        for (int step = 0; step < steps; ++step) {
            int idx = rng() % m;
            dir[idx] ^= 1;
            Digraph nxtD = build(dir);
            double e = eval(nxtD);
            double T = 0.5 * pow(0.01, (double)step / steps);
            if (e <= cur_e || rdbl() < exp(-(e - cur_e) / T)) {
                cur_e = e;
                if (e < best_e - 1e-12) { best_e = e; best_dir = dir; best_bc = (int)floor(e); }
            } else {
                dir[idx] ^= 1;
            }
        }
        printf("UNIF_FIXED n=%d m=%d min_max_cov=%d/%d (%.6f) |", n, m, best_bc, n, (double)best_bc / n);
        for (int i = 0; i < m; ++i) {
            if (best_dir[i] == 0) printf(" %d %d", edges[i].first, edges[i].second);
            else printf(" %d %d", edges[i].second, edges[i].first);
        }
        printf("\n");
        return 0;
    }

    if (mode == "--free") {
        int n = atoi(argv[2]);
        int max_omega = atoi(argv[3]); // 2 or 3
        int steps = atoi(argv[4]);
        uint64_t seed = strtoull(argv[5], nullptr, 10);
        auto rng = [&]() -> uint64_t { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; };
        auto rdbl = [&]() -> double { return (rng() >> 11) * (1.0 / 9007199254740992.0); };

        Digraph cur; cur.init(n);
        for (int i = 0; i < n; ++i) cur.add_arc(i, (i + 1) % n);
        cur.precompute();
        auto eval = [&](const Digraph& D) -> double {
            auto [bc, cnt] = MaxCovSolver(D).solve();
            return (double)bc + 0.001 * log(1.0 + cnt);
        };
        double cur_e = eval(cur), best_e = cur_e;
        Digraph best_D = cur;
        int best_bc = (int)floor(best_e);

        for (int step = 0; step < steps; ++step) {
            Digraph nxt = cur;
            int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
            bool uv = (nxt.out[u] >> v) & 1ULL, vu = (nxt.out[v] >> u) & 1ULL;
            int cs = uv ? 1 : (vu ? 2 : 0);
            int ns = (cs + 1 + (rng() % 2)) % 3;
            nxt.remove_pair(u, v);
            if (ns == 1) nxt.add_arc(u, v);
            else if (ns == 2) nxt.add_arc(v, u);
            if (max_omega == 2 && nxt.has_undir_k3()) continue;
            if (max_omega == 3 && nxt.has_undir_k4()) continue;
            nxt.precompute();
            double e = eval(nxt);
            double T = 0.5 * pow(0.01, (double)step / steps);
            if (e <= cur_e || rdbl() < exp(-(e - cur_e) / T)) {
                cur = nxt; cur_e = e;
                if (e < best_e - 1e-12) { best_e = e; best_D = cur; best_bc = (int)floor(e); }
            }
        }
        int m_arcs = 0; for (int u = 0; u < n; ++u) m_arcs += __builtin_popcountll(best_D.out[u]);
        printf("UNIF_FREE omega<=%d n=%2d arcs=%3d min_max_cov=%2d/%2d (%.6f) |", max_omega, n, m_arcs, best_bc, n, (double)best_bc / n);
        for (int u = 0; u < n; ++u) {
            uint64_t m = best_D.out[u];
            while (m) { int v = __builtin_ctzll(m); m &= m - 1; printf(" %d %d", u, v); }
        }
        printf("\n");
        return 0;
    }
    return 0;
}
