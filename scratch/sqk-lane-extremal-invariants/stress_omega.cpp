#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <unordered_set>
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
    bool has_clique_of_size(int k) const {
        // Recursive check if adj has clique of size k
        auto dfs = [&](auto&& self, uint64_t P, int need) -> bool {
            if (need == 0) return true;
            if (__builtin_popcountll(P) < need) return false;
            while (P) {
                int v = __builtin_ctzll(P);
                P &= ~(1ULL << v);
                if (self(self, P & adj[v], need - 1)) return true;
                if (__builtin_popcountll(P) < need) return false;
            }
            return false;
        };
        return dfs(dfs, all_mask, k);
    }
};

struct QKEnumerator {
    const Digraph& D;
    vector<uint64_t> covs;
    unordered_set<uint64_t> seen;
    size_t limit;
    QKEnumerator(const Digraph& d, size_t lim = 100000) : D(d), limit(lim) {}
    void extend_max_indep(uint64_t cov1, uint64_t P, uint64_t X) {
        if (covs.size() >= limit) return;
        if (P == 0 && X == 0) {
            if (seen.insert(cov1).second) covs.push_back(cov1);
            return;
        }
        if (P == 0) return;
        uint64_t PX = P | X;
        int pivot = -1, best_cnt = -1;
        uint64_t tmp = PX;
        while (tmp) {
            int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
            int cnt = __builtin_popcountll(P & ~D.adj[u] & ~(1ULL << u));
            if (cnt > best_cnt) { best_cnt = cnt; pivot = u; }
        }
        uint64_t cands = P & (D.adj[pivot] | (1ULL << pivot));
        while (cands) {
            int v = __builtin_ctzll(cands); cands &= cands - 1;
            uint64_t vbit = 1ULL << v;
            uint64_t na = ~D.adj[v] & ~vbit;
            extend_max_indep(cov1 | vbit | D.out[v], P & na, X & na);
            P &= ~vbit; X |= vbit;
            if (covs.size() >= limit) return;
        }
    }
    void dfs(uint64_t cov1, uint64_t cov2, uint64_t P, uint64_t X) {
        if (covs.size() >= limit) return;
        if (cov2 == D.all_mask) { extend_max_indep(cov1, P, X); return; }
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
            uint64_t na = ~D.adj[u] & ~ubit;
            dfs(cov1 | ubit | D.out[u], cov2 | D.reach2[u], P & na, X & na);
            P &= ~ubit; X |= ubit;
            if (covs.size() >= limit) return;
        }
    }
    void run() {
        uint64_t cov1 = 0, cov2 = 0, P0 = D.all_mask;
        for (int v = 0; v < D.n; ++v) {
            if (D.in[v] == 0) {
                uint64_t b = 1ULL << v;
                cov1 |= b | D.out[v]; cov2 |= D.reach2[v];
                P0 &= (~D.adj[v] & ~b);
            }
        }
        dfs(cov1, cov2, P0, 0);
    }
};

double solve_val(const Digraph& D) {
    QKEnumerator en(D, 80000);
    en.run();
    int m0 = (int)en.covs.size();
    vector<int> idx(m0); iota(idx.begin(), idx.end(), 0);
    sort(idx.begin(), idx.end(), [&](int a, int b) {
        int pa = __builtin_popcountll(en.covs[a]), pb = __builtin_popcountll(en.covs[b]);
        return pa != pb ? pa > pb : en.covs[a] > en.covs[b];
    });
    vector<uint64_t> covs;
    for (int id : idx) {
        uint64_t c = en.covs[id];
        bool dom = false;
        for (uint64_t ec : covs) if ((c & ec) == c) { dom = true; break; }
        if (!dom) covs.push_back(c);
    }
    if (!covs.empty() && covs[0] == D.all_mask) return 1.0;

    int n = D.n, m = (int)covs.size();
    vector<int> basis(n);
    vector<vector<double>> Binv(n, vector<double>(n, 0.0));
    vector<double> xB(n, 1.0);
    for (int i = 0; i < n; ++i) { basis[i] = m + n + i; Binv[i][i] = 1.0; }

    auto col_cost = [&](int col, int phase) -> double {
        if (phase == 1) return (col >= m + n) ? 1.0 : 0.0;
        return (col < m) ? 1.0 : 0.0;
    };
    auto solve_phase = [&](int phase) -> bool {
        const double EPS = 1e-10;
        vector<double> pi(n), d(n);
        for (int iter = 0; iter < 15000; ++iter) {
            for (int j = 0; j < n; ++j) {
                double s = 0.0;
                for (int i = 0; i < n; ++i) s += col_cost(basis[i], phase) * Binv[i][j];
                pi[j] = s;
            }
            int enter = -1; double best_rc = -EPS;
            bool bland = (iter > 200);
            for (int j = 0; j < m; ++j) {
                uint64_t mask = covs[j]; double dot = 0.0;
                while (mask) { int r = __builtin_ctzll(mask); mask &= mask - 1; dot += pi[r]; }
                double rc = col_cost(j, phase) - dot;
                if (rc < -EPS) { if (bland) { enter = j; break; } if (rc < best_rc) { best_rc = rc; enter = j; } }
            }
            if (enter == -1 || !bland) {
                for (int i = 0; i < n; ++i) {
                    if (pi[i] < -EPS) {
                        if (bland) { enter = m + i; break; }
                        if (pi[i] < best_rc) { best_rc = pi[i]; enter = m + i; }
                    }
                }
            }
            if (enter == -1) return true;
            for (int i = 0; i < n; ++i) {
                double s = 0.0;
                if (enter < m) {
                    uint64_t mask = covs[enter];
                    while (mask) { int r = __builtin_ctzll(mask); mask &= mask - 1; s += Binv[i][r]; }
                } else s = -Binv[i][enter - m];
                d[i] = s;
            }
            int leave = -1; double min_ratio = 1e300;
            for (int i = 0; i < n; ++i) {
                if (d[i] > EPS) {
                    double ratio = xB[i] / d[i];
                    if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && (leave == -1 || basis[i] < basis[leave]))) {
                        min_ratio = ratio; leave = i;
                    }
                }
            }
            if (leave == -1) return false;
            double inv_piv = 1.0 / d[leave];
            for (int j = 0; j < n; ++j) Binv[leave][j] *= inv_piv;
            xB[leave] *= inv_piv;
            for (int i = 0; i < n; ++i) {
                if (i == leave) continue;
                double fac = d[i];
                if (fabs(fac) < 1e-15) continue;
                for (int j = 0; j < n; ++j) Binv[i][j] -= fac * Binv[leave][j];
                xB[i] -= fac * xB[leave];
                if (xB[i] < 0 && xB[i] > -1e-12) xB[i] = 0.0;
            }
            basis[leave] = enter;
        }
        return false;
    };
    if (!solve_phase(1)) return 2.0;
    for (int i = 0; i < n; ++i) {
        if (basis[i] >= m + n) {
            int enter = -1; double best_d = 0.0;
            for (int j = 0; j < m + n; ++j) {
                bool in_b = false; for (int k = 0; k < n; ++k) if (basis[k] == j) { in_b = true; break; }
                if (in_b) continue;
                double s = 0.0;
                if (j < m) { uint64_t mask = covs[j]; while (mask) { int r = __builtin_ctzll(mask); mask &= mask - 1; s += Binv[i][r]; } }
                else s = -Binv[i][j - m];
                if (fabs(s) > fabs(best_d)) { best_d = s; enter = j; }
            }
            if (enter != -1 && fabs(best_d) > 1e-9) {
                vector<double> d(n, 0.0);
                for (int r = 0; r < n; ++r) {
                    if (enter < m) { uint64_t mask = covs[enter]; while (mask) { int k = __builtin_ctzll(mask); mask &= mask - 1; d[r] += Binv[r][k]; } }
                    else d[r] = -Binv[r][enter - m];
                }
                double inv_piv = 1.0 / d[i];
                for (int j = 0; j < n; ++j) Binv[i][j] *= inv_piv;
                xB[i] *= inv_piv;
                for (int r = 0; r < n; ++r) {
                    if (r == i) continue;
                    double fac = d[r];
                    for (int j = 0; j < n; ++j) Binv[r][j] -= fac * Binv[i][j];
                    xB[r] -= fac * xB[i];
                }
                basis[i] = enter;
            }
        }
    }
    if (!solve_phase(2)) return 2.0;
    double obj = 0.0;
    for (int i = 0; i < n; ++i) if (basis[i] < m) obj += xB[i];
    return 1.0 / obj;
}

int main(int argc, char** argv) {
    string mode = argv[1];
    if (mode == "--omega4") {
        int n = atoi(argv[2]);
        int steps = atoi(argv[3]);
        uint64_t seed = strtoull(argv[4], nullptr, 10);
        auto rng = [&]() -> uint64_t { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; };
        auto rdbl = [&]() -> double { return (rng() >> 11) * (1.0 / 9007199254740992.0); };

        // Start from random Turan T(n, 4) orientation
        Digraph cur; cur.init(n);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((u % 4) != (v % 4)) {
                    if (rng() & 1) cur.add_arc(u, v); else cur.add_arc(v, u);
                }
        cur.precompute();
        double cur_val = solve_val(cur), best_val = cur_val;
        Digraph best_D = cur;
        for (int step = 0; step < steps; ++step) {
            Digraph nxt = cur;
            int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
            bool uv = (nxt.out[u] >> v) & 1ULL, vu = (nxt.out[v] >> u) & 1ULL;
            int cs = uv ? 1 : (vu ? 2 : 0);
            int ns = (cs + 1 + (rng() % 2)) % 3;
            nxt.remove_pair(u, v);
            if (ns == 1) nxt.add_arc(u, v);
            else if (ns == 2) nxt.add_arc(v, u);
            if (nxt.has_clique_of_size(5)) continue;
            nxt.precompute();
            double val = solve_val(nxt);
            if (val > 1.5) continue;
            double T = 0.04 * pow(0.002, (double)step / steps);
            if (val <= cur_val || rdbl() < exp(-(val - cur_val) / T)) {
                cur = nxt; cur_val = val;
                if (cur_val < best_val - 1e-12) { best_val = cur_val; best_D = cur; }
            }
        }
        int arcs = 0; for (int u = 0; u < n; ++u) arcs += __builtin_popcountll(best_D.out[u]);
        printf("SA_OMEGA<=4 n=%2d best_val=%.10f (bound=0.6250) arcs=%3d\n", n, best_val, arcs);
        return 0;
    }

    if (mode == "--tourn") {
        int n = atoi(argv[2]);
        int trials = atoi(argv[3]);
        uint64_t seed = strtoull(argv[4], nullptr, 10);
        auto rng = [&]() -> uint64_t { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; };
        double min_v = 2.0;
        for (int t = 0; t < trials; ++t) {
            Digraph D; D.init(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
            D.precompute();
            double v = solve_val(D);
            if (v < min_v) min_v = v;
        }
        printf("TOURN_RAND n=%2d trials=%d min_val=%.10f ((n+1)/(2n)=%.10f)\n",
               n, trials, min_v, (double)(n + 1) / (2.0 * n));
        return 0;
    }
    return 0;
}
