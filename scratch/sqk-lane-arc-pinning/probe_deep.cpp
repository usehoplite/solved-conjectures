#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint16_t out[16];
    uint16_t in[16];
};

static inline void compute_in(Digraph &g) {
    for (int i = 0; i < g.n; ++i) g.in[i] = 0;
    for (int i = 0; i < g.n; ++i) {
        uint16_t m = g.out[i];
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            g.in[j] |= (1u << i);
        }
    }
}

static inline bool is_source_free(const Digraph &g) {
    for (int i = 0; i < g.n; ++i)
        if (g.in[i] == 0) return false;
    return true;
}

static inline void compute_r2(const Digraph &g, uint16_t r2[16], uint16_t r2_inv[16]) {
    for (int i = 0; i < g.n; ++i) r2_inv[i] = 0;
    for (int i = 0; i < g.n; ++i) {
        uint16_t cov = (1u << i) | g.out[i];
        uint16_t m = g.out[i];
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            cov |= g.out[j];
        }
        r2[i] = cov;
        uint16_t c = cov;
        while (c) {
            int j = __builtin_ctz(c);
            c &= c - 1;
            r2_inv[j] |= (1u << i);
        }
    }
}

static bool dfs_qk(int n, const uint16_t out[16], const uint16_t in[16],
                   const uint16_t r2[16], const uint16_t r2_inv[16],
                   uint16_t all_mask, int k, uint16_t covered, uint16_t avail,
                   uint16_t &chosen_out, uint16_t cur_chosen) {
    uint16_t uncov = all_mask & ~covered;
    if (uncov == 0) {
        chosen_out = cur_chosen;
        return true;
    }
    if (k == 0) return false;

    int best_cnt = 100;
    uint16_t best_cands = 0;
    uint16_t tmp = uncov;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        uint16_t cands = r2_inv[u] & avail;
        int cnt = __builtin_popcount(cands);
        if (cnt == 0) return false;
        if (cnt < best_cnt) {
            best_cnt = cnt;
            best_cands = cands;
            if (cnt == 1) break;
        }
    }

    uint16_t c = best_cands;
    while (c) {
        int v = __builtin_ctz(c);
        c &= c - 1;
        uint16_t next_avail = avail & ~((1u << v) | out[v] | in[v]);
        if (dfs_qk(n, out, in, r2, r2_inv, all_mask, k - 1,
                   covered | r2[v], next_avail, chosen_out, cur_chosen | (1u << v))) {
            return true;
        }
    }
    return false;
}

static bool has_qk_le(const Digraph &g, int k, uint16_t *witness = nullptr) {
    uint16_t r2[16], r2_inv[16];
    compute_r2(g, r2, r2_inv);
    uint16_t all_mask = (1u << g.n) - 1;
    uint16_t w = 0;
    bool ok = dfs_qk(g.n, g.out, g.in, r2, r2_inv, all_mask, k, 0, all_mask, w, 0);
    if (ok && witness) *witness = w;
    return ok;
}

static int gamma_qk(const Digraph &g) {
    uint16_t r2[16], r2_inv[16];
    compute_r2(g, r2, r2_inv);
    uint16_t all_mask = (1u << g.n) - 1;
    uint16_t w = 0;
    for (int k = 1; k <= g.n; ++k) {
        if (dfs_qk(g.n, g.out, g.in, r2, r2_inv, all_mask, k, 0, all_mask, w, 0))
            return k;
    }
    return g.n + 1;
}

static void print_arcs(const Digraph &g) {
    for (int u = 0; u < g.n; ++u) {
        uint16_t m = g.out[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            cout << " " << u << "->" << v;
        }
    }
}

static void search_out1_in2(int n, bool full_crit, bool tight, int restarts, int steps) {
    mt19937 rng(77777 + n * 131 + (full_crit ? 10 : 0) + (tight ? 100 : 0));
    int h = n / 2;

    auto eval = [&](const Digraph &g, int &gam_out, int &bad_v0_out, int &bad_all_out) -> int {
        if (!is_source_free(g)) return 100000;
        if (__builtin_popcount(g.out[0]) != 1) return 100000;
        if (__builtin_popcount(g.in[0]) < 2) return 100000;
        int gam = gamma_qk(g);
        gam_out = gam;
        int bad_v0 = 0, bad_all = 0;
        Digraph tmp = g;
        uint16_t m0 = g.in[0];
        while (m0) {
            int u = __builtin_ctz(m0);
            m0 &= m0 - 1;
            tmp.out[u] ^= 1u;
            tmp.in[0] ^= (1u << u);
            if (!has_qk_le(tmp, gam - 1)) bad_v0++;
            tmp.out[u] ^= 1u;
            tmp.in[0] ^= (1u << u);
        }
        bad_v0_out = bad_v0;
        if (full_crit) {
            for (int v = 0; v < n; ++v) {
                if (__builtin_popcount(g.in[v]) < 2) continue;
                uint16_t m = g.in[v];
                while (m) {
                    int u = __builtin_ctz(m);
                    m &= m - 1;
                    tmp.out[u] ^= (1u << v);
                    tmp.in[v] ^= (1u << u);
                    if (!has_qk_le(tmp, gam - 1)) bad_all++;
                    tmp.out[u] ^= (1u << v);
                    tmp.in[v] ^= (1u << u);
                }
            }
        }
        bad_all_out = bad_all;

        int e = bad_v0 * 25;
        if (full_crit) e += bad_all * 10;
        if (tight) e += (h - gam) * 40;
        else if (gam < 3) e += (3 - gam) * 30;
        return e;
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph g{};
        g.n = n;
        g.out[0] = (1u << 1);
        g.out[2] |= (1u << 0);
        g.out[3] |= (1u << 0);
        for (int v = 1; v < n; ++v) {
            int u;
            do { u = rng() % n; } while (u == v || u == 0);
            if (v == 1 && (rng() % 2 == 0)) continue;
            g.out[u] |= (1u << v);
        }
        int extra = rng() % n;
        for (int k = 0; k < extra; ++k) {
            int u = 1 + rng() % (n - 1);
            int v = rng() % n;
            if (u != v) g.out[u] |= (1u << v);
        }
        compute_in(g);

        int gam = 0, bv0 = 0, ball = 0;
        int cur_e = eval(g, gam, bv0, ball);
        for (int step = 0; step < steps; ++step) {
            if (cur_e == 0) {
                cout << "  FOUND out1_in2! n=" << n << " gamma=" << gam
                     << " full_crit=" << full_crit << " tight=" << tight
                     << " indeg(0)=" << __builtin_popcount(g.in[0]) << " | arcs:";
                print_arcs(g);
                cout << "\n";
                return;
            }
            Digraph ng = g;
            int u = 1 + rng() % (n - 1);
            int v = rng() % n;
            if (u == v) continue;
            ng.out[u] ^= (1u << v);
            compute_in(ng);
            if (!is_source_free(ng) || __builtin_popcount(ng.in[0]) < 2) continue;

            int ngam = 0, nbv0 = 0, nball = 0;
            int ne = eval(ng, ngam, nbv0, nball);
            double temp = 12.0 * pow(0.03, (double)step / steps);
            if (ne <= cur_e || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_e - ne) / temp)) {
                g = ng;
                cur_e = ne;
                gam = ngam; bv0 = nbv0; ball = nball;
            }
        }
    }
    cout << "  NONE found for out1_in2 n=" << n << " full_crit=" << full_crit << " tight=" << tight << "\n";
}

static void search_even_tight(int n, int restarts, int steps) {
    int h = n / 2;
    mt19937 rng(99991 + n * 557);

    auto eval = [&](const Digraph &g, int &gam_out, int &del_out, int &nc_out) -> int {
        if (!is_source_free(g)) return 100000;
        int gam = gamma_qk(g);
        gam_out = gam;
        int del = 0, nc = 0;
        for (int v = 0; v < n; ++v) {
            int din = __builtin_popcount(g.in[v]);
            if (din >= 2) del += din;
        }
        del_out = del;
        if (gam < h) {
            nc_out = del;
            return (h - gam) * 60 + (del == 0 ? 30 : 0);
        }
        if (del == 0) {
            nc_out = 0;
            return 30;
        }
        Digraph tmp = g;
        for (int v = 0; v < n; ++v) {
            if (__builtin_popcount(g.in[v]) < 2) continue;
            uint16_t m = g.in[v];
            while (m) {
                int u = __builtin_ctz(m);
                m &= m - 1;
                tmp.out[u] ^= (1u << v);
                tmp.in[v] ^= (1u << u);
                if (!has_qk_le(tmp, gam - 1)) nc++;
                tmp.out[u] ^= (1u << v);
                tmp.in[v] ^= (1u << u);
            }
        }
        nc_out = nc;
        return nc * 12;
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph g{};
        g.n = n;
        for (int i = 0; i < n; i += 2) {
            g.out[i] |= (1u << (i + 1));
            g.out[i + 1] |= (1u << i);
        }
        if (r % 3 == 1 && n >= 8) {
            for (int i = 0; i < n; ++i) g.out[i] = 0;
            for (int i = 0; i < n; i += 4) {
                int sz = min(4, n - i);
                for (int j = 0; j < sz; ++j)
                    g.out[i + j] |= (1u << (i + (j + 1) % sz));
            }
        } else if (r % 3 == 2) {
            for (int i = 0; i < n; ++i) g.out[i] = 0;
            for (int v = 0; v < n; ++v) {
                int u; do { u = rng() % n; } while (u == v);
                g.out[u] |= (1u << v);
            }
        }
        for (int k = 0; k < 2; ++k) {
            int u = rng() % n, v = rng() % n;
            if (u != v) g.out[u] |= (1u << v);
        }
        compute_in(g);

        int gam = 0, del = 0, nc = 0;
        int cur_e = eval(g, gam, del, nc);
        for (int step = 0; step < steps; ++step) {
            if (cur_e == 0) {
                cout << "  FOUND EVEN-n tight arc-critical! n=" << n << " gamma=" << gam
                     << " del=" << del << " | arcs:";
                print_arcs(g);
                cout << "\n";
                return;
            }
            Digraph ng = g;
            int mv = rng() % 3;
            if (mv == 0) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                ng.out[u] ^= (1u << v);
            } else if (mv == 1) {
                int v = rng() % n;
                int din = __builtin_popcount(ng.in[v]);
                if (din == 0) continue;
                int pick = rng() % din;
                int u_old = -1;
                uint16_t m = ng.in[v];
                while (m) {
                    int x = __builtin_ctz(m);
                    m &= m - 1;
                    if (pick-- == 0) { u_old = x; break; }
                }
                int u_new = rng() % n;
                if (u_new == v || u_new == u_old) continue;
                ng.out[u_old] &= ~(1u << v);
                ng.out[u_new] |= (1u << v);
            } else {
                int u1 = rng() % n, v1 = rng() % n;
                int u2 = rng() % n, v2 = rng() % n;
                if (u1 == v1 || u2 == v2) continue;
                ng.out[u1] ^= (1u << v1);
                ng.out[u2] ^= (1u << v2);
            }
            compute_in(ng);
            if (!is_source_free(ng)) continue;
            int ngam = 0, ndel = 0, nnc = 0;
            int ne = eval(ng, ngam, ndel, nnc);
            double temp = 18.0 * pow(0.02, (double)step / steps);
            if (ne <= cur_e || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_e - ne) / temp)) {
                g = ng;
                cur_e = ne;
                gam = ngam; del = ndel; nc = nnc;
            }
        }
    }
    cout << "  NONE found for EVEN-n tight arc-critical n=" << n << " (" << restarts << "x" << steps << ")\n";
}

int main() {
    auto t0 = chrono::steady_clock::now();
    cout << "=== Test 1: Out-degree-1 with in-degree>=2 (non-tight allowed!) ===\n";
    for (int n = 5; n <= 12; ++n) {
        search_out1_in2(n, false, false, 60, 1500);
    }
    cout << "=== Test 1b: Out-degree-1 with in-degree>=2 (FULL arc-critical, non-tight allowed) ===\n";
    for (int n = 5; n <= 12; ++n) {
        search_out1_in2(n, true, false, 60, 1500);
    }
    cout << "=== Test 2: EVEN-n tight arc-critical non-functional ===\n";
    for (int n : {8, 10, 12}) {
        search_even_tight(n, 200, 2500);
    }
    auto t1 = chrono::steady_clock::now();
    cout << "Total elapsed: "
         << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count() << " ms\n";
    return 0;
}
