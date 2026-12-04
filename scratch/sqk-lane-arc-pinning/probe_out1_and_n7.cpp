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

static inline bool is_strongly_connected(const Digraph &g) {
    uint16_t all_mask = (1u << g.n) - 1;
    uint16_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint16_t nb = g.out[u] & ~vis;
        vis |= nb; q |= nb;
    }
    if (vis != all_mask) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint16_t nb = g.in[u] & ~vis;
        vis |= nb; q |= nb;
    }
    return vis == all_mask;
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

static void search_single_arc_out1(int n, int restarts, int steps) {
    mt19937 rng(314159 + n * 997);
    for (int r = 0; r < restarts; ++r) {
        Digraph g{};
        g.n = n;
        g.out[1] = (1u << 2);
        g.out[0] |= (1u << 1);
        g.out[3] |= (1u << 1);
        for (int v = 0; v < n; ++v) {
            if (v == 1 || v == 2) continue;
            int u; do { u = rng() % n; } while (u == v || u == 1);
            g.out[u] |= (1u << v);
        }
        int extra = rng() % (2 * n);
        for (int k = 0; k < extra; ++k) {
            int u = rng() % n, v = rng() % n;
            if (u == 1 || u == v) continue;
            g.out[u] |= (1u << v);
        }
        compute_in(g);

        auto eval = [&](const Digraph &dg, int &g1, int &g2) -> int {
            if (!is_source_free(dg)) return 10000;
            if (dg.out[1] != (1u << 2)) return 10000;
            if (!(dg.out[0] & (1u << 1)) || __builtin_popcount(dg.in[1]) < 2) return 10000;
            g1 = gamma_qk(dg);
            Digraph h = dg;
            h.out[0] ^= (1u << 1);
            h.in[1] ^= (1u << 0);
            g2 = gamma_qk(h);
            if (g2 < g1) return 0;
            return 100 + (g2 - g1) * 30 - g1 * 2;
        };

        int g1 = 0, g2 = 0;
        int cur_e = eval(g, g1, g2);
        for (int step = 0; step < steps; ++step) {
            if (cur_e == 0) {
                cout << "  FOUND single-arc out1! n=" << n << " gamma(D)=" << g1
                     << " gamma(D-0->1)=" << g2 << " indeg(1)=" << __builtin_popcount(g.in[1])
                     << " | arcs:";
                print_arcs(g);
                cout << "\n";
                return;
            }
            Digraph ng = g;
            int u = rng() % n, v = rng() % n;
            if (u == 1 || u == v || (u == 0 && v == 1)) continue;
            ng.out[u] ^= (1u << v);
            compute_in(ng);
            if (!is_source_free(ng) || __builtin_popcount(ng.in[1]) < 2) continue;
            int ng1 = 0, ng2 = 0;
            int ne = eval(ng, ng1, ng2);
            double temp = 10.0 * pow(0.05, (double)step / steps);
            if (ne <= cur_e || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_e - ne) / temp)) {
                g = ng; cur_e = ne; g1 = ng1; g2 = ng2;
            }
        }
    }
    cout << "  NONE found for single-arc out1 n=" << n << "\n";
}

static void search_sc_tight(int n, int restarts, int steps) {
    int h = n / 2;
    mt19937 rng(271828 + n * 409);

    auto eval = [&](const Digraph &g, int &gam, int &del, int &nc, bool &sc) -> int {
        if (!is_source_free(g)) return 100000;
        gam = gamma_qk(g);
        sc = is_strongly_connected(g);
        del = 0; nc = 0;
        for (int v = 0; v < n; ++v) {
            int din = __builtin_popcount(g.in[v]);
            if (din >= 2) del += din;
        }
        int e = (h - gam) * 50 + (sc ? 0 : 40) + (del == 0 ? 30 : 0);
        if (gam == h && del > 0) {
            Digraph tmp = g;
            for (int v = 0; v < n; ++v) {
                if (__builtin_popcount(g.in[v]) < 2) continue;
                uint16_t m = g.in[v];
                while (m) {
                    int u = __builtin_ctz(m); m &= m - 1;
                    tmp.out[u] ^= (1u << v); tmp.in[v] ^= (1u << u);
                    if (!has_qk_le(tmp, gam - 1)) nc++;
                    tmp.out[u] ^= (1u << v); tmp.in[v] ^= (1u << u);
                }
            }
            e += nc * 10;
        }
        return e;
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph g{};
        g.n = n;
        for (int i = 0; i < n; ++i) g.out[i] |= (1u << ((i + 1) % n));
        for (int k = 0; k < 2; ++k) {
            int u = rng() % n, v = rng() % n;
            if (u != v) g.out[u] |= (1u << v);
        }
        compute_in(g);
        int gam = 0, del = 0, nc = 0; bool sc = false;
        int cur_e = eval(g, gam, del, nc, sc);
        for (int step = 0; step < steps; ++step) {
            if (cur_e == 0) {
                cout << "  FOUND SC tight arc-critical! n=" << n << " gamma=" << gam
                     << " del=" << del << " | arcs:";
                print_arcs(g);
                cout << "\n";
                return;
            }
            Digraph ng = g;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            ng.out[u] ^= (1u << v);
            compute_in(ng);
            if (!is_source_free(ng)) continue;
            int ngam = 0, ndel = 0, nnc = 0; bool nsc = false;
            int ne = eval(ng, ngam, ndel, nnc, nsc);
            double temp = 15.0 * pow(0.03, (double)step / steps);
            if (ne <= cur_e || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_e - ne) / temp)) {
                g = ng; cur_e = ne; gam = ngam; del = ndel; nc = nnc; sc = nsc;
            }
        }
    }
    cout << "  NONE found for SC tight arc-critical n=" << n << "\n";
}

int main() {
    auto t0 = chrono::steady_clock::now();
    cout << "=== Test A: SINGLE-ARC criticality for outdeg(v)=1, indeg(v)>=2 ===\n";
    for (int n = 5; n <= 14; ++n) {
        search_single_arc_out1(n, 100, 1500);
    }
    cout << "=== Test B: Strongly Connected tight arc-critical ===\n";
    for (int n = 7; n <= 13; ++n) {
        search_sc_tight(n, 120, 2000);
    }
    auto t1 = chrono::steady_clock::now();
    cout << "Total elapsed: "
         << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count() << " ms\n";
    return 0;
}
