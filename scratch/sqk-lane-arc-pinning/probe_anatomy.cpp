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
            int j = __builtin_ctz(m); m &= m - 1;
            g.in[j] |= (1u << i);
        }
    }
}

static inline bool is_source_free(const Digraph &g) {
    for (int i = 0; i < g.n; ++i)
        if (g.in[i] == 0) return false;
    return true;
}

static inline bool is_weakly_connected(const Digraph &g) {
    uint16_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint16_t nb = (g.out[u] | g.in[u]) & ~vis;
        vis |= nb; q |= nb;
    }
    return vis == ((1u << g.n) - 1);
}

static inline void compute_r2(const Digraph &g, uint16_t r2[16], uint16_t r2_inv[16]) {
    for (int i = 0; i < g.n; ++i) r2_inv[i] = 0;
    for (int i = 0; i < g.n; ++i) {
        uint16_t cov = (1u << i) | g.out[i];
        uint16_t m = g.out[i];
        while (m) {
            int j = __builtin_ctz(m); m &= m - 1;
            cov |= g.out[j];
        }
        r2[i] = cov;
        uint16_t c = cov;
        while (c) {
            int j = __builtin_ctz(c); c &= c - 1;
            r2_inv[j] |= (1u << i);
        }
    }
}

static bool dfs_qk(int n, const uint16_t out[16], const uint16_t in[16],
                   const uint16_t r2[16], const uint16_t r2_inv[16],
                   uint16_t all_mask, int k, uint16_t covered, uint16_t avail,
                   uint16_t &chosen_out, uint16_t cur_chosen) {
    uint16_t uncov = all_mask & ~covered;
    if (uncov == 0) { chosen_out = cur_chosen; return true; }
    if (k == 0) return false;
    int best_cnt = 100;
    uint16_t best_cands = 0;
    uint16_t tmp = uncov;
    while (tmp) {
        int u = __builtin_ctz(tmp); tmp &= tmp - 1;
        uint16_t cands = r2_inv[u] & avail;
        int cnt = __builtin_popcount(cands);
        if (cnt == 0) return false;
        if (cnt < best_cnt) {
            best_cnt = cnt; best_cands = cands;
            if (cnt == 1) break;
        }
    }
    uint16_t c = best_cands;
    while (c) {
        int v = __builtin_ctz(c); c &= c - 1;
        uint16_t next_avail = avail & ~((1u << v) | out[v] | in[v]);
        if (dfs_qk(n, out, in, r2, r2_inv, all_mask, k - 1,
                   covered | r2[v], next_avail, chosen_out, cur_chosen | (1u << v)))
            return true;
    }
    return false;
}

static bool has_qk_le(const Digraph &g, int k) {
    uint16_t r2[16], r2_inv[16];
    compute_r2(g, r2, r2_inv);
    uint16_t all_mask = (1u << g.n) - 1;
    uint16_t w = 0;
    return dfs_qk(g.n, g.out, g.in, r2, r2_inv, all_mask, k, 0, all_mask, w, 0);
}

static int gamma_qk(const Digraph &g) {
    uint16_t r2[16], r2_inv[16];
    compute_r2(g, r2, r2_inv);
    uint16_t all_mask = (1u << g.n) - 1;
    uint16_t w = 0;
    for (int k = 1; k <= g.n; ++k)
        if (dfs_qk(g.n, g.out, g.in, r2, r2_inv, all_mask, k, 0, all_mask, w, 0))
            return k;
    return g.n + 1;
}

static bool has_trans_tri(const Digraph &g) {
    for (int u = 0; u < g.n; ++u) {
        uint16_t m = g.out[u];
        while (m) {
            int w = __builtin_ctz(m); m &= m - 1;
            if (g.out[u] & g.out[w]) return true;
        }
    }
    return false;
}

static string fingerprint(const Digraph &g) {
    uint16_t r2[16], r2_inv[16];
    compute_r2(g, r2, r2_inv);
    vector<tuple<int,int,int,int>> sig(g.n);
    for (int i = 0; i < g.n; ++i)
        sig[i] = {__builtin_popcount(g.in[i]), __builtin_popcount(g.out[i]),
                  __builtin_popcount(r2[i]), __builtin_popcount(r2_inv[i])};
    sort(sig.begin(), sig.end());
    ostringstream oss;
    for (auto &[a, b, c, d] : sig) oss << a << "." << b << "." << c << "." << d << ";";
    return oss.str();
}

static void print_info(const Digraph &g, int gam, int del) {
    int arcs = 0, heads = 0, max_in = 0, sinks = 0;
    for (int i = 0; i < g.n; ++i) {
        int di = __builtin_popcount(g.in[i]);
        int do_ = __builtin_popcount(g.out[i]);
        arcs += do_;
        if (di >= 2) heads++;
        if (di > max_in) max_in = di;
        if (do_ == 0) sinks++;
    }
    cout << "  n=" << g.n << " m=" << arcs << " gam=" << gam << " del=" << del
         << " heads=" << heads << " max_in=" << max_in << " sinks=" << sinks
         << " conn=" << is_weakly_connected(g) << " trans=" << has_trans_tri(g) << " |";
    for (int u = 0; u < g.n; ++u) {
        uint16_t m = g.out[u];
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            cout << " " << u << "->" << v;
        }
    }
    cout << "\n";
}

// Mode: 0 = connected diverse, 1 = trans-tri-free, 2 = del >= 3 (either max_in>=3 or heads>=2)
static void sa_targeted(int n, int mode, int restarts, int steps) {
    int h = n / 2;
    mt19937 rng(424242 + n * 733 + mode * 9999);
    set<string> seen;
    vector<tuple<Digraph, int, int>> found;

    auto eval = [&](const Digraph &g, int &gam, int &del, int &nc) -> int {
        if (!is_source_free(g)) return 100000;
        gam = gamma_qk(g);
        del = 0; nc = 0;
        for (int v = 0; v < n; ++v) {
            int di = __builtin_popcount(g.in[v]);
            if (di >= 2) del += di;
        }
        int e = (h - gam) * 50 + (del == 0 ? 30 : 0);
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
            if (mode == 0 && !is_weakly_connected(g)) e += 15;
            if (mode == 1 && has_trans_tri(g)) e += 20;
            if (mode == 2 && del < 3) e += 20;
        } else {
            nc = del;
            if (mode == 1 && has_trans_tri(g)) e += 5;
        }
        return e;
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph g{};
        g.n = n;
        for (int v = 0; v < n; ++v) {
            int u; do { u = rng() % n; } while (u == v);
            g.out[u] |= (1u << v);
        }
        int extra = 1 + (rng() % (n / 2 + 1));
        for (int k = 0; k < extra; ++k) {
            int u = rng() % n, v = rng() % n;
            if (u != v) g.out[u] |= (1u << v);
        }
        compute_in(g);
        int gam = 0, del = 0, nc = 0;
        int cur_e = eval(g, gam, del, nc);
        for (int step = 0; step < steps; ++step) {
            if (cur_e == 0) {
                string fp = fingerprint(g);
                if (seen.insert(fp).second) {
                    found.push_back({g, gam, del});
                }
                if (found.size() >= 15) break;
                // Perturb
                int u = rng() % n, v = rng() % n;
                if (u != v) {
                    g.out[u] ^= (1u << v); compute_in(g);
                    if (!is_source_free(g)) { g.out[u] ^= (1u << v); compute_in(g); }
                    else cur_e = eval(g, gam, del, nc);
                }
                continue;
            }
            Digraph ng = g;
            int mv = rng() % 2;
            if (mv == 0) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                ng.out[u] ^= (1u << v);
            } else {
                int v = rng() % n;
                int di = __builtin_popcount(ng.in[v]);
                if (di == 0) continue;
                int pick = rng() % di;
                int u_old = -1;
                uint16_t m = ng.in[v];
                while (m) { int x = __builtin_ctz(m); m &= m - 1; if (pick-- == 0) { u_old = x; break; } }
                int u_new = rng() % n;
                if (u_new == v || u_new == u_old) continue;
                ng.out[u_old] &= ~(1u << v);
                ng.out[u_new] |= (1u << v);
            }
            compute_in(ng);
            if (!is_source_free(ng)) continue;
            int ngam = 0, ndel = 0, nnc = 0;
            int ne = eval(ng, ngam, ndel, nnc);
            double temp = 15.0 * pow(0.03, (double)step / steps);
            if (ne <= cur_e || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_e - ne) / temp)) {
                g = ng; cur_e = ne; gam = ngam; del = ndel; nc = nnc;
            }
        }
        if (found.size() >= 15) break;
    }
    const char* mname = (mode == 0) ? "connected" : (mode == 1 ? "trans-tri-free" : "del>=3");
    cout << "=== SA n=" << n << " [" << mname << "] found=" << found.size() << " ===\n";
    for (auto &[dg, gm, dl] : found) print_info(dg, gm, dl);
}

int main() {
    auto t0 = chrono::steady_clock::now();
    for (int n : {9, 11, 13}) {
        sa_targeted(n, 0, 120, 1800);
    }
    for (int n : {7, 8, 9, 10, 11, 12, 13}) {
        sa_targeted(n, 1, 100, 1500);
    }
    for (int n : {7, 9, 11, 13}) {
        sa_targeted(n, 2, 100, 1500);
    }
    auto t1 = chrono::steady_clock::now();
    cout << "Elapsed: " << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count() << " ms\n";
    return 0;
}
