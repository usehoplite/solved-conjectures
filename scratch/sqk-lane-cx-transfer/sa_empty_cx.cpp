#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using u32 = uint32_t;

struct Digraph {
    int n = 0;
    u32 out[32] = {};
    u32 in[32] = {};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < 32; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    inline u32 all_mask() const {
        return (n == 32) ? ~0u : ((1u << n) - 1u);
    }
    inline u32 npp(int x) const {
        u32 r = (1u << x) | out[x];
        u32 o = out[x];
        while (o) {
            int y = __builtin_ctz(o);
            o &= o - 1;
            r |= out[y];
        }
        return r;
    }
    inline u32 blockers(int x) const {
        return in[x] & ~npp(x);
    }
};

struct QKFinder {
    const Digraph* D;
    u32 all_m;
    u32 target_mask;
    int count_in_target;
    int total_qk;
    int cap;

    void dfs(int idx, u32 cur, u32 forbid, u32 dom1, u32 dom2) {
        if (count_in_target >= cap) return;
        if (dom2 == all_m) {
            total_qk++;
            if (cur & target_mask) count_in_target++;
            return;
        }
        if (idx == D->n) return;
        u32 rem = ((~0u << idx) & all_m) & ~forbid;
        u32 r1 = rem;
        u32 out1 = 0;
        while (r1) {
            int v = __builtin_ctz(r1);
            r1 &= r1 - 1;
            out1 |= D->out[v];
        }
        u32 out2 = 0;
        u32 r2 = out1;
        while (r2) {
            int v = __builtin_ctz(r2);
            r2 &= r2 - 1;
            out2 |= D->out[v];
        }
        u32 reach2 = dom2 | rem | out1 | out2;
        if ((reach2 & all_m) != all_m) return;

        if (!((forbid >> idx) & 1u)) {
            u32 nd1 = dom1 | (1u << idx) | D->out[idx];
            u32 nd2 = dom2 | nd1;
            u32 o = D->out[idx];
            while (o) {
                int y = __builtin_ctz(o);
                o &= o - 1;
                nd2 |= D->out[y];
            }
            u32 nforb = forbid | (1u << idx) | D->out[idx] | D->in[idx];
            dfs(idx + 1, cur | (1u << idx), nforb, nd1, nd2);
            if (count_in_target >= cap) return;
        }
        dfs(idx + 1, cur, forbid | (1u << idx), dom1, dom2);
    }

    bool has_qk_containing(int u) {
        u32 d1 = (1u << u) | D->out[u];
        u32 d2 = d1;
        u32 o = D->out[u];
        while (o) {
            int y = __builtin_ctz(o);
            o &= o - 1;
            d2 |= D->out[y];
        }
        u32 forb = (1u << u) | D->out[u] | D->in[u];
        target_mask = (1u << u);
        count_in_target = 0;
        total_qk = 0;
        cap = 1;
        dfs(0, (1u << u), forb, d1, d2);
        return count_in_target > 0;
    }
};

std::pair<int, int> eval_cx(const Digraph& D, int x, int cap = 50) {
    u32 B = D.blockers(x);
    u32 T = (1u << x) | B;
    QKFinder f;
    f.D = &D;
    f.all_m = D.all_mask();
    int active = 0;
    u32 t = T;
    while (t) {
        int u = __builtin_ctz(t);
        t &= t - 1;
        if (f.has_qk_containing(u)) active++;
    }
    if (active == 0) return {0, 0};
    f.target_mask = T;
    f.count_in_target = 0;
    f.total_qk = 0;
    f.cap = cap;
    f.dfs(0, 0, 0, 0, 0);
    return {active, f.count_in_target};
}

void print_digraph(const Digraph& D, int x) {
    printf("FOUND C_%d = EMPTY! n=%d\n", x, D.n);
    printf("Arcs: [");
    bool first = true;
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.has_arc(u, v)) {
                if (!first) printf(", ");
                printf("(%d, %d)", u, v);
                first = false;
            }
        }
    }
    printf("]\n");
}

int main() {
    std::mt19937 rng(42);
    long long total_evals = 0;
    bool found = false;

    for (int n : {6, 7, 8, 9, 10, 11, 12, 14}) {
        int min_active_all = 1e9;
        int min_cx_all = 1e9;
        int restarts = (n <= 10) ? 80 : (n <= 12 ? 40 : 20);
        int steps = (n <= 10) ? 600 : (n <= 12 ? 400 : 250);

        for (int r = 0; r < restarts && !found; ++r) {
            Digraph D;
            D.clear(n);
            bool oriented = (r % 2 == 0);
            double p = 0.25 + 0.45 * ((r % 5) / 4.0);
            std::uniform_real_distribution<double> uni(0.0, 1.0);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (oriented) {
                        if (uni(rng) < p) {
                            if (rng() & 1) D.add_arc(u, v);
                            else D.add_arc(v, u);
                        }
                    } else {
                        if (uni(rng) < p) D.add_arc(u, v);
                        if (uni(rng) < p) D.add_arc(v, u);
                    }
                }
            }
            if (r % 3 == 0 && n >= 7) {
                D.add_arc(0, 1); D.rem_arc(1, 0);
                D.add_arc(1, 2); D.rem_arc(2, 1);
                D.add_arc(2, 0); D.rem_arc(0, 2);
                D.add_arc(3, 0); D.rem_arc(0, 3); D.rem_arc(1, 3);
            }

            auto score_fn = [&](const Digraph& G) -> double {
                total_evals++;
                auto [act, cnt] = eval_cx(G, 0, 30);
                if (act == 0) return -1000.0;
                QKFinder f; f.D = &G; f.all_m = G.all_mask();
                int x_in = f.has_qk_containing(0) ? 1 : 0;
                return act * 10.0 + x_in * 5.0 + cnt * 0.2;
            };

            double cur_s = score_fn(D);
            for (int s = 0; s < steps && !found; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool had_uv = D.has_arc(u, v);
                bool had_vu = D.has_arc(v, u);
                int mode = rng() % 3;
                if (oriented) {
                    if (had_uv) {
                        D.rem_arc(u, v);
                        if (mode == 0) D.add_arc(v, u);
                    } else if (had_vu) {
                        D.rem_arc(v, u);
                        if (mode == 0) D.add_arc(u, v);
                    } else {
                        D.add_arc(u, v);
                    }
                } else {
                    if (had_uv) D.rem_arc(u, v);
                    else D.add_arc(u, v);
                }

                double ns = score_fn(D);
                if (ns < -500.0) {
                    print_digraph(D, 0);
                    found = true;
                    break;
                }
                double temp = 2.0 * (1.0 - (double)s / steps) + 0.05;
                if (ns <= cur_s || uni(rng) < std::exp((cur_s - ns) / temp)) {
                    cur_s = ns;
                } else {
                    if (had_uv) D.add_arc(u, v); else D.rem_arc(u, v);
                    if (had_vu) D.add_arc(v, u); else D.rem_arc(v, u);
                }
            }
            auto [act, cnt] = eval_cx(D, 0, 30);
            if (act < min_active_all) min_active_all = act;
            if (cnt < min_cx_all) min_cx_all = cnt;
        }
        printf("n=%2d: min_active_in_{0}UB(0)=%d, min_|C_0|=%d (cum_evals=%lld)\n",
               n, min_active_all, min_cx_all, total_evals);
        fflush(stdout);
    }
    return 0;
}
