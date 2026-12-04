#include <bits/stdc++.h>
using namespace std;

// Fast bitset-based evaluator for oriented SF digraphs up to N <= 64
struct Digraph {
    int n;
    uint64_t out[64], in[64];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    inline void add(int u, int v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); }
    inline void rem(int u, int v) { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
    inline bool has(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

struct EvalResult {
    int score;
    int thm21_def;
    int hitcap_fail;
    int cleandom_fail;
    int domv_fail;
    int dmin_in, dmax_in, dmin_out, dmax_out;
};

// Peeling order modes: 0=min_dout_R, 1=max_dout_R, 2=min_id, 3=max_id
EvalResult evaluate(const Digraph& g, bool check_even_dom) {
    int n = g.n;
    int e = (n % 2 == 0) ? 1 : 0;
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);

    EvalResult res{0, 0, 0, 0, 0, 100, 0, 100, 0};
    for (int i = 0; i < n; ++i) {
        int di = __builtin_popcountll(g.in[i]);
        int do_ = __builtin_popcountll(g.out[i]);
        res.dmin_in = min(res.dmin_in, di);
        res.dmax_in = max(res.dmax_in, di);
        res.dmin_out = min(res.dmin_out, do_);
        res.dmax_out = max(res.dmax_out, do_);
        if (di == 0) res.score += 1000;
        if (do_ == 0) res.score += 1000;
    }

    if (check_even_dom && e == 1) {
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                if (i != j && g.in[i] == g.in[j] && (g.out[i] & ~g.out[j]) == 0) {
                    res.domv_fail++;
                }
            }
        }
    }

    for (int v = 0; v < n; ++v) {
        int dv = __builtin_popcountll(g.out[v]);
        uint64_t Npv = g.out[v] | (1ULL << v);
        uint64_t H0 = all & ~Npv;

        for (int mode = 0; mode < 4; ++mode) {
            uint64_t R = H0;
            uint64_t Q0 = 0, P0 = 0, Srem = 0, Icov = 0;
            while (true) {
                // Find sources in R
                uint64_t srcs = 0;
                uint64_t tmp = R;
                while (tmp) {
                    int u = __builtin_ctzll(tmp);
                    tmp &= tmp - 1;
                    if ((g.in[u] & R) == 0) srcs |= (1ULL << u);
                }
                if (!srcs) break;

                // First peel any isolated sources in R
                uint64_t noniso = 0;
                tmp = srcs;
                while (tmp) {
                    int u = __builtin_ctzll(tmp);
                    tmp &= tmp - 1;
                    if ((g.out[u] & R) == 0) {
                        R &= ~(1ULL << u);
                        if (g.in[u] & P0) Icov |= (1ULL << u);
                        else Srem |= (1ULL << u);
                    } else {
                        noniso |= (1ULL << u);
                    }
                }
                if (!noniso) continue;

                // Pick one non-isolated source according to mode
                int pick = -1;
                int best_val = (mode == 0 || mode == 2) ? 1000000 : -1;
                tmp = noniso;
                while (tmp) {
                    int u = __builtin_ctzll(tmp);
                    tmp &= tmp - 1;
                    int val = (mode == 0 || mode == 1) ? __builtin_popcountll(g.out[u] & R) : u;
                    if ((mode == 0 || mode == 2) ? (val < best_val) : (val > best_val)) {
                        best_val = val;
                        pick = u;
                    }
                }
                Q0 |= (1ULL << pick);
                uint64_t cov = g.out[pick] & R;
                P0 |= cov;
                R &= ~((1ULL << pick) | cov);
            }

            int q0 = __builtin_popcountll(Q0);
            int p0 = __builtin_popcountll(P0);
            int srem = __builtin_popcountll(Srem);
            int icov = __builtin_popcountll(Icov);

            // Full Thm 2.1+: srem - icov - (p0 - q0) >= dv + 2 + e
            int lhs = srem - icov - (p0 - q0);
            int req = dv + 2 + e;
            if (lhs < req) res.thm21_def += (req - lhs);

            // 1-Seed Hit-Cap: N^-(v) cap (Q0 u R) != 0
            if ((g.in[v] & (Q0 | R)) == 0) res.hitcap_fail++;

            // True S_iso_all Clean-Dom: N^+(v) not subset N^+(Srem u Icov)
            uint64_t Siso = Srem | Icov;
            uint64_t Np_iso = 0;
            uint64_t tmp = Siso;
            while (tmp) {
                int u = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                Np_iso |= g.out[u];
            }
            if ((g.out[v] & ~Np_iso) == 0) res.cleandom_fail++;
        }
    }
    res.score += res.thm21_def + 5 * res.hitcap_fail + 5 * res.cleandom_fail + 3 * res.domv_fail;
    return res;
}

void run_sa(string label, int n, int min_dout, int max_dout, int min_din, bool check_even_dom, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    Digraph g(n);
    // Random oriented digraph respecting out-degree bounds
    for (int i = 0; i < n; ++i) {
        vector<int> cand;
        for (int j = 0; j < n; ++j) if (i != j && !g.has(j, i)) cand.push_back(j);
        shuffle(cand.begin(), cand.end(), rng);
        int deg = min_dout + (rng() % (max_dout - min_dout + 1));
        for (int j : cand) {
            if (__builtin_popcountll(g.out[i]) >= deg) break;
            g.add(i, j);
        }
    }
    // Repair min_din
    for (int i = 0; i < n; ++i) {
        int tries = 0;
        while (__builtin_popcountll(g.in[i]) < min_din && tries++ < 50) {
            int u = rng() % n;
            if (u != i && !g.has(u, i) && !g.has(i, u) && __builtin_popcountll(g.out[u]) < max_dout) {
                g.add(u, i);
            }
        }
    }

    auto cur = evaluate(g, check_even_dom);
    auto best = cur;
    double T0 = 8.0, T1 = 0.05;

    for (int st = 0; st < steps; ++st) {
        double T = T0 * pow(T1 / T0, (double)st / steps);
        int op = rng() % 3;
        int u = rng() % n, v = rng() % n;
        if (u == v) continue;
        Digraph nxt = g;
        bool valid = false;
        if (op == 0) {
            // toggle arc u->v
            if (nxt.has(u, v)) {
                if (__builtin_popcountll(nxt.out[u]) > min_dout && __builtin_popcountll(nxt.in[v]) > min_din) {
                    nxt.rem(u, v); valid = true;
                }
            } else if (!nxt.has(v, u)) {
                if (__builtin_popcountll(nxt.out[u]) < max_dout) {
                    nxt.add(u, v); valid = true;
                }
            }
        } else if (op == 1) {
            // reverse u->v to v->u
            if (nxt.has(u, v) && __builtin_popcountll(nxt.out[u]) > min_dout && __builtin_popcountll(nxt.in[v]) > min_din && __builtin_popcountll(nxt.out[v]) < max_dout) {
                nxt.rem(u, v); nxt.add(v, u); valid = true;
            }
        } else {
            // rewire u->v to u->w
            int w = rng() % n;
            if (w != u && w != v && nxt.has(u, v) && !nxt.has(u, w) && !nxt.has(w, u) && __builtin_popcountll(nxt.in[v]) > min_din) {
                nxt.rem(u, v); nxt.add(u, w); valid = true;
            }
        }
        if (!valid) continue;
        auto ev = evaluate(nxt, check_even_dom);
        int diff = ev.score - cur.score;
        if (diff <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-diff / T)) {
            g = nxt;
            cur = ev;
            if (cur.score < best.score) best = cur;
            if (best.score == 0) break;
        }
    }
    cout << label << " (n=" << n << ", d+ in [" << min_dout << "," << max_dout << "], min_d-=" << min_din << "): "
         << "best_score=" << best.score << " (thm21=" << best.thm21_def
         << ", hc=" << best.hitcap_fail << ", cd=" << best.cleandom_fail
         << ", dom=" << best.domv_fail << ", deg_in=[" << best.dmin_in << "," << best.dmax_in
         << "], deg_out=[" << best.dmin_out << "," << best.dmax_out << "])\n";
}

int main() {
    // 1. Even-n oriented Delta+ <= 6 (delta+ >= 2)
    run_sa("EVEN_D6_n16", 16, 2, 6, 1, true, 6000, 101);
    run_sa("EVEN_D6_n20", 20, 2, 6, 1, true, 6000, 102);
    run_sa("EVEN_D6_n24", 24, 2, 6, 1, true, 5000, 103);
    run_sa("EVEN_D6_n30", 30, 2, 6, 1, true, 4000, 104);
    // 2. Non-independent trigger / d^- >= 2 (arbitrary Delta+)
    run_sa("NONIS_dmin2_n20", 20, 2, 12, 2, false, 6000, 201);
    run_sa("NONIS_dmin2_n25", 25, 2, 14, 2, false, 5000, 202);
    run_sa("NONIS_dmin2_n30", 30, 2, 16, 2, false, 4000, 203);
    run_sa("NONIS_dmin3_n26", 26, 2, 14, 3, true, 4000, 204);
    return 0;
}
