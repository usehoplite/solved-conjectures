#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in[32];
    uint32_t all_mask;

    void init(int N) {
        n = N;
        all_mask = (N == 32) ? ~0u : ((1u << N) - 1u);
        for (int i = 0; i < N; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
};

inline uint32_t npp_vertex(const Digraph &D, int u) {
    uint32_t r = (1u << u) | D.out[u];
    uint32_t o = D.out[u];
    while (o) {
        int v = __builtin_ctz(o);
        o &= o - 1;
        r |= D.out[v];
    }
    return r;
}

inline uint32_t nmm_vertex(const Digraph &D, int b) {
    uint32_t r = (1u << b) | D.in[b];
    uint32_t i = D.in[b];
    while (i) {
        int v = __builtin_ctz(i);
        i &= i - 1;
        r |= D.in[v];
    }
    return r;
}

inline bool is_qk_induced(const Digraph &D, uint32_t sub, uint32_t S) {
    uint32_t cov = S;
    uint32_t x = S;
    while (x) {
        int v = __builtin_ctz(x);
        x &= x - 1;
        uint32_t o1 = D.out[v] & sub;
        cov |= o1;
        uint32_t y = o1;
        while (y) {
            int w = __builtin_ctz(y);
            y &= y - 1;
            cov |= (D.out[w] & sub);
        }
    }
    return (cov & sub) == sub;
}

struct QKList {
    uint32_t qks[2048];
    int cnt;
    bool capped;
};

void enum_qks_rec(const Digraph &D, uint32_t sub, uint32_t cur, uint32_t avail, QKList &res) {
    if (res.cnt >= 2048) { res.capped = true; return; }
    if (avail == 0) {
        if (is_qk_induced(D, sub, cur)) res.qks[res.cnt++] = cur;
        return;
    }
    int v = __builtin_ctz(avail);
    uint32_t rest = avail & ~(1u << v);
    enum_qks_rec(D, sub, cur, rest, res);
    if (res.capped) return;
    uint32_t adj_v = (D.out[v] | D.in[v]) & sub;
    enum_qks_rec(D, sub, cur | (1u << v), rest & ~adj_v, res);
}

void enum_qks_fast(const Digraph &D, uint32_t sub, QKList &res) {
    res.cnt = 0;
    res.capped = false;
    if (sub == 0) { res.qks[res.cnt++] = 0; return; }
    bool semi = true;
    uint32_t tmp = sub;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        if (((D.out[v] | D.in[v] | (1u << v)) & sub) != sub) { semi = false; break; }
    }
    if (semi) {
        uint32_t t = sub;
        while (t) {
            int v = __builtin_ctz(t);
            t &= t - 1;
            if (is_qk_induced(D, sub, 1u << v)) res.qks[res.cnt++] = (1u << v);
        }
        return;
    }
    enum_qks_rec(D, sub, 0, sub, res);
}

bool is_sc(const Digraph &D) {
    // BFS from 0 in out and in
    uint32_t vis = 1u, q = 1u;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != D.all_mask) return false;
    vis = 1u; q = 1u;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == D.all_mask;
}

bool has_alpha_le_2(const Digraph &D) {
    uint32_t nonadj[32];
    for (int i = 0; i < D.n; ++i) nonadj[i] = D.all_mask & ~((1u << i) | D.out[i] | D.in[i]);
    for (int i = 0; i < D.n; ++i) {
        uint32_t m = nonadj[i] & ~((1u << (i + 1)) - 1u);
        while (m) {
            int j = __builtin_ctz(m); m &= m - 1;
            if (nonadj[i] & nonadj[j] & ~((1u << (j + 1)) - 1u)) return false;
        }
    }
    return true;
}

struct EvalResult {
    int valid_seeds;
    int b0_cnt; // number of vertices with B(u) == 0 (kings / B=0)
    int b1_cnt; // number of vertices with |B(u)| == 1
    int low_indeg; // vertices with d-(u) < 2
    double energy;
    bool any_capped;
};

EvalResult eval_noking(const Digraph &D) {
    uint32_t nmm[32];
    for (int b = 0; b < D.n; ++b) nmm[b] = nmm_vertex(D, b);

    int valid_seeds = 0, b0_cnt = 0, b1_cnt = 0, low_indeg = 0;
    double ratio_sum = 0.0, soft_pen = 0.0;
    bool any_capped = false;
    QKList qlist;

    for (int u = 0; u < D.n; ++u) {
        if (__builtin_popcount(D.in[u]) < 2) low_indeg++;
        uint32_t npp_u = npp_vertex(D, u);
        uint32_t B = D.in[u] & ~npp_u;
        int bcnt = __builtin_popcount(B);
        if (bcnt == 0) {
            b0_cnt++;
            valid_seeds++;
            ratio_sum += 1.0;
            continue;
        }
        if (bcnt == 1) b1_cnt++;
        uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
        bool killed = false;
        uint32_t bt = B;
        while (bt) {
            int b = __builtin_ctz(bt); bt &= bt - 1;
            if ((nmm[b] & M) == 0) { killed = true; break; }
        }
        if (killed || M == 0) continue;

        enum_qks_fast(D, M, qlist);
        if (qlist.capped) any_capped = true;
        int vcnt = 0;
        double best_cov = 0.0;
        for (int i = 0; i < qlist.cnt; ++i) {
            uint32_t q = qlist.qks[i];
            int hit = 0;
            uint32_t btmp = B;
            while (btmp) {
                int b = __builtin_ctz(btmp); btmp &= btmp - 1;
                if (q & nmm[b]) hit++;
            }
            if (hit == bcnt) vcnt++;
            double frac = (double)hit / bcnt;
            if (frac > best_cov) best_cov = frac;
        }
        if (vcnt > 0) {
            valid_seeds++;
            ratio_sum += (double)vcnt / max(1, qlist.cnt);
        }
        soft_pen += best_cov;
    }
    // Heavily penalize B(u)==0 and low_indeg so SA cannot cheat by making a source or king!
    double energy = 500.0 * b0_cnt + 200.0 * low_indeg + 100.0 * valid_seeds
                    + 15.0 * ratio_sum + 2.0 * b1_cnt + 0.5 * soft_pen;
    return {valid_seeds, b0_cnt, b1_cnt, low_indeg, energy, any_capped};
}

void print_digraph(const Digraph &D, const string &label) {
    cout << "=== " << label << " (n=" << D.n << ", sc=" << is_sc(D) << ") ===\n";
    cout << "adj = [";
    for (int i = 0; i < D.n; ++i) {
        if (i) cout << ", ";
        cout << D.out[i];
    }
    cout << "]\n";
}

int main() {
    mt19937_64 rng(998244353ULL);
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };

    cout << "=== PART 1: King-free (B!=0, d->=2) SA hunt on alpha<=2 (n=8..20) ===\n";
    for (int digons = 0; digons <= 1; ++digons) {
        for (int n : {8, 10, 12, 14, 16, 18, 20}) {
            int best_seeds = n + 1;
            Digraph bestD; bestD.init(n);
            int total_evals = 0;
            int restarts = (n <= 14) ? 25 : 12;
            int steps = (n <= 14) ? 5000 : 3000;

            for (int r = 0; r < restarts; ++r) {
                Digraph D; D.init(n);
                int split = n / 2;
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        bool same = (i < split) == (j < split);
                        double p = same ? 1.0 : 0.45;
                        if (rand_real() < p) {
                            if (digons && rand_real() < 0.15) { D.add_arc(i, j); D.add_arc(j, i); }
                            else if (rng() & 1) D.add_arc(i, j);
                            else D.add_arc(j, i);
                        }
                    }
                }
                EvalResult cur = eval_noking(D);
                total_evals++;
                if (cur.b0_cnt == 0 && cur.low_indeg == 0 && cur.valid_seeds < best_seeds) {
                    best_seeds = cur.valid_seeds; bestD = D;
                }
                if (best_seeds == 0) break;

                for (int s = 0; s < steps; ++s) {
                    double T = 30.0 * pow(0.01, (double)s / steps);
                    int u = rng() % n, v = rng() % (n - 1);
                    if (v >= u) v++;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    int mode = digons ? (rng() % 4) : (rng() % 3);
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (mode == 1) D.add_arc(u, v);
                    else if (mode == 2) D.add_arc(v, u);
                    else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }

                    if (mode == 0 && !has_alpha_le_2(D)) {
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                        continue;
                    }
                    EvalResult nxt = eval_noking(D);
                    total_evals++;
                    double dE = nxt.energy - cur.energy;
                    if (dE <= 0 || rand_real() < exp(-dE / T)) {
                        cur = nxt;
                        if (cur.b0_cnt == 0 && cur.low_indeg == 0 && cur.valid_seeds < best_seeds) {
                            best_seeds = cur.valid_seeds; bestD = D;
                            if (best_seeds == 0) break;
                        }
                    } else {
                        D.del_arc(u, v); D.del_arc(v, u);
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                    }
                }
                if (best_seeds == 0) break;
            }
            cout << (digons ? "[dig] " : "[ori] ") << "alpha<=2 n=" << n
                 << " evals=" << total_evals << " min_valid_seeds(B!=0,d->=2)=" << best_seeds << "\n";
            if (best_seeds == 0) {
                print_digraph(bestD, "!!! EMPTY M-COMPLETION (alpha<=2) !!!");
            } else if (best_seeds <= 2 && n <= 14) {
                print_digraph(bestD, "TIGHT alpha<=2");
            }
        }
    }

    cout << "\n=== PART 2: King-free (B!=0, d->=2) SA hunt on GENERAL (n=8..18) ===\n";
    for (int digons = 0; digons <= 1; ++digons) {
        for (int n : {8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18}) {
            int best_seeds = n + 1;
            Digraph bestD; bestD.init(n);
            int total_evals = 0;
            int restarts = (n <= 13) ? 35 : 15;
            int steps = (n <= 13) ? 5000 : 2500;

            for (int r = 0; r < restarts; ++r) {
                Digraph D; D.init(n);
                double p = 0.30 + 0.45 * (r % 5) / 4.0;
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        if (rand_real() < p) {
                            if (digons && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                            else if (rng() & 1) D.add_arc(i, j);
                            else D.add_arc(j, i);
                        }
                    }
                }
                EvalResult cur = eval_noking(D);
                total_evals++;
                if (!cur.any_capped && cur.b0_cnt == 0 && cur.low_indeg == 0 && cur.valid_seeds < best_seeds) {
                    best_seeds = cur.valid_seeds; bestD = D;
                }
                if (best_seeds == 0) break;

                for (int s = 0; s < steps; ++s) {
                    double T = 35.0 * pow(0.01, (double)s / steps);
                    int u = rng() % n, v = rng() % (n - 1);
                    if (v >= u) v++;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    int mode = digons ? (rng() % 4) : (rng() % 3);
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (mode == 1) D.add_arc(u, v);
                    else if (mode == 2) D.add_arc(v, u);
                    else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }

                    EvalResult nxt = eval_noking(D);
                    total_evals++;
                    double dE = nxt.energy - cur.energy;
                    if (dE <= 0 || rand_real() < exp(-dE / T)) {
                        cur = nxt;
                        if (!cur.any_capped && cur.b0_cnt == 0 && cur.low_indeg == 0 && cur.valid_seeds < best_seeds) {
                            best_seeds = cur.valid_seeds; bestD = D;
                            if (best_seeds == 0) break;
                        }
                    } else {
                        D.del_arc(u, v); D.del_arc(v, u);
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                    }
                }
                if (best_seeds == 0) break;
            }
            cout << (digons ? "[dig] " : "[ori] ") << "gen n=" << n
                 << " evals=" << total_evals << " min_valid_seeds(B!=0,d->=2)=" << best_seeds << "\n";
            if (best_seeds == 0) {
                print_digraph(bestD, "!!! EMPTY M-COMPLETION (general) !!!");
            } else if (best_seeds <= 1 && n <= 14) {
                print_digraph(bestD, "TIGHT general (1 seed)");
            }
        }
    }
    return 0;
}
