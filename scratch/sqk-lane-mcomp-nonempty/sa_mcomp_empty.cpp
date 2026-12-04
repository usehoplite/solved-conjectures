#include <bits/stdc++.h>
using namespace std;

// Fast bitmask digraph (n <= 32)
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

// Compute N^{++}[u] in D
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

// Compute N^{--}[b] in D (vertices that 2-dominate b in D)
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

// Check if S is a QK of induced subdigraph D[sub]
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

// Enumerate all QKs of D[sub] (with cap for large sub)
struct QKList {
    uint32_t qks[2048];
    int cnt;
    bool capped;
};

void enum_qks_rec(const Digraph &D, uint32_t sub, uint32_t cur, uint32_t avail, QKList &res) {
    if (res.cnt >= 2048) { res.capped = true; return; }
    if (avail == 0) {
        if (is_qk_induced(D, sub, cur)) {
            res.qks[res.cnt++] = cur;
        }
        return;
    }
    // Check if cur already 2-dominates sub -> cur is a QK, and no superset can be needed?
    // Wait: a superset of a QK in D[sub] can STILL be a QK (e.g. if cur already dominates sub, adding an independent vertex gives another QK!).
    // So we must branch on avail.
    // Standard maximal-ish independent set branching: pick lowest bit v of avail
    int v = __builtin_ctz(avail);
    uint32_t rest = avail & ~(1u << v);
    // Branch 1: exclude v
    enum_qks_rec(D, sub, cur, rest, res);
    if (res.capped) return;
    // Branch 2: include v (remove neighbors of v in avail)
    uint32_t adj_v = (D.out[v] | D.in[v]) & sub;
    enum_qks_rec(D, sub, cur | (1u << v), rest & ~adj_v, res);
}

// Faster: enumerate all independent sets of D[sub] that are QKs of D[sub]
// Optimization: if a vertex x in sub is not in cur, not in avail, and cannot be 2-dominated by cur U avail, prune!
void enum_qks_fast(const Digraph &D, uint32_t sub, QKList &res) {
    res.cnt = 0;
    res.capped = false;
    if (sub == 0) {
        res.qks[res.cnt++] = 0;
        return;
    }
    // Quick check if D[sub] is semicomplete (every pair adjacent) -> only 1-vertex kings!
    bool semi = true;
    uint32_t tmp = sub;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        if (((D.out[v] | D.in[v] | (1u << v)) & sub) != sub) {
            semi = false;
            break;
        }
    }
    if (semi) {
        uint32_t t = sub;
        while (t) {
            int v = __builtin_ctz(t);
            t &= t - 1;
            if (is_qk_induced(D, sub, 1u << v)) {
                res.qks[res.cnt++] = (1u << v);
            }
        }
        return;
    }
    enum_qks_rec(D, sub, 0, sub, res);
}

struct EvalResult {
    int valid_seeds;
    double energy;
    int min_B;
    bool any_capped;
};

EvalResult eval_mcomp(const Digraph &D) {
    uint32_t nmm[32];
    for (int b = 0; b < D.n; ++b) nmm[b] = nmm_vertex(D, b);

    int valid_seeds = 0;
    double ratio_sum = 0.0;
    double soft_pen = 0.0;
    int min_B = D.n;
    bool any_capped = false;
    QKList qlist;

    for (int u = 0; u < D.n; ++u) {
        uint32_t npp_u = npp_vertex(D, u);
        uint32_t B = D.in[u] & ~npp_u;
        int bcnt = __builtin_popcount(B);
        if (bcnt < min_B) min_B = bcnt;
        if (B == 0) {
            valid_seeds++;
            ratio_sum += 1.0;
            soft_pen += 2.0;
            continue;
        }
        uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
        // Check if any b in B has nmm[b] & M == 0 -> instant 0 valid QMs!
        bool killed = false;
        uint32_t bt = B;
        int b_with_hit = 0;
        while (bt) {
            int b = __builtin_ctz(bt);
            bt &= bt - 1;
            if ((nmm[b] & M) == 0) {
                killed = true;
                break;
            }
            b_with_hit++;
        }
        if (killed) continue;

        // If M == 0 and B != 0 -> killed!
        if (M == 0) continue;

        enum_qks_fast(D, M, qlist);
        if (qlist.capped) any_capped = true;
        int vcnt = 0;
        double best_cov_frac = 0.0;
        for (int i = 0; i < qlist.cnt; ++i) {
            uint32_t q = qlist.qks[i];
            int hit = 0;
            uint32_t btmp = B;
            while (btmp) {
                int b = __builtin_ctz(btmp);
                btmp &= btmp - 1;
                if (q & nmm[b]) hit++;
            }
            if (hit == bcnt) vcnt++;
            double frac = (double)hit / bcnt;
            if (frac > best_cov_frac) best_cov_frac = frac;
        }
        if (vcnt > 0) {
            valid_seeds++;
            ratio_sum += (double)vcnt / max(1, qlist.cnt);
        }
        soft_pen += best_cov_frac;
    }
    double energy = 100.0 * valid_seeds + 10.0 * ratio_sum + 0.5 * soft_pen;
    return {valid_seeds, energy, min_B, any_capped};
}

// Check alpha(D) <= 2 (no independent triple)
bool has_alpha_le_2(const Digraph &D) {
    uint32_t nonadj[32];
    for (int i = 0; i < D.n; ++i) {
        nonadj[i] = D.all_mask & ~((1u << i) | D.out[i] | D.in[i]);
    }
    for (int i = 0; i < D.n; ++i) {
        uint32_t m = nonadj[i] & ~((1u << (i + 1)) - 1u);
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            if (nonadj[i] & nonadj[j] & ~((1u << (j + 1)) - 1u)) return false;
        }
    }
    return true;
}

void print_digraph(const Digraph &D, const string &label) {
    cout << "=== " << label << " (n=" << D.n << ") ===\n";
    cout << "adj = [";
    for (int i = 0; i < D.n; ++i) {
        if (i) cout << ", ";
        cout << D.out[i];
    }
    cout << "]\n";
}

int main() {
    mt19937_64 rng(20261204ULL);
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };

    // Part 1: Alpha <= 2 SA hunt (n = 7..20, oriented & digons)
    cout << "=== PART 1: SA hunt for M-Completion(D)=empty on alpha(D)<=2 ===\n";
    for (int digons = 0; digons <= 1; ++digons) {
        for (int n : {8, 10, 12, 14, 16, 18, 20}) {
            int best_seeds = n + 1;
            Digraph bestD; bestD.init(n);
            int total_evals = 0;
            int restarts = (n <= 14) ? 20 : 10;
            int steps = (n <= 14) ? 4000 : 2500;

            for (int r = 0; r < restarts; ++r) {
                // Start from a random co-bipartite digraph (guaranteed alpha <= 2!) or dense random alpha<=2
                Digraph D; D.init(n);
                int split = n / 2;
                // Make two cliques (tournaments) + random edges between them
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        bool same_side = (i < split) == (j < split);
                        double p = same_side ? 1.0 : 0.45;
                        if (rand_real() < p) {
                            if (digons && rand_real() < 0.15) {
                                D.add_arc(i, j); D.add_arc(j, i);
                            } else if (rng() & 1) D.add_arc(i, j);
                            else D.add_arc(j, i);
                        }
                    }
                }
                EvalResult cur = eval_mcomp(D);
                total_evals++;
                if (cur.valid_seeds < best_seeds) { best_seeds = cur.valid_seeds; bestD = D; }
                if (best_seeds == 0) break;

                for (int s = 0; s < steps; ++s) {
                    double T = 8.0 * pow(0.02, (double)s / steps);
                    int u = rng() % n, v = rng() % (n - 1);
                    if (v >= u) v++;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    // Mutate pair (u, v)
                    int mode = digons ? (rng() % 4) : (rng() % 3);
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (mode == 1) D.add_arc(u, v);
                    else if (mode == 2) D.add_arc(v, u);
                    else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }

                    if (mode == 0 && !has_alpha_le_2(D)) {
                        if (uv) D.add_arc(u, v);
                        if (vu) D.add_arc(v, u);
                        continue;
                    }
                    EvalResult nxt = eval_mcomp(D);
                    total_evals++;
                    double dE = nxt.energy - cur.energy;
                    if (dE <= 0 || rand_real() < exp(-dE / T)) {
                        cur = nxt;
                        if (cur.valid_seeds < best_seeds) {
                            best_seeds = cur.valid_seeds;
                            bestD = D;
                            if (best_seeds == 0) break;
                        }
                    } else {
                        D.del_arc(u, v); D.del_arc(v, u);
                        if (uv) D.add_arc(u, v);
                        if (vu) D.add_arc(v, u);
                    }
                }
                if (best_seeds == 0) break;
            }
            cout << (digons ? "[dig] " : "[ori] ") << "alpha<=2 n=" << n
                 << " evals=" << total_evals << " min_valid_seeds=" << best_seeds << "\n";
            if (best_seeds == 0) {
                print_digraph(bestD, "EMPTY M-COMPLETION (alpha<=2)");
            }
        }
    }

    // Part 2: General SA hunt (n = 8..16, oriented & digons, smooth energy)
    cout << "\n=== PART 2: Smooth-energy SA hunt for M-Completion(D)=empty (general) ===\n";
    for (int digons = 0; digons <= 1; ++digons) {
        for (int n : {8, 9, 10, 11, 12, 13, 14, 15, 16}) {
            int best_seeds = n + 1;
            Digraph bestD; bestD.init(n);
            int total_evals = 0;
            int restarts = (n <= 12) ? 30 : 12;
            int steps = (n <= 12) ? 5000 : 2500;

            for (int r = 0; r < restarts; ++r) {
                Digraph D; D.init(n);
                double p = 0.25 + 0.45 * (r % 5) / 4.0;
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        if (rand_real() < p) {
                            if (digons && rand_real() < 0.2) {
                                D.add_arc(i, j); D.add_arc(j, i);
                            } else if (rng() & 1) D.add_arc(i, j);
                            else D.add_arc(j, i);
                        }
                    }
                }
                EvalResult cur = eval_mcomp(D);
                total_evals++;
                if (!cur.any_capped && cur.valid_seeds < best_seeds) {
                    best_seeds = cur.valid_seeds; bestD = D;
                }
                if (best_seeds == 0) break;

                for (int s = 0; s < steps; ++s) {
                    double T = 12.0 * pow(0.015, (double)s / steps);
                    int u = rng() % n, v = rng() % (n - 1);
                    if (v >= u) v++;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    int mode = digons ? (rng() % 4) : (rng() % 3);
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (mode == 1) D.add_arc(u, v);
                    else if (mode == 2) D.add_arc(v, u);
                    else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }

                    EvalResult nxt = eval_mcomp(D);
                    total_evals++;
                    double dE = nxt.energy - cur.energy;
                    if (dE <= 0 || rand_real() < exp(-dE / T)) {
                        cur = nxt;
                        if (!cur.any_capped && cur.valid_seeds < best_seeds) {
                            best_seeds = cur.valid_seeds;
                            bestD = D;
                            if (best_seeds == 0) break;
                        }
                    } else {
                        D.del_arc(u, v); D.del_arc(v, u);
                        if (uv) D.add_arc(u, v);
                        if (vu) D.add_arc(v, u);
                    }
                }
                if (best_seeds == 0) break;
            }
            cout << (digons ? "[dig] " : "[ori] ") << "gen n=" << n
                 << " evals=" << total_evals << " min_valid_seeds=" << best_seeds << "\n";
            if (best_seeds == 0) {
                print_digraph(bestD, "EMPTY M-COMPLETION (general)");
            } else if (best_seeds == 1 && n <= 12) {
                print_digraph(bestD, "MIN=1 SEED DIGRAPH");
            }
        }
    }
    return 0;
}
