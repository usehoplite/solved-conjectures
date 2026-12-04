#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool is_oriented() const {
        for (int u = 0; u < n; ++u)
            if (out[u] & in[u]) return false;
        return true;
    }
    bool is_source_free() const {
        for (int u = 0; u < n; ++u)
            if (in[u] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int u = 0; u < n; ++u)
            if (out[u] == 0) return false;
        return true;
    }
};

inline int eval_is_peel_margin(const Digraph& D, u64 I_mask) {
    u64 full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1ULL));
    u64 NpI = I_mask;
    u64 tmp = I_mask;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        NpI |= D.out[u];
    }
    u64 rem0 = full & ~NpI;
    u64 S_mask = 0;
    tmp = rem0;
    while (tmp) {
        int v = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[v] & rem0) == 0) S_mask |= (1ULL << v);
    }
    u64 outS = 0;
    tmp = S_mask;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        outS |= D.out[s];
    }
    u64 U = NpI | S_mask | outS;
    int S_cnt = __builtin_popcountll(S_mask);

    u64 H = full & ~U;
    u64 Qpeel = 0;
    u64 outQpeel = 0;
    while (H) {
        u64 srcs = 0;
        u64 t = H;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            if ((D.in[v] & H) == 0) srcs |= (1ULL << v);
        }
        if (!srcs) break;
        u64 iso = 0;
        t = srcs;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            if ((D.out[v] & H) == 0) iso |= (1ULL << v);
        }
        if (iso) {
            H &= ~iso;
            continue;
        }
        int best_v = -1, best_score = -1;
        u64 alive_I = I_mask & ~(outS | outQpeel);
        t = srcs;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            int degH = __builtin_popcountll(D.out[v] & H);
            int hitI = __builtin_popcountll(D.out[v] & alive_I);
            int score = degH * 4 + hitI * 2;
            if (score > best_score) {
                best_score = score;
                best_v = v;
            }
        }
        Qpeel |= (1ULL << best_v);
        outQpeel |= D.out[best_v];
        H &= ~((1ULL << best_v) | (D.out[best_v] & H));
    }
    int a_peel = __builtin_popcountll(I_mask & ~(outS | outQpeel));
    int Qpeel_cnt = __builtin_popcountll(Qpeel);
    int removed = D.n - __builtin_popcountll(H);
    return removed - 2 * (S_cnt + Qpeel_cnt + a_peel);
}

inline int eval_arc_peel_margin(const Digraph& D, int u, int v) {
    u64 full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1ULL));
    u64 X = (1ULL << u) | (1ULL << v);
    u64 NpX = X | D.out[u] | D.out[v];
    u64 rem0 = full & ~NpX;
    u64 S_mask = 0;
    u64 tmp = rem0;
    while (tmp) {
        int w = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[w] & rem0) == 0) S_mask |= (1ULL << w);
    }
    u64 outS = 0;
    tmp = S_mask;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        outS |= D.out[s];
    }
    u64 U = NpX | S_mask | outS;
    int S_cnt = __builtin_popcountll(S_mask);

    u64 H = full & ~U;
    u64 Qpeel = 0;
    u64 outQpeel = 0;
    while (H) {
        u64 srcs = 0;
        u64 t = H;
        while (t) {
            int w = __builtin_ctzll(t);
            t &= t - 1;
            if ((D.in[w] & H) == 0) srcs |= (1ULL << w);
        }
        if (!srcs) break;
        u64 iso = 0;
        t = srcs;
        while (t) {
            int w = __builtin_ctzll(t);
            t &= t - 1;
            if ((D.out[w] & H) == 0) iso |= (1ULL << w);
        }
        if (iso) {
            H &= ~iso;
            continue;
        }
        int best_w = -1, best_deg = -1;
        t = srcs;
        while (t) {
            int w = __builtin_ctzll(t);
            t &= t - 1;
            int degH = __builtin_popcountll(D.out[w] & H);
            if (degH > best_deg) {
                best_deg = degH;
                best_w = w;
            }
        }
        Qpeel |= (1ULL << best_w);
        outQpeel |= D.out[best_w];
        H &= ~((1ULL << best_w) | (D.out[best_w] & H));
    }
    int a_peel = ((X & (outS | outQpeel)) == X) ? 0 : 1;
    int Qpeel_cnt = __builtin_popcountll(Qpeel);
    int removed = D.n - __builtin_popcountll(H);
    return removed - 2 * (S_cnt + Qpeel_cnt + a_peel);
}

// Smooth objective: (max_margin * 1000) + sum of positive excesses to guide SA down
pair<int, double> score_t1_peel(const Digraph& D) {
    int mx = -1e9;
    double sm = 0;
    for (int u = 0; u < D.n; ++u) {
        int m = eval_is_peel_margin(D, 1ULL << u);
        if (m > mx) mx = m;
        if (m >= 0) sm += (m + 1) * (m + 1);
    }
    return {mx, mx * 100.0 + sm * 0.1};
}

pair<int, double> score_arc_peel(const Digraph& D) {
    int mx = -1e9;
    double sm = 0;
    for (int u = 0; u < D.n; ++u) {
        u64 t = D.out[u];
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            int m = eval_arc_peel_margin(D, u, v);
            if (m > mx) mx = m;
            if (m >= 0) sm += (m + 1) * (m + 1);
        }
    }
    return {mx, mx * 100.0 + sm * 0.05};
}

Digraph random_oriented_sf_snkf(int n, double p, mt19937_64& rng) {
    Digraph D(n);
    // Start with a Hamiltonian cycle so sf and snkf are guaranteed
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
            if (U(rng) < p) {
                if (rng() & 1) D.add_arc(u, v);
                else D.add_arc(v, u);
            }
        }
    }
    return D;
}

void dump_digraph(const string& label, const Digraph& D, int best_m) {
    cout << "!!! WITNESS " << label << " n=" << D.n << " best_margin=" << best_m << " !!!\n";
    cout << "ARCS: [";
    bool first = true;
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.has_arc(u, v)) {
                if (!first) cout << ", ";
                first = false;
                cout << "(" << u << "," << v << ")";
            }
        }
    }
    cout << "]\n";
}

int run_sa(int n, int mode, int restarts, int steps, uint64_t seed) {
    // mode 0 = t1_peel, mode 1 = arc_peel
    mt19937_64 rng(seed);
    int global_best = 1e9;
    Digraph best_D(n);
    long long evals = 0;

    for (int r = 0; r < restarts; ++r) {
        double p = 0.08 + 0.35 * (r % 5) / 4.0;
        Digraph D = random_oriented_sf_snkf(n, p, rng);
        auto cur = (mode == 0) ? score_t1_peel(D) : score_arc_peel(D);
        evals++;
        if (cur.first < global_best) {
            global_best = cur.first;
            best_D = D;
        }
        double T0 = 40.0, T1 = 0.2;
        for (int st = 0; st < steps; ++st) {
            double T = T0 * pow(T1 / T0, (double)st / steps);
            int u = rng() % n;
            int v = rng() % (n - 1);
            if (v >= u) v++;
            int op = -1; // 0=add u->v, 1=del u->v, 2=flip u->v to v->u
            bool has_uv = D.has_arc(u, v);
            bool has_vu = D.has_arc(v, u);
            if (!has_uv && !has_vu) {
                D.add_arc(u, v);
                op = 0;
            } else if (has_uv) {
                // Try delete or flip
                if ((rng() & 1) && __builtin_popcountll(D.out[u]) >= 2 && __builtin_popcountll(D.in[v]) >= 2) {
                    D.del_arc(u, v);
                    op = 1;
                } else if (__builtin_popcountll(D.out[u]) >= 2 && __builtin_popcountll(D.in[v]) >= 2) {
                    D.del_arc(u, v);
                    D.add_arc(v, u);
                    op = 2;
                } else continue;
            } else {
                // has_vu
                swap(u, v);
                if ((rng() & 1) && __builtin_popcountll(D.out[u]) >= 2 && __builtin_popcountll(D.in[v]) >= 2) {
                    D.del_arc(u, v);
                    op = 1;
                } else if (__builtin_popcountll(D.out[u]) >= 2 && __builtin_popcountll(D.in[v]) >= 2) {
                    D.del_arc(u, v);
                    D.add_arc(v, u);
                    op = 2;
                } else continue;
            }
            auto nxt = (mode == 0) ? score_t1_peel(D) : score_arc_peel(D);
            evals++;
            double diff = nxt.second - cur.second;
            if (diff <= 0 || exp(-diff / T) > (double)(rng() % 1000000) / 1000000.0) {
                cur = nxt;
                if (cur.first < global_best) {
                    global_best = cur.first;
                    best_D = D;
                    if (global_best < 0) {
                        dump_digraph(mode == 0 ? "t1_peel_sf_snkf" : "arc_peel_sf_snkf", best_D, global_best);
                        return global_best;
                    }
                }
            } else {
                if (op == 0) D.del_arc(u, v);
                else if (op == 1) D.add_arc(u, v);
                else if (op == 2) { D.del_arc(v, u); D.add_arc(u, v); }
            }
        }
    }
    cout << (mode == 0 ? "[t1_peel]" : "[arc_peel]")
         << " n=" << setw(2) << n
         << " evals=" << evals
         << " min_best=" << global_best << "\n";
    if (global_best <= 1) {
        dump_digraph(mode == 0 ? "t1_peel_tight" : "arc_peel_tight", best_D, global_best);
    }
    return global_best;
}

int main() {
    cout << "=== SA ON ORIENTED SINK-FREE DIGRAPHS (t1_peel) ===\n";
    for (int n : {10, 12, 14, 16, 18, 20, 22, 24}) {
        run_sa(n, 0, 12, 4000, 1000 + n * 17);
    }
    cout << "\n=== SA ON ORIENTED SINK-FREE DIGRAPHS (arc_peel) ===\n";
    for (int n : {10, 12, 14, 16, 18, 20, 22}) {
        run_sa(n, 1, 8, 2500, 2000 + n * 31);
    }
    return 0;
}
