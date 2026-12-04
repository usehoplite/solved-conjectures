#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out;
    vector<uint64_t> in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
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
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
};

struct VertexStats {
    int s_sz;
    int e_sz;
    int d_out;
    int d_in;
    bool v_in_nplus_s;
    int margin_strict; // |E(v)| - |S(v)| - 1
    int margin_t1;     // |E(v)| - |S(v)| - 1 + 2*v_in_nplus_s
};

vector<VertexStats> compute_stats(const Digraph& g) {
    int n = g.n;
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<VertexStats> st(n);
    for (int v = 0; v < n; ++v) {
        uint64_t np = g.out[v] | (1ULL << v);
        uint64_t R = all & ~np;
        uint64_t S = 0;
        uint64_t rem = R;
        while (rem) {
            int u = __builtin_ctzll(rem);
            rem &= rem - 1;
            if ((g.in[u] & ~np) == 0) S |= (1ULL << u);
        }
        uint64_t nplus_s = 0;
        uint64_t srem = S;
        while (srem) {
            int u = __builtin_ctzll(srem);
            srem &= srem - 1;
            nplus_s |= g.out[u];
        }
        bool v_in = (nplus_s >> v) & 1ULL;
        uint64_t E = (g.out[v] | nplus_s) & ~(1ULL << v);
        int s_sz = __builtin_popcountll(S);
        int e_sz = __builtin_popcountll(E);
        st[v].s_sz = s_sz;
        st[v].e_sz = e_sz;
        st[v].d_out = g.d_out(v);
        st[v].d_in = g.d_in(v);
        st[v].v_in_nplus_s = v_in;
        st[v].margin_strict = e_sz - s_sz - 1;
        st[v].margin_t1 = e_sz - s_sz - 1 + (v_in ? 2 : 0);
    }
    return st;
}

bool is_valid_sf_core(const Digraph& g, bool oriented, int min_dout) {
    for (int v = 0; v < g.n; ++v) {
        int dout = g.d_out(v);
        int din = g.d_in(v);
        if (din < 1 || dout < min_dout || dout > 3) return false;
        if (oriented && (g.out[v] & g.in[v])) return false;
    }
    return true;
}

Digraph random_valid(int n, bool oriented, int min_dout, mt19937_64& rng) {
    Digraph g(n);
    for (int i = 0; i < n; ++i) g.add_arc(i, (i + 1) % n);
    for (int i = 0; i < n; ++i) {
        int target = min_dout + (rng() % (4 - min_dout));
        int tries = 0;
        while (g.d_out(i) < target && tries < 100) {
            tries++;
            int j = rng() % n;
            if (j == i || g.has_arc(i, j)) continue;
            if (oriented && g.has_arc(j, i)) continue;
            g.add_arc(i, j);
        }
    }
    return g;
}

void print_digraph(const Digraph& g, const string& label) {
    cout << "=== " << label << " (n=" << g.n << ") ===\n";
    auto st = compute_stats(g);
    for (int v = 0; v < g.n; ++v) {
        cout << "  " << v << " (d-=" << st[v].d_in << ", d+=" << st[v].d_out
             << ", |S|=" << st[v].s_sz << ", |E|=" << st[v].e_sz
             << ", v_in=" << st[v].v_in_nplus_s
             << ", m_str=" << st[v].margin_strict
             << ", m_t1=" << st[v].margin_t1 << "):";
        for (int u = 0; u < g.n; ++u) if (g.has_arc(v, u)) cout << " " << u;
        cout << "\n";
    }
}

enum Objective {
    OBJ_ARGMIN_STRICT,
    OBJ_ARGMIN_T1,
    OBJ_MAX_STRICT,
    OBJ_SUM_D2_STRICT,
    OBJ_SUM_D2_T1,
    OBJ_SUM_D1_T1
};

double eval_obj(const Digraph& g, Objective obj) {
    auto st = compute_stats(g);
    int n = g.n;
    if (obj == OBJ_ARGMIN_STRICT || obj == OBJ_ARGMIN_T1) {
        int min_s = 1e9;
        for (int v = 0; v < n; ++v) min_s = min(min_s, st[v].s_sz);
        int worst_m = 1e9;
        int sum_m = 0, cnt = 0;
        for (int v = 0; v < n; ++v) {
            if (st[v].s_sz == min_s) {
                int m = (obj == OBJ_ARGMIN_STRICT) ? st[v].margin_strict : st[v].margin_t1;
                worst_m = min(worst_m, m);
                sum_m += m;
                cnt++;
            }
        }
        return worst_m * 100.0 + (double)sum_m / cnt;
    } else if (obj == OBJ_MAX_STRICT) {
        int best_m = -1e9;
        int cnt_best = 0;
        for (int v = 0; v < n; ++v) {
            if (st[v].margin_strict > best_m) {
                best_m = st[v].margin_strict;
                cnt_best = 1;
            } else if (st[v].margin_strict == best_m) {
                cnt_best++;
            }
        }
        return best_m * 100.0 + cnt_best * 0.1;
    } else if (obj == OBJ_SUM_D2_STRICT) {
        double s = 0;
        for (int v = 0; v < n; ++v) s += (double)st[v].d_in * st[v].d_in * st[v].margin_strict;
        return s;
    } else if (obj == OBJ_SUM_D2_T1) {
        double s = 0;
        for (int v = 0; v < n; ++v) s += (double)st[v].d_in * st[v].d_in * st[v].margin_t1;
        return s;
    } else {
        double s = 0;
        for (int v = 0; v < n; ++v) s += (double)st[v].d_in * st[v].margin_t1;
        return s;
    }
}

void run_sa(const string& name, Objective obj, bool oriented, int min_dout,
            const vector<int>& ns, int restarts_per_n, int steps_per_restart, uint64_t seed) {
    mt19937_64 rng(seed);
    double global_best = 1e18;
    Digraph best_g;
    int best_raw_metric = 1e9;
    long long total_evals = 0;

    for (int n : ns) {
        for (int r = 0; r < restarts_per_n; ++r) {
            Digraph g = random_valid(n, oriented, min_dout, rng);
            if (!is_valid_sf_core(g, oriented, min_dout)) continue;
            double cur = eval_obj(g, obj);
            total_evals++;
            for (int step = 0; step < steps_per_restart; ++step) {
                double T = 3.0 * pow(0.02, (double)step / steps_per_restart);
                int move = rng() % 3;
                Digraph ng = g;
                bool ok = false;
                if (move == 0) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v) {
                        if (ng.has_arc(u, v)) {
                            if (ng.d_out(u) > min_dout && ng.d_in(v) > 1) {
                                ng.del_arc(u, v);
                                ok = true;
                            }
                        } else {
                            if (ng.d_out(u) < 3 && (!oriented || !ng.has_arc(v, u))) {
                                ng.add_arc(u, v);
                                ok = true;
                            }
                        }
                    }
                } else if (move == 1) {
                    int u = rng() % n;
                    uint64_t mask = ng.out[u];
                    int deg = ng.d_out(u);
                    if (deg > 0) {
                        int idx = rng() % deg;
                        int v = -1;
                        while (mask) {
                            int b = __builtin_ctzll(mask);
                            mask &= mask - 1;
                            if (idx-- == 0) { v = b; break; }
                        }
                        int w = rng() % n;
                        if (v != -1 && w != u && w != v && !ng.has_arc(u, w) &&
                            (!oriented || !ng.has_arc(w, u)) && ng.d_in(v) > 1) {
                            ng.del_arc(u, v);
                            ng.add_arc(u, w);
                            ok = true;
                        }
                    }
                } else {
                    int u = rng() % n, x = rng() % n;
                    if (u != x && ng.d_out(u) > 0 && ng.d_out(x) > 0) {
                        auto pick = [&](int a) {
                            uint64_t m = ng.out[a];
                            int k = rng() % ng.d_out(a);
                            while (m) {
                                int b = __builtin_ctzll(m);
                                m &= m - 1;
                                if (k-- == 0) return b;
                            }
                            return -1;
                        };
                        int v = pick(u), y = pick(x);
                        if (v != -1 && y != -1 && v != y && u != y && x != v &&
                            !ng.has_arc(u, y) && !ng.has_arc(x, v) &&
                            (!oriented || (!ng.has_arc(y, u) && !ng.has_arc(v, x)))) {
                            ng.del_arc(u, v); ng.del_arc(x, y);
                            ng.add_arc(u, y); ng.add_arc(x, v);
                            ok = true;
                        }
                    }
                }
                if (!ok) continue;
                double nv = eval_obj(ng, obj);
                total_evals++;
                if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / T)) {
                    g = std::move(ng);
                    cur = nv;
                    if (cur < global_best) {
                        global_best = cur;
                        best_g = g;
                    }
                }
            }
        }
    }
    auto st = compute_stats(best_g);
    int n = best_g.n;
    if (obj == OBJ_ARGMIN_STRICT || obj == OBJ_ARGMIN_T1) {
        int min_s = 1e9;
        for (int v = 0; v < n; ++v) min_s = min(min_s, st[v].s_sz);
        int worst_m = 1e9;
        for (int v = 0; v < n; ++v) if (st[v].s_sz == min_s)
            worst_m = min(worst_m, obj == OBJ_ARGMIN_STRICT ? st[v].margin_strict : st[v].margin_t1);
        best_raw_metric = worst_m;
    } else if (obj == OBJ_MAX_STRICT) {
        int best_m = -1e9;
        for (int v = 0; v < n; ++v) best_m = max(best_m, st[v].margin_strict);
        best_raw_metric = best_m;
    } else if (obj == OBJ_SUM_D2_STRICT) {
        int s = 0;
        for (int v = 0; v < n; ++v) s += st[v].d_in * st[v].d_in * st[v].margin_strict;
        best_raw_metric = s;
    } else if (obj == OBJ_SUM_D2_T1) {
        int s = 0;
        for (int v = 0; v < n; ++v) s += st[v].d_in * st[v].d_in * st[v].margin_t1;
        best_raw_metric = s;
    } else {
        int s = 0;
        for (int v = 0; v < n; ++v) s += st[v].d_in * st[v].margin_t1;
        best_raw_metric = s;
    }
    cout << "[" << name << "] evals=" << total_evals
         << " best_raw=" << best_raw_metric << " (n=" << best_g.n << ")\n";
    if (best_raw_metric < 0 || (obj == OBJ_MAX_STRICT && best_raw_metric <= 0)) {
        print_digraph(best_g, name + " WITNESS");
    }
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    vector<int> ns = {6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28};

    run_sa("ARGMIN_STRICT_ORI_d23", OBJ_ARGMIN_STRICT, true, 2, ns, 25, 4000, 101);
    run_sa("ARGMIN_STRICT_DIG_d23", OBJ_ARGMIN_STRICT, false, 2, ns, 25, 4000, 102);
    run_sa("ARGMIN_T1_ORI_d23",     OBJ_ARGMIN_T1,     true, 2, ns, 20, 4000, 103);
    run_sa("ARGMIN_T1_DIG_d23",     OBJ_ARGMIN_T1,     false, 2, ns, 20, 4000, 104);
    run_sa("SUM_D2_STRICT_ORI_d23", OBJ_SUM_D2_STRICT, true, 2, ns, 20, 4000, 105);
    run_sa("SUM_D2_STRICT_DIG_d23", OBJ_SUM_D2_STRICT, false, 2, ns, 20, 4000, 106);
    run_sa("SUM_D2_T1_ORI_d23",     OBJ_SUM_D2_T1,     true, 2, ns, 20, 4000, 107);
    run_sa("SUM_D2_T1_DIG_d23",     OBJ_SUM_D2_T1,     false, 2, ns, 20, 4000, 108);
    run_sa("SUM_D1_T1_ORI_d23",     OBJ_SUM_D1_T1,     true, 2, ns, 15, 4000, 109);
    run_sa("SUM_D1_T1_DIG_d23",     OBJ_SUM_D1_T1,     false, 2, ns, 15, 4000, 110);
    run_sa("MAX_STRICT_ORI_d23",    OBJ_MAX_STRICT,    true, 2, ns, 20, 4000, 111);
    run_sa("MAX_STRICT_DIG_d23",    OBJ_MAX_STRICT,    false, 2, ns, 20, 4000, 112);
    return 0;
}
