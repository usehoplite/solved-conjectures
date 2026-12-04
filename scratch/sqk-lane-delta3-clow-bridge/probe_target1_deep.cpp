#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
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

struct VStat {
    int s_sz, e_sz, d_out, d_in;
    bool v_in;
    int m_str, m_t1;
    bool is_sink;
};

vector<VStat> compute_stats(const Digraph& g) {
    int n = g.n;
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<VStat> st(n);
    for (int v = 0; v < n; ++v) {
        st[v].d_out = g.d_out(v);
        st[v].d_in = g.d_in(v);
        st[v].is_sink = (st[v].d_out == 0);
        uint64_t np = g.out[v] | (1ULL << v);
        uint64_t R = all & ~np;
        uint64_t S = 0;
        uint64_t rem = R;
        while (rem) {
            int u = __builtin_ctzll(rem);
            rem &= rem - 1;
            if ((g.in[u] & ~np) == 0) S |= (1ULL << u);
        }
        uint64_t nps = 0;
        uint64_t srem = S;
        while (srem) {
            int u = __builtin_ctzll(srem);
            srem &= srem - 1;
            nps |= g.out[u];
        }
        bool vin = (nps >> v) & 1ULL;
        uint64_t E = (g.out[v] | nps) & ~(1ULL << v);
        st[v].s_sz = __builtin_popcountll(S);
        st[v].e_sz = __builtin_popcountll(E);
        st[v].v_in = vin;
        st[v].m_str = st[v].e_sz - st[v].s_sz - 1;
        st[v].m_t1 = st[v].e_sz - st[v].s_sz - 1 + (vin ? 2 : 0);
    }
    return st;
}

void print_digraph(const Digraph& g, const string& label) {
    cout << "=== " << label << " (n=" << g.n << ") ===\n";
    auto st = compute_stats(g);
    for (int v = 0; v < g.n; ++v) {
        cout << "  " << v << (st[v].is_sink ? "[Z]" : "   ")
             << " (d-=" << st[v].d_in << ", d+=" << st[v].d_out
             << ", |S|=" << st[v].s_sz << ", |E|=" << st[v].e_sz
             << ", vin=" << st[v].v_in
             << ", m_str=" << st[v].m_str
             << ", m_t1=" << st[v].m_t1 << "):";
        for (int u = 0; u < g.n; ++u) if (g.has_arc(v, u)) cout << " " << u;
        cout << "\n";
    }
}

// Part A: Heavy SA on sink-free 2 <= d+ <= 3 (or 3-out-regular) trying to break ARGMIN_T1
// Also allow targeted moves that push s* up!
void run_sf_argmin(const string& name, bool oriented, int min_dout,
                   const vector<int>& ns, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int best_m = 1e9;
    int best_s_at_best_m = -1;
    int max_min_s_seen = -1;
    Digraph best_g;
    long long evals = 0;

    auto eval = [&](const Digraph& g, int& out_worst_m, int& out_min_s) {
        auto st = compute_stats(g);
        int min_s = 1e9;
        for (int v = 0; v < g.n; ++v) min_s = min(min_s, st[v].s_sz);
        int worst_m = 1e9;
        int sum_m = 0, cnt = 0;
        for (int v = 0; v < g.n; ++v) {
            if (st[v].s_sz == min_s) {
                worst_m = min(worst_m, st[v].m_t1);
                sum_m += st[v].m_t1;
                cnt++;
            }
        }
        out_worst_m = worst_m;
        out_min_s = min_s;
        return worst_m * 100.0 + (double)sum_m / cnt - min_s * 0.5;
    };

    for (int n : ns) {
        for (int r = 0; r < restarts; ++r) {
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
            int wm, ms;
            double cur = eval(g, wm, ms);
            evals++;
            if (ms > max_min_s_seen) max_min_s_seen = ms;
            if (wm < best_m) { best_m = wm; best_s_at_best_m = ms; best_g = g; }

            for (int step = 0; step < steps; ++step) {
                double T = 5.0 * pow(0.01, (double)step / steps);
                Digraph ng = g;
                int mv = rng() % 3;
                bool ok = false;
                if (mv == 0 && min_dout < 3) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v) {
                        if (ng.has_arc(u, v)) {
                            if (ng.d_out(u) > min_dout && ng.d_in(v) > 1) { ng.del_arc(u, v); ok = true; }
                        } else {
                            if (ng.d_out(u) < 3 && (!oriented || !ng.has_arc(v, u))) { ng.add_arc(u, v); ok = true; }
                        }
                    }
                } else if (mv == 1) {
                    int u = rng() % n;
                    int deg = ng.d_out(u);
                    if (deg > 0) {
                        uint64_t m = ng.out[u];
                        int k = rng() % deg, v = -1;
                        while (m) { int b = __builtin_ctzll(m); m &= m - 1; if (k-- == 0) { v = b; break; } }
                        int w = rng() % n;
                        if (v != -1 && w != u && w != v && !ng.has_arc(u, w) &&
                            (!oriented || !ng.has_arc(w, u)) && ng.d_in(v) > 1) {
                            ng.del_arc(u, v); ng.add_arc(u, w); ok = true;
                        }
                    }
                } else {
                    int u = rng() % n, x = rng() % n;
                    if (u != x && ng.d_out(u) > 0 && ng.d_out(x) > 0) {
                        auto pick = [&](int a) {
                            uint64_t m = ng.out[a]; int k = rng() % ng.d_out(a);
                            while (m) { int b = __builtin_ctzll(m); m &= m - 1; if (k-- == 0) return b; }
                            return -1;
                        };
                        int v = pick(u), y = pick(x);
                        if (v != -1 && y != -1 && v != y && u != y && x != v &&
                            !ng.has_arc(u, y) && !ng.has_arc(x, v) &&
                            (!oriented || (!ng.has_arc(y, u) && !ng.has_arc(v, x)))) {
                            ng.del_arc(u, v); ng.del_arc(x, y);
                            ng.add_arc(u, y); ng.add_arc(x, v); ok = true;
                        }
                    }
                }
                if (!ok) continue;
                int nwm, nms;
                double nv = eval(ng, nwm, nms);
                evals++;
                if (nms > max_min_s_seen) max_min_s_seen = nms;
                if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / T)) {
                    g = std::move(ng);
                    cur = nv;
                    if (nwm < best_m || (nwm == best_m && nms > best_s_at_best_m)) {
                        best_m = nwm;
                        best_s_at_best_m = nms;
                        best_g = g;
                    }
                }
            }
        }
    }
    cout << "[" << name << "] evals=" << evals
         << " best_argmin_m_t1=" << best_m
         << " (at s*=" << best_s_at_best_m << ", n=" << best_g.n << ")"
         << " max_s*_seen=" << max_min_s_seen << "\n";
    if (best_m <= 0) print_digraph(best_g, name + " TIGHT/CE");
}

// Part B: b_max = 1 (a(v) >= 1 for all non-sinks, b(v) <= 1, d+(v) <= 3, source-free)
void run_bmax1(const string& name, bool oriented, bool check_argmin,
               const vector<pair<int,int>>& nw_nz, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int best_raw = 1e9;
    Digraph best_g;
    long long evals = 0;

    auto eval = [&](const Digraph& g, int nw, int& raw) {
        auto st = compute_stats(g);
        if (check_argmin) {
            int min_s = 1e9;
            for (int v = 0; v < nw; ++v) min_s = min(min_s, st[v].s_sz);
            int wm = 1e9, sum = 0, cnt = 0;
            for (int v = 0; v < nw; ++v) {
                if (st[v].s_sz == min_s) {
                    wm = min(wm, st[v].m_t1);
                    sum += st[v].m_t1;
                    cnt++;
                }
            }
            raw = wm;
            return wm * 100.0 + (double)sum / cnt;
        } else {
            int bm = -1e9, cnt = 0;
            for (int v = 0; v < nw; ++v) {
                if (st[v].m_t1 > bm) { bm = st[v].m_t1; cnt = 1; }
                else if (st[v].m_t1 == bm) cnt++;
            }
            raw = bm;
            return bm * 100.0 + cnt * 0.5;
        }
    };

    for (auto [nw, nz] : nw_nz) {
        int n = nw + nz;
        uint64_t zmask = ((1ULL << nz) - 1ULL) << nw;
        for (int r = 0; r < restarts; ++r) {
            Digraph g(n);
            // Cycle on W = 0..nw-1
            for (int i = 0; i < nw; ++i) g.add_arc(i, (i + 1) % nw);
            // Give each sink at least 1 in-neighbor from W (respecting b(v) <= 1)
            vector<int> perm(nw);
            iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), rng);
            if (nz > nw) continue;
            for (int z = 0; z < nz; ++z) g.add_arc(perm[z], nw + z);
            // Add random arcs inside W and from W to Z (respecting d+<=3, b<=1)
            for (int i = 0; i < nw; ++i) {
                int target = 1 + (rng() % 3);
                int tries = 0;
                while (g.d_out(i) < target && tries < 50) {
                    tries++;
                    int j = rng() % n;
                    if (j == i || g.has_arc(i, j)) continue;
                    if (oriented && g.has_arc(j, i)) continue;
                    if (j >= nw && __builtin_popcountll(g.out[i] & zmask) >= 1) continue;
                    g.add_arc(i, j);
                }
            }
            int raw;
            double cur = eval(g, nw, raw);
            evals++;
            if (raw < best_raw) { best_raw = raw; best_g = g; }

            for (int step = 0; step < steps; ++step) {
                double T = 3.0 * pow(0.02, (double)step / steps);
                Digraph ng = g;
                int u = rng() % nw;
                int v = rng() % n;
                if (u == v) continue;
                bool ok = false;
                if (ng.has_arc(u, v)) {
                    int a_u = __builtin_popcountll(ng.out[u] & ~zmask);
                    bool v_is_z = (v >= nw);
                    if ((v_is_z || a_u > 1) && ng.d_in(v) > 1) {
                        ng.del_arc(u, v);
                        ok = true;
                    }
                } else {
                    int b_u = __builtin_popcountll(ng.out[u] & zmask);
                    bool v_is_z = (v >= nw);
                    if (ng.d_out(u) < 3 && (!v_is_z || b_u == 0) && (!oriented || !ng.has_arc(v, u))) {
                        ng.add_arc(u, v);
                        ok = true;
                    }
                }
                if (!ok) continue;
                int nraw;
                double nv = eval(ng, nw, nraw);
                evals++;
                if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / T)) {
                    g = std::move(ng);
                    cur = nv;
                    if (nraw < best_raw) { best_raw = nraw; best_g = g; }
                }
            }
        }
    }
    cout << "[" << name << "] evals=" << evals << " best_raw=" << best_raw << " (n=" << best_g.n << ")\n";
    if (best_raw < 0) print_digraph(best_g, name + " CE");
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    run_sf_argmin("ARGMIN_T1_ORI_d23_DEEP", true, 2, {6, 8, 10, 12, 16, 20, 24, 30, 36}, 25, 5000, 301);
    run_sf_argmin("ARGMIN_T1_DIG_d23_DEEP", false, 2, {6, 8, 10, 12, 16, 20, 24, 30, 36}, 25, 5000, 302);
    run_sf_argmin("ARGMIN_T1_ORI_3REG",     true, 3, {8, 10, 12, 16, 20, 24, 32, 40}, 20, 4000, 303);
    run_sf_argmin("ARGMIN_T1_DIG_3REG",     false, 3, {8, 10, 12, 16, 20, 24, 32, 40}, 20, 4000, 304);

    vector<pair<int,int>> bmax_sizes = {{4,2},{5,2},{5,3},{6,2},{6,3},{6,4},{7,3},{8,3},{8,4},{10,4},{10,5},{12,6}};
    run_bmax1("BMAX1_MAX_T1_ORI",    true,  false, bmax_sizes, 25, 4000, 401);
    run_bmax1("BMAX1_MAX_T1_DIG",    false, false, bmax_sizes, 25, 4000, 402);
    run_bmax1("BMAX1_ARGMIN_T1_ORI", true,  true,  bmax_sizes, 25, 4000, 403);
    run_bmax1("BMAX1_ARGMIN_T1_DIG", false, true,  bmax_sizes, 25, 4000, 404);
    return 0;
}
