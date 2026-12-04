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
};

vector<VStat> compute_stats(const Digraph& g) {
    int n = g.n;
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<VStat> st(n);
    for (int v = 0; v < n; ++v) {
        st[v].d_out = g.d_out(v);
        st[v].d_in = g.d_in(v);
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

bool is_valid(const Digraph& g, bool oriented, int min_dout) {
    for (int v = 0; v < g.n; ++v) {
        int dout = g.d_out(v), din = g.d_in(v);
        if (din < 1 || dout < min_dout || dout > 3) return false;
        if (oriented && (g.out[v] & g.in[v])) return false;
    }
    return true;
}

// Build a blowup C_k[E_3] (n = 3k, 3-out-regular, oriented, s* = 3 for all v!)
Digraph make_ck_e3(int k) {
    Digraph g(3 * k);
    for (int i = 0; i < k; ++i) {
        int j = (i + 1) % k;
        for (int a = 0; a < 3; ++a)
            for (int b = 0; b < 3; ++b)
                g.add_arc(3 * i + a, 3 * j + b);
    }
    return g;
}

// Build a blowup C_k[E_2] (n = 2k, 2-out-regular, oriented, s* = 2 for all v!)
Digraph make_ck_e2(int k) {
    Digraph g(2 * k);
    for (int i = 0; i < k; ++i) {
        int j = (i + 1) % k;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                g.add_arc(2 * i + a, 2 * j + b);
    }
    return g;
}

void print_digraph(const Digraph& g, const string& label) {
    cout << "=== " << label << " (n=" << g.n << ") ===\n";
    auto st = compute_stats(g);
    for (int v = 0; v < g.n; ++v) {
        cout << "  " << v << " (d-=" << st[v].d_in << ", d+=" << st[v].d_out
             << ", |S|=" << st[v].s_sz << ", |E|=" << st[v].e_sz
             << ", vin=" << st[v].v_in << ", m_str=" << st[v].m_str
             << ", m_t1=" << st[v].m_t1 << "):";
        for (int u = 0; u < g.n; ++u) if (g.has_arc(v, u)) cout << " " << u;
        cout << "\n";
    }
}

// SA starting from blowups & random, pushing min_s UP while minimizing worst m_t1 on argmin |S|
void run_high_s_attack(const string& name, bool oriented, int min_dout, uint64_t seed) {
    mt19937_64 rng(seed);
    int best_m = 1e9;
    int best_s_at_best_m = -1;
    int max_min_s = -1;
    Digraph best_g, max_s_g;
    long long evals = 0;

    vector<Digraph> seeds;
    for (int k : {3, 4, 5, 6, 7, 8}) {
        seeds.push_back(make_ck_e3(k));
        if (min_dout == 2) seeds.push_back(make_ck_e2(k));
    }

    auto eval = [&](const Digraph& g, int& out_wm, int& out_ms, int& out_max_m) {
        auto st = compute_stats(g);
        int ms = 1e9, max_m = -1e9;
        for (int v = 0; v < g.n; ++v) {
            ms = min(ms, st[v].s_sz);
            max_m = max(max_m, st[v].m_t1);
        }
        int wm = 1e9, sum = 0, cnt = 0;
        for (int v = 0; v < g.n; ++v) {
            if (st[v].s_sz == ms) {
                wm = min(wm, st[v].m_t1);
                sum += st[v].m_t1;
                cnt++;
            }
        }
        out_wm = wm; out_ms = ms; out_max_m = max_m;
        // Objective: minimize wm strongly, and reward higher ms!
        return wm * 100.0 + (double)sum / cnt - ms * 15.0;
    };

    for (const auto& base : seeds) {
        for (int r = 0; r < 15; ++r) {
            Digraph g = base;
            int n = g.n;
            int wm, ms, mm;
            double cur = eval(g, wm, ms, mm);
            evals++;
            if (ms > max_min_s) { max_min_s = ms; max_s_g = g; }
            if (wm < best_m || (wm == best_m && ms > best_s_at_best_m)) {
                best_m = wm; best_s_at_best_m = ms; best_g = g;
            }

            for (int step = 0; step < 5000; ++step) {
                double T = 8.0 * pow(0.01, (double)step / 5000.0);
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
                    uint64_t m = ng.out[u];
                    int k = rng() % deg, v = -1;
                    while (m) { int b = __builtin_ctzll(m); m &= m - 1; if (k-- == 0) { v = b; break; } }
                    int w = rng() % n;
                    if (v != -1 && w != u && w != v && !ng.has_arc(u, w) &&
                        (!oriented || !ng.has_arc(w, u)) && ng.d_in(v) > 1) {
                        ng.del_arc(u, v); ng.add_arc(u, w); ok = true;
                    }
                } else {
                    int u = rng() % n, x = rng() % n;
                    if (u != x) {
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
                int nwm, nms, nmm;
                double nv = eval(ng, nwm, nms, nmm);
                evals++;
                if (nms > max_min_s) { max_min_s = nms; max_s_g = ng; }
                if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / T)) {
                    g = std::move(ng);
                    cur = nv;
                    if (nwm < best_m || (nwm == best_m && nms > best_s_at_best_m)) {
                        best_m = nwm; best_s_at_best_m = nms; best_g = g;
                    }
                }
            }
        }
    }
    cout << "[" << name << "] evals=" << evals
         << " best_argmin_m_t1=" << best_m
         << " (at s*=" << best_s_at_best_m << ", n=" << best_g.n << ")"
         << " max_s*=" << max_min_s << " (n=" << max_s_g.n << ")\n";
    if (best_m <= 1) print_digraph(best_g, name + " BEST_WITNESS");
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    run_high_s_attack("HIGH_S_ORI_d23", true,  2, 601);
    run_high_s_attack("HIGH_S_DIG_d23", false, 2, 602);
    run_high_s_attack("HIGH_S_ORI_3REG", true,  3, 603);
    run_high_s_attack("HIGH_S_DIG_3REG", false, 3, 604);
    return 0;
}
