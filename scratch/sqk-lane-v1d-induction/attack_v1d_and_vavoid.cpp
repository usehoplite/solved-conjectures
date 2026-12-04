#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out;
    vector<uint32_t> in;
    Digraph(int n_=0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool source_free() const {
        for (int u = 0; u < n; ++u) if (in[u] == 0) return false;
        return true;
    }
    bool oriented() const {
        for (int u = 0; u < n; ++u) if (out[u] & in[u]) return false;
        return true;
    }
    bool strongly_connected() const {
        if (n <= 1) return true;
        uint32_t all = (1u << n) - 1;
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt;
        }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt;
        }
        return vis == all;
    }
};

struct Result {
    int min_qk;
    int worst_v1d;
    int worst_v1d_v;
    int worst_vavoid;
    int worst_vavoid_v;
    int num_small;
    int min_v1d_cnt;
    int min_vavoid_cnt;
};

struct QKSolver {
    const Digraph* D;
    int n, cap;
    uint32_t all_mask;
    vector<uint32_t> adj;
    int min_qk;
    int num_small;
    int best_v1d[24];
    int best_vavoid[24];
    int cnt_v1d[24];
    int cnt_vavoid[24];

    void dfs(int idx, uint32_t curQ, int sz, uint32_t banned, uint32_t dom1) {
        uint32_t dom2 = dom1;
        uint32_t m = dom1 & ~curQ;
        while (m) {
            int u = __builtin_ctz(m);
            dom2 |= D->out[u];
            m &= m - 1;
        }
        if (dom2 == all_mask) {
            if (sz < min_qk) min_qk = sz;
            if (sz <= cap) num_small++;
            for (int v = 0; v < n; ++v) {
                if (dom1 & (1u << v)) {
                    if (sz < best_v1d[v]) best_v1d[v] = sz;
                    if (sz <= cap) cnt_v1d[v]++;
                }
                if (!(curQ & (1u << v))) {
                    if (sz < best_vavoid[v]) best_vavoid[v] = sz;
                    if (sz <= cap) cnt_vavoid[v]++;
                }
            }
            if (sz >= cap + 1) return;
        }
        if (sz >= cap + 1) return;
        for (int v = idx; v < n; ++v) {
            if (banned & (1u << v)) continue;
            uint32_t nb = banned | (1u << v) | adj[v];
            uint32_t nd1 = dom1 | (1u << v) | D->out[v];
            dfs(v + 1, curQ | (1u << v), sz + 1, nb, nd1);
        }
    }

    Result solve(const Digraph& d) {
        D = &d;
        n = d.n;
        cap = n / 2;
        all_mask = (1u << n) - 1;
        adj.assign(n, 0);
        for (int i = 0; i < n; ++i) adj[i] = d.out[i] | d.in[i];
        min_qk = cap + 2;
        num_small = 0;
        for (int i = 0; i < n; ++i) {
            best_v1d[i] = cap + 2;
            best_vavoid[i] = cap + 2;
            cnt_v1d[i] = 0;
            cnt_vavoid[i] = 0;
        }
        dfs(0, 0, 0, 0, 0);
        Result r;
        r.min_qk = min_qk;
        r.num_small = num_small;
        r.worst_v1d = 0; r.worst_v1d_v = 0;
        r.worst_vavoid = 0; r.worst_vavoid_v = 0;
        r.min_v1d_cnt = 1000000000;
        r.min_vavoid_cnt = 1000000000;
        for (int v = 0; v < n; ++v) {
            if (best_v1d[v] > r.worst_v1d) { r.worst_v1d = best_v1d[v]; r.worst_v1d_v = v; }
            if (best_vavoid[v] > r.worst_vavoid) { r.worst_vavoid = best_vavoid[v]; r.worst_vavoid_v = v; }
            if (cnt_v1d[v] < r.min_v1d_cnt) r.min_v1d_cnt = cnt_v1d[v];
            if (cnt_vavoid[v] < r.min_vavoid_cnt) r.min_vavoid_cnt = cnt_vavoid[v];
        }
        return r;
    }
};

void print_d(const string& tag, const Digraph& d, const Result& r) {
    cout << "  [" << tag << "] n=" << d.n << " cap=" << (d.n/2)
         << " ori=" << d.oriented() << " sc=" << d.strongly_connected()
         << " min_qk=" << r.min_qk
         << " worst_v1d=" << r.worst_v1d << "(v=" << r.worst_v1d_v << ")"
         << " worst_vavoid=" << r.worst_vavoid << "(v=" << r.worst_vavoid_v << ")\n    out=[";
    for (int i = 0; i < d.n; ++i) { if (i) cout << ","; cout << d.out[i]; }
    cout << "]\n    arcs:";
    for (int u = 0; u < d.n; ++u)
        for (int v = 0; v < d.n; ++v)
            if (d.out[u] & (1u << v)) cout << " " << u << "->" << v;
    cout << "\n";
}

void exhaustive_n5_digons() {
    cout << "=== EXHAUSTIVE n=5 (ALL DIGRAPHS, INCL. DIGONS) ===\n";
    QKSolver solver;
    uint64_t sf = 0;
    int f_v1d = 0, f_vavoid = 0, f_v1d_ori = 0, f_vavoid_ori = 0;
    bool s_v1d = false, s_vav = false, s_vav_ori = false;
    int in_choices[5][15];
    for (int v = 0; v < 5; ++v) {
        int idx = 0;
        for (int m = 1; m < 16; ++m) {
            uint32_t mask = 0;
            int bit = 0;
            for (int u = 0; u < 5; ++u) {
                if (u == v) continue;
                if ((m >> bit) & 1) mask |= (1u << u);
                bit++;
            }
            in_choices[v][idx++] = mask;
        }
    }
    for (int i0 = 0; i0 < 15; ++i0)
    for (int i1 = 0; i1 < 15; ++i1)
    for (int i2 = 0; i2 < 15; ++i2)
    for (int i3 = 0; i3 < 15; ++i3)
    for (int i4 = 0; i4 < 15; ++i4) {
        Digraph d(5);
        d.in[0] = in_choices[0][i0];
        d.in[1] = in_choices[1][i1];
        d.in[2] = in_choices[2][i2];
        d.in[3] = in_choices[3][i3];
        d.in[4] = in_choices[4][i4];
        for (int v = 0; v < 5; ++v) {
            uint32_t m = d.in[v];
            while (m) {
                int u = __builtin_ctz(m);
                d.out[u] |= (1u << v);
                m &= m - 1;
            }
        }
        sf++;
        auto r = solver.solve(d);
        if (r.worst_v1d > 2) {
            f_v1d++;
            if (d.oriented()) f_v1d_ori++;
            if (!s_v1d) { s_v1d = true; print_d("FAIL V1D n=5", d, r); }
        }
        if (r.worst_vavoid > 2) {
            f_vavoid++;
            if (d.oriented()) f_vavoid_ori++;
            if (!s_vav) { s_vav = true; print_d("FAIL V-Avoid n=5", d, r); }
            if (d.oriented() && !s_vav_ori) { s_vav_ori = true; print_d("FAIL V-Avoid ori n=5", d, r); }
        }
    }
    cout << "n=5 ALL digraphs (sf=" << sf << "): V1D_fails=" << f_v1d
         << " (ori:" << f_v1d_ori << ") | V-Avoid_fails=" << f_vavoid
         << " (ori:" << f_vavoid_ori << ")\n";
}

Digraph make_tight_seed(int n, int mode, mt19937_64& rng) {
    Digraph d(n);
    if (mode == 0) {
        int i = 0;
        while (i + 2 <= n) {
            if (n - i == 3) {
                d.add_arc(i, i+1); d.add_arc(i+1, i+2); d.add_arc(i+2, i);
                i += 3;
            } else {
                d.add_arc(i, i+1); d.add_arc(i+1, i);
                i += 2;
            }
        }
        for (int u = 0; u < n; ++u)
            for (int v = u + 2; v < n; ++v)
                if ((rng() % 5) == 0) d.add_arc(u, v);
    } else if (mode == 1) {
        int i = 0;
        while (i < n) {
            int rem = n - i;
            int c = (rem == 3 || rem == 5) ? rem : ((rem == 6) ? 3 : 4);
            for (int j = 0; j < c; ++j) d.add_arc(i + j, i + (j + 1) % c);
            i += c;
        }
    } else if (mode == 2) {
        d.add_arc(0, 1); d.add_arc(1, 2); d.add_arc(2, 0);
        for (int v = 3; v < n; ++v) {
            int p = rng() % v;
            d.add_arc(p, v);
        }
    } else {
        for (int v = 0; v < n; ++v) {
            int u = rng() % (n - 1);
            if (u >= v) u++;
            d.add_arc(u, v);
        }
        int extra = rng() % (n + 1);
        for (int e = 0; e < extra; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u != v) d.add_arc(u, v);
        }
    }
    return d;
}

void run_targeted_sa() {
    cout << "\n=== TIGHT-SEEDED SA ATTACK ON V1D & V-AVOID (n=6..16) ===\n";
    mt19937_64 rng(12345);
    QKSolver solver;

    for (int target = 0; target < 2; ++target) {
        string tname = (target == 0 ? "V1D" : "V-Avoid");
        cout << "\n--- Target: " << tname << " ---\n";
        for (int allow_digons : {1, 0}) {
            cout << "  [Mode: " << (allow_digons ? "WITH DIGONS" : "ORIENTED") << "]\n";
            for (int n = 6; n <= 16; ++n) {
                int cap = n / 2;
                int best_worst = 0;
                int best_min_qk = 0;
                int fails = 0;
                bool shown = false;
                int restarts = (n <= 10 ? 120 : (n <= 13 ? 60 : 25));
                int steps = (n <= 10 ? 500 : (n <= 13 ? 250 : 120));

                for (int r = 0; r < restarts; ++r) {
                    int mode = allow_digons ? (r % 4) : (1 + (r % 3));
                    Digraph cur = make_tight_seed(n, mode, rng);
                    if (!allow_digons) {
                        for (int u = 0; u < n; ++u)
                            for (int v = u + 1; v < n; ++v)
                                if ((cur.out[u] & (1u << v)) && (cur.out[v] & (1u << u))) {
                                    cur.del_arc(v, u);
                                }
                        for (int v = 0; v < n; ++v) if (cur.in[v] == 0) {
                            for (int u = 0; u < n; ++u) if (u != v && !(cur.out[v] & (1u << u))) {
                                cur.add_arc(u, v); break;
                            }
                        }
                    }
                    if (!cur.source_free()) continue;
                    auto cur_r = solver.solve(cur);
                    auto score = [&](const Result& x) -> double {
                        int w = (target == 0 ? x.worst_v1d : x.worst_vavoid);
                        int c = (target == 0 ? x.min_v1d_cnt : x.min_vavoid_cnt);
                        return w * 10000.0 + x.min_qk * 200.0 - min(c, 500) * 5.0 - min(x.num_small, 500) * 0.2;
                    };
                    double cur_sc = score(cur_r);

                    for (int step = 0; step < steps; ++step) {
                        int w = (target == 0 ? cur_r.worst_v1d : cur_r.worst_vavoid);
                        if (w > best_worst) best_worst = w;
                        if (cur_r.min_qk > best_min_qk) best_min_qk = cur_r.min_qk;
                        if (w > cap) {
                            fails++;
                            if (!shown) {
                                shown = true;
                                print_d("!!! FAIL " + tname + " !!!", cur, cur_r);
                            }
                            break;
                        }
                        Digraph nxt = cur;
                        int move_type = rng() % 10;
                        if (move_type < 8) {
                            int u = rng() % n;
                            int v = rng() % (n - 1);
                            if (v >= u) v++;
                            if (nxt.out[u] & (1u << v)) {
                                nxt.del_arc(u, v);
                                if (!allow_digons && (rng() & 1)) nxt.add_arc(v, u);
                            } else {
                                if (!allow_digons && (nxt.out[v] & (1u << u))) nxt.del_arc(v, u);
                                nxt.add_arc(u, v);
                            }
                        } else {
                            int v = rng() % n;
                            int u = rng() % (n - 1);
                            if (u >= v) u++;
                            if (!allow_digons && (nxt.out[v] & (1u << u))) nxt.del_arc(v, u);
                            nxt.add_arc(u, v);
                        }
                        if (!nxt.source_free()) continue;
                        auto nxt_r = solver.solve(nxt);
                        double nxt_sc = score(nxt_r);
                        double temp = max(2.0, 400.0 * (1.0 - (double)step / steps));
                        if (nxt_sc >= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt_sc - cur_sc) / temp)) {
                            cur = std::move(nxt);
                            cur_r = nxt_r;
                            cur_sc = nxt_sc;
                        }
                    }
                }
                cout << "    n=" << n << " (cap=" << cap << "): fails=" << fails
                     << " best_worst=" << best_worst << " best_min_qk=" << best_min_qk << "\n";
            }
        }
    }
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    exhaustive_n5_digons();
    run_targeted_sa();
    return 0;
}
