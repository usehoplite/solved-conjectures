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
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; i++) if (out[i] == 0) return false;
        return true;
    }
    int max_out() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, d_out(i));
        return m;
    }
};

struct SetCoverSolver {
    int m;
    vector<uint64_t> cov;
    uint64_t target;
    int best;
    uint64_t suf_union[65];

    void dfs(int idx, uint64_t cur, int cnt) {
        if (cur == target) {
            best = min(best, cnt);
            return;
        }
        if (cnt + 1 >= best || idx == m) return;
        if ((cur | suf_union[idx]) != target) return;
        uint64_t rem = target & ~cur;
        int best_bit = -1, best_deg = 1000;
        uint64_t tmp = rem;
        while (tmp) {
            int b = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            int deg = 0;
            for (int i = idx; i < m; i++) if ((cov[i] >> b) & 1ULL) deg++;
            if (deg < best_deg) {
                best_deg = deg;
                best_bit = b;
                if (deg <= 1) break;
            }
        }
        if (best_deg == 0) return;
        for (int i = idx; i < m; i++) {
            if ((cov[i] >> best_bit) & 1ULL) {
                dfs(i + 1, cur | cov[i], cnt + 1);
            }
        }
    }

    int solve(const vector<uint64_t>& sets, uint64_t tgt) {
        if (tgt == 0) return 0;
        vector<uint64_t> f;
        for (uint64_t c : sets) {
            c &= tgt;
            if (c) f.push_back(c);
        }
        sort(f.begin(), f.end(), [](uint64_t a, uint64_t b) {
            return __builtin_popcountll(a) > __builtin_popcountll(b);
        });
        cov.clear();
        for (size_t i = 0; i < f.size(); i++) {
            bool dom = false;
            for (size_t j = 0; j < cov.size(); j++) {
                if ((f[i] & cov[j]) == f[i]) { dom = true; break; }
            }
            if (!dom) cov.push_back(f[i]);
        }
        m = (int)cov.size();
        suf_union[m] = 0;
        for (int i = m - 1; i >= 0; i--) suf_union[i] = suf_union[i + 1] | cov[i];
        if (suf_union[0] != tgt) return 1000000;
        target = tgt;
        best = m;
        {
            uint64_t cur = 0;
            int g = 0;
            while (cur != tgt) {
                int bi = -1, bg = -1;
                for (int i = 0; i < m; i++) {
                    int gain = __builtin_popcountll(cov[i] & ~cur);
                    if (gain > bg) { bg = gain; bi = i; }
                }
                if (bi < 0 || bg == 0) break;
                cur |= cov[bi];
                g++;
            }
            best = min(best, g);
        }
        dfs(0, 0, 0);
        return best;
    }
};

struct EvalRes {
    int u_plus;
    int u_pp;
    int s_size, t_size, s_rep_size;
};

EvalRes eval_vertex(const Digraph& D, int v) {
    int n = D.n;
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int u = 0; u < n; u++) {
        if ((np >> u) & 1ULL) continue;
        if ((D.in[u] & ~np) == 0) S |= (1ULL << u);
    }
    uint64_t T = 0;
    uint64_t tmp = S;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        T |= D.out[s];
    }
    T &= ~(np | S);
    int dplus = __builtin_popcountll(D.out[v]);
    int s_sz = __builtin_popcountll(S);
    int t_sz = __builtin_popcountll(T);
    int u_plus = 1 + dplus + t_sz - s_sz;

    bool a1 = ((D.in[v] & S) == 0);
    uint64_t target_mask = S | T;
    if (!a1) target_mask |= np;

    vector<uint64_t> sets;
    tmp = S;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint64_t cov = (1ULL << s) | (D.out[s] & T);
        uint64_t out_s = D.out[s];
        uint64_t out2_s = out_s;
        uint64_t t2 = out_s;
        while (t2) {
            int x = __builtin_ctzll(t2);
            t2 &= t2 - 1;
            out2_s |= D.out[x];
        }
        cov |= (out2_s & S);
        if (!a1) cov |= (out2_s & np);
        sets.push_back(cov & target_mask);
    }

    SetCoverSolver solver;
    int s_rep = solver.solve(sets, target_mask);
    int u_pp = 1 + dplus + s_sz + t_sz - 2 * s_rep;
    return {u_plus, u_pp, s_sz, t_sz, s_rep};
}

int eval_arc_upp(const Digraph& D, int u, int x) {
    int n = D.n;
    uint64_t B = (1ULL << u) | D.out[u] | (1ULL << x) | D.out[x];
    uint64_t S = 0;
    for (int w = 0; w < n; w++) {
        if ((B >> w) & 1ULL) continue;
        if ((D.in[w] & ~B) == 0) S |= (1ULL << w);
    }
    uint64_t T = 0;
    uint64_t tmp = S;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        T |= D.out[s];
    }
    T &= ~(B | S);
    int U_sz = __builtin_popcountll(B | S | T);

    auto out2 = [&](int v) {
        uint64_t r = (1ULL << v) | D.out[v];
        uint64_t t = D.out[v];
        while (t) {
            int y = __builtin_ctzll(t);
            t &= t - 1;
            r |= D.out[y];
        }
        return r;
    };
    uint64_t o2_u = out2(u);
    uint64_t o2_x = out2(x);
    vector<int> S_vec;
    vector<uint64_t> o2_s;
    tmp = S;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        S_vec.push_back(s);
        o2_s.push_back(out2(s));
    }

    auto min_Q0_for = [&](bool u_dom_by_Qp, bool x_dom_by_Qp) -> int {
        uint64_t already = 0;
        if (u_dom_by_Qp) already |= (1ULL << u) | D.out[u];
        if (x_dom_by_Qp) already |= (1ULL << x) | D.out[x];
        int best = 1000000;

        {
            uint64_t need_2dom = (B | S) & ~already;
            uint64_t need_1dom = T;
            uint64_t tgt = need_2dom | need_1dom;
            vector<uint64_t> sets;
            for (size_t i = 0; i < S_vec.size(); i++) {
                int s = S_vec[i];
                uint64_t c = (D.out[s] & need_1dom) | (o2_s[i] & need_2dom);
                sets.push_back(c);
            }
            SetCoverSolver sol;
            best = min(best, sol.solve(sets, tgt));
        }

        if (!u_dom_by_Qp) {
            uint64_t already_u = already | o2_u;
            uint64_t need_2dom = (B | S) & ~already_u;
            uint64_t need_1dom = T;
            uint64_t tgt = need_2dom | need_1dom;
            vector<uint64_t> sets;
            for (size_t i = 0; i < S_vec.size(); i++) {
                int s = S_vec[i];
                if (D.has_arc(s, u)) continue;
                uint64_t c = (D.out[s] & need_1dom) | (o2_s[i] & need_2dom);
                sets.push_back(c);
            }
            SetCoverSolver sol;
            int r = sol.solve(sets, tgt);
            if (r < 1000000) best = min(best, 1 + r);
        }

        if (!x_dom_by_Qp) {
            uint64_t already_x = already | o2_x;
            uint64_t need_2dom = (B | S) & ~already_x;
            uint64_t need_1dom = T;
            uint64_t tgt = need_2dom | need_1dom;
            vector<uint64_t> sets;
            for (size_t i = 0; i < S_vec.size(); i++) {
                int s = S_vec[i];
                if (D.has_arc(s, x)) continue;
                uint64_t c = (D.out[s] & need_1dom) | (o2_s[i] & need_2dom);
                sets.push_back(c);
            }
            SetCoverSolver sol;
            int r = sol.solve(sets, tgt);
            if (r < 1000000) best = min(best, 1 + r);
        }
        return best;
    };

    int worst_Q0 = 0;
    for (int du = 0; du <= 1; du++) {
        for (int dx = 0; dx <= 1; dx++) {
            int q0 = min_Q0_for(du == 1, dx == 1);
            worst_Q0 = max(worst_Q0, q0);
        }
    }
    return U_sz - 2 * worst_Q0;
}

struct GraphSummary {
    int max_u_plus;
    int max_u_pp;
    int max_arc_upp;
};

GraphSummary analyze_graph(const Digraph& D, bool do_arc = true) {
    int mu_p = -1000000, mu_pp = -1000000, ma_pp = -1000000;
    for (int v = 0; v < D.n; v++) {
        if (D.out[v] == 0) continue;
        auto r = eval_vertex(D, v);
        mu_p = max(mu_p, r.u_plus);
        mu_pp = max(mu_pp, r.u_pp);
    }
    if (do_arc) {
        for (int u = 0; u < D.n; u++) {
            uint64_t t = D.out[u];
            while (t) {
                int x = __builtin_ctzll(t);
                t &= t - 1;
                ma_pp = max(ma_pp, eval_arc_upp(D, u, x));
            }
        }
    }
    return {mu_p, mu_pp, ma_pp};
}

Digraph make_cayley_plus(int m, const vector<int>& gens, int q, const vector<int>& shifts) {
    int n = m * (1 + q);
    Digraph D(n);
    for (int h = 0; h < m; h++) {
        for (int g : gens) D.add_arc(h, (h + g) % m);
        for (int j = 0; j < q; j++) {
            int p = m + h * q + j;
            D.add_arc(h, p);
            if (j < (int)shifts.size() && shifts[j] >= 0) {
                int target = (h + shifts[j]) % m;
                D.add_arc(p, target);
            }
        }
    }
    return D;
}

Digraph make_sl_ck_ir_qp(int k, int r, int q, int pmode = 0) {
    int H = k * r;
    int n = H * (1 + q);
    Digraph D(n);
    auto hid = [&](int i, int a) { return i * r + a; };
    for (int i = 0; i < k; i++) {
        for (int a = 0; a < r; a++) {
            int u = hid(i, a);
            for (int b = 0; b < r; b++) D.add_arc(u, hid((i + 1) % k, b));
            for (int j = 0; j < q; j++) {
                int p = H + u * q + j;
                D.add_arc(u, p);
                if (pmode == 0) {
                    D.add_arc(p, hid(i, (a + 1) % r));
                } else if (pmode == 1) {
                    D.add_arc(p, hid((i + k - 1) % k, a));
                } else if (pmode == 2) {
                    for (int b = 0; b < r; b++) if (b != a) D.add_arc(p, hid(i, b));
                }
            }
        }
    }
    return D;
}

int main() {
    cout << "=== 1. Structured Families at Delta^+(D) <= 6 ===\n";
    {
        auto D = make_cayley_plus(12, {1, 3, 7}, 3, {});
        auto s = analyze_graph(D, true);
        cout << "Cay(Z_12,{1,3,7})+3sinks   (n=" << D.n << ", D+=" << D.max_out() << ", sf=" << D.is_sink_free()
             << "): U+=" << s.max_u_plus << " U++=" << s.max_u_pp << " ArcU++=" << s.max_arc_upp << "\n";
    }

    cout << "\n--- CRITICAL TEST: Cay(Z_12, {1, 3, 7}) + 3-partners (sink-free, n=48, D+=6) ---\n";
    for (int sh = 1; sh < 12; sh++) {
        auto D = make_cayley_plus(12, {1, 3, 7}, 3, {sh, sh, sh});
        bool ori = true;
        for (int u = 0; u < D.n; u++) if (D.out[u] & D.in[u]) ori = false;
        auto s = analyze_graph(D, true);
        cout << "  shift=" << setw(2) << sh << " (ori=" << ori << "): U+=" << setw(3) << s.max_u_plus
             << " U++=" << setw(3) << s.max_u_pp << " ArcU++=" << setw(3) << s.max_arc_upp << "\n";
    }

    cout << "\n--- Distinct shifts (s1, s2, s3) on Cay(Z_12, {1, 3, 7}) + 3-partners ---\n";
    int best_distinct_upp = 1000;
    for (int s1 = 1; s1 < 12; s1++) {
        for (int s2 = s1; s2 < 12; s2++) {
            for (int s3 = s2; s3 < 12; s3++) {
                auto D = make_cayley_plus(12, {1, 3, 7}, 3, {s1, s2, s3});
                auto r = analyze_graph(D, false);
                if (r.max_u_pp < best_distinct_upp) {
                    best_distinct_upp = r.max_u_pp;
                    auto full = analyze_graph(D, true);
                    cout << "  NEW MIN U++: shifts=(" << s1 << "," << s2 << "," << s3 << ") U+=" << full.max_u_plus
                         << " U++=" << full.max_u_pp << " ArcU++=" << full.max_arc_upp << "\n";
                }
            }
        }
    }

    cout << "\n--- Other Cayley bases + 3-partners ---\n";
    vector<pair<int, vector<int>>> bases = {
        {8, {1, 3, 5}},
        {10, {1, 3, 7}},
        {12, {1, 5, 9}},
        {14, {1, 3, 9}},
        {14, {1, 5, 9}},
        {16, {1, 3, 7}},
        {16, {1, 5, 9}},
        {7, {1, 2, 4}},
        {9, {1, 2, 4}},
        {11, {1, 3, 4}},
        {13, {1, 3, 9}},
    };
    for (auto& [m, gens] : bases) {
        if (m * 4 > 64) continue;
        auto Ds = make_cayley_plus(m, gens, 3, {});
        auto ss = analyze_graph(Ds, false);
        int min_sh_upp = 1000, arg_sh = -1;
        for (int sh = 1; sh < m; sh++) {
            auto Dp = make_cayley_plus(m, gens, 3, {sh, sh, sh});
            auto sp = analyze_graph(Dp, false);
            if (sp.max_u_pp < min_sh_upp) { min_sh_upp = sp.max_u_pp; arg_sh = sh; }
        }
        cout << "  Cay(Z_" << m << ", {" << gens[0] << "," << gens[1] << "," << gens[2] << "}): "
             << "3sinks U++=" << ss.max_u_pp << " | best uniform 3p (sh=" << arg_sh << ") U++=" << min_sh_upp << "\n";
    }

    cout << "\n--- SL-C_k[I_r] + qp (r+q=6) ---\n";
    for (int k : {3, 4, 5}) {
        for (int r = 2; r <= 4; r++) {
            int q = 6 - r;
            if (k * r * (1 + q) > 64) continue;
            for (int pm = 0; pm <= 2; pm++) {
                auto D = make_sl_ck_ir_qp(k, r, q, pm);
                if (D.max_out() > 6) continue;
                auto s = analyze_graph(D, false);
                cout << "  SL-C" << k << "[I" << r << "]+" << q << "p (pm=" << pm << ", n=" << D.n
                     << "): U+=" << s.max_u_plus << " U++=" << s.max_u_pp << "\n";
            }
        }
    }

    cout << "\n--- Randomized partner routing on Cay(Z_12, {1, 3, 7}) + 3p (2000 trials) ---\n";
    mt19937_64 rng(42);
    int min_rand_upp = 1000;
    for (int trial = 0; trial < 2000; trial++) {
        Digraph D = make_cayley_plus(12, {1, 3, 7}, 3, {});
        for (int h = 0; h < 12; h++) {
            for (int j = 0; j < 3; j++) {
                int p = 12 + h * 3 + j;
                int target;
                if (trial % 2 == 0) {
                    target = rng() % 12;
                    if (target == h) target = (h + 1) % 12;
                } else {
                    target = rng() % 48;
                    if (target == p || target == h) target = (h + 1) % 12;
                }
                D.add_arc(p, target);
            }
        }
        auto s = analyze_graph(D, false);
        if (s.max_u_pp < min_rand_upp) {
            min_rand_upp = s.max_u_pp;
            auto full = analyze_graph(D, true);
            cout << "  trial " << trial << ": NEW MIN U++=" << full.max_u_pp
                 << " (U+=" << full.max_u_plus << ", ArcU++=" << full.max_arc_upp << ")\n";
        }
    }

    cout << "\n=== 2. Deep SA on Sink-Free Delta^+(D) <= 6 (500,000 steps) ===\n";
    int global_min_upp = 1000;
    long long total_steps = 0;
    for (int allow_digon = 0; allow_digon <= 1; allow_digon++) {
        int local_min = 1000;
        for (int run = 0; run < 50; run++) {
            int n = 12 + (run % 19) * 2;
            if (n > 48) n = 48;
            Digraph D(n);
            for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
            int extra = n * (1 + (rng() % 4));
            for (int e = 0; e < extra; e++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.has_arc(u, v) || D.d_out(u) >= 6) continue;
                if (!allow_digon && D.has_arc(v, u)) continue;
                D.add_arc(u, v);
            }
            int cur_val = analyze_graph(D, false).max_u_pp;
            if (cur_val < local_min) local_min = cur_val;
            for (int step = 0; step < 5000; step++) {
                total_steps++;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool had = D.has_arc(u, v);
                if (had) {
                    if (D.d_out(u) <= 1 || D.d_in(v) <= 1) continue;
                    D.del_arc(u, v);
                } else {
                    if (D.d_out(u) >= 6) continue;
                    if (!allow_digon && D.has_arc(v, u)) continue;
                    D.add_arc(u, v);
                }
                int nv = analyze_graph(D, false).max_u_pp;
                double temp = 1.5 * pow(0.05, (double)step / 5000.0);
                if (nv <= cur_val || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_val - nv) / temp)) {
                    cur_val = nv;
                    if (cur_val < local_min) {
                        local_min = cur_val;
                        if (cur_val < 0) {
                            auto full = analyze_graph(D, true);
                            cout << "  FOUND U++ COUNTEREXAMPLE! allow_digon=" << allow_digon
                                 << " n=" << n << " U++=" << full.max_u_pp << " ArcU++=" << full.max_arc_upp << "\n";
                            return 0;
                        }
                    }
                } else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
        }
        cout << "  allow_digon=" << allow_digon << ": min U++ over 250,000 SA steps = " << local_min << "\n";
        global_min_upp = min(global_min_upp, local_min);
    }
    cout << "Total SA steps: " << total_steps << ", global min U++ = " << global_min_upp << "\n";
    return 0;
}
