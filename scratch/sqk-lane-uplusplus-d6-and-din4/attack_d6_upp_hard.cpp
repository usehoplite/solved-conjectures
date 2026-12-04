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
    int max_out() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, d_out(i));
        return m;
    }
    int max_in() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, d_in(i));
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
        if (cur == target) { best = min(best, cnt); return; }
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
            if (deg < best_deg) { best_deg = deg; best_bit = b; if (deg <= 1) break; }
        }
        if (best_deg == 0) return;
        for (int i = idx; i < m; i++) {
            if ((cov[i] >> best_bit) & 1ULL) dfs(i + 1, cur | cov[i], cnt + 1);
        }
    }

    int solve(const vector<uint64_t>& sets, uint64_t tgt) {
        if (tgt == 0) return 0;
        vector<uint64_t> f;
        for (uint64_t c : sets) { c &= tgt; if (c) f.push_back(c); }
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
                cur |= cov[bi]; g++;
            }
            best = min(best, g);
        }
        dfs(0, 0, 0);
        return best;
    }
};

pair<int, int> eval_v(const Digraph& D, int v) {
    int n = D.n;
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int u = 0; u < n; u++) {
        if ((np >> u) & 1ULL) continue;
        if ((D.in[u] & ~np) == 0) S |= (1ULL << u);
    }
    uint64_t T = 0, tmp = S;
    while (tmp) {
        int s = __builtin_ctzll(tmp); tmp &= tmp - 1;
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
        int s = __builtin_ctzll(tmp); tmp &= tmp - 1;
        uint64_t out_s = D.out[s];
        uint64_t out2_s = out_s, t2 = out_s;
        while (t2) { int x = __builtin_ctzll(t2); t2 &= t2 - 1; out2_s |= D.out[x]; }
        uint64_t cov = (1ULL << s) | (out_s & T) | (out2_s & S);
        if (!a1) cov |= (out2_s & np);
        sets.push_back(cov & target_mask);
    }
    SetCoverSolver sol;
    int s_rep = sol.solve(sets, target_mask);
    int u_pp = 1 + dplus + s_sz + t_sz - 2 * s_rep;
    return {u_plus, u_pp};
}

struct Score {
    int max_upp;
    int cnt_nonneg;
    int sum_pos;
};

Score score_graph(const Digraph& D) {
    int m = -1000000, cnt = 0, sp = 0;
    for (int v = 0; v < D.n; v++) {
        if (D.out[v] == 0) continue;
        auto [up, upp] = eval_v(D, v);
        m = max(m, upp);
        if (upp >= 0) { cnt++; sp += (upp + 1); }
    }
    return {m, cnt, sp};
}

Digraph make_ck_ir_qp_prevall(int k, int r, int q) {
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
                for (int b = 0; b < r; b++) D.add_arc(p, hid((i + k - 1) % k, b));
            }
        }
    }
    return D;
}

int main() {
    cout << "=== 1. Sharpness of Theorem U++ at Delta^+(D) = 7 (Oriented SC Sink-Free) ===\n";
    for (int k : {3, 4}) {
        auto D = make_ck_ir_qp_prevall(k, 3, 4);
        if (D.n <= 64) {
            auto sc = score_graph(D);
            cout << "  C_" << k << "[I_3]+4p(prev-all): n=" << D.n << " D+=" << D.max_out()
                 << " max_U++=" << sc.max_upp << " cnt_nonneg=" << sc.cnt_nonneg << "\n";
        }
    }
    for (int k : {3, 4}) {
        auto D = make_ck_ir_qp_prevall(k, 3, 3);
        if (D.n <= 64) {
            auto sc = score_graph(D);
            cout << "  C_" << k << "[I_3]+3p(prev-all): n=" << D.n << " D+=" << D.max_out()
                 << " max_U++=" << sc.max_upp << " cnt_nonneg=" << sc.cnt_nonneg << "\n";
        }
    }

    cout << "\n=== 2. Check Digons Sink-Free Delta^-(D) <= 5 under Theorem U+ ===\n";
    {
        int k = 3, r = 2, q = 3;
        int H = k * r, n = H * (1 + q);
        Digraph D(n);
        auto hid = [&](int i, int a) { return i * r + a; };
        for (int i = 0; i < k; i++) {
            for (int a = 0; a < r; a++) {
                int u = hid(i, a);
                for (int b = 0; b < r; b++) D.add_arc(u, hid((i + 1) % k, b));
                for (int j = 0; j < q; j++) {
                    int p = H + u * q + j;
                    D.add_arc(u, p);
                    D.add_arc(p, u);
                }
            }
        }
        int max_up = -1000, max_upp = -1000;
        for (int v = 0; v < n; v++) {
            auto [up, upp] = eval_v(D, v);
            max_up = max(max_up, up);
            max_upp = max(max_upp, upp);
        }
        cout << "  C_3[I_2]+3digon-p: n=" << n << " D-=" << D.max_in() << " D+=" << D.max_out()
             << " max_U+=" << max_up << " max_U++=" << max_upp << "\n";
    }
    {
        int k = 3, q = 4;
        int n = k * (1 + q);
        Digraph D(n);
        for (int i = 0; i < k; i++) {
            D.add_arc(i, (i + 1) % k);
            for (int j = 0; j < q; j++) {
                int p = k + i * q + j;
                D.add_arc(i, p);
                D.add_arc(p, i);
            }
        }
        int max_up = -1000, max_upp = -1000;
        for (int v = 0; v < n; v++) {
            auto [up, upp] = eval_v(D, v);
            max_up = max(max_up, up);
            max_upp = max(max_upp, upp);
        }
        cout << "  C_3+4digon-p:      n=" << n << " D-=" << D.max_in() << " D+=" << D.max_out()
             << " max_U+=" << max_up << " max_U++=" << max_upp << "\n";
    }
    {
        mt19937_64 rng(777);
        int min_up_d5_dig = 1000;
        for (int run = 0; run < 40; run++) {
            int n = 10 + (run % 16);
            Digraph D(n);
            for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
            for (int e = 0; e < 3 * n; e++) {
                int u = rng() % n, v = rng() % n;
                if (u != v && !D.has_arc(u, v) && D.d_in(v) < 5) D.add_arc(u, v);
            }
            auto get_up = [&]() {
                int m = -1000;
                for (int v = 0; v < n; v++) m = max(m, eval_v(D, v).first);
                return m;
            };
            int cur = get_up();
            min_up_d5_dig = min(min_up_d5_dig, cur);
            for (int step = 0; step < 3000; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool had = D.has_arc(u, v);
                if (had) {
                    if (D.d_out(u) <= 1 || D.d_in(v) <= 1) continue;
                    D.del_arc(u, v);
                } else {
                    if (D.d_in(v) >= 5) continue;
                    D.add_arc(u, v);
                }
                int nv = get_up();
                double temp = 1.0 * pow(0.05, (double)step / 3000.0);
                if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / temp)) {
                    cur = nv;
                    min_up_d5_dig = min(min_up_d5_dig, cur);
                    if (cur < 0) {
                        cout << "  FOUND DIGONS Delta^-<=5 U+ COUNTEREXAMPLE! n=" << n << " max_U+=" << cur << "\n";
                        break;
                    }
                } else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
            if (min_up_d5_dig < 0) break;
        }
        cout << "  Digons sink-free Delta^-<=5 SA (120k steps): min max_U+ = " << min_up_d5_dig << "\n";
    }

    cout << "\n=== 3. Lexicographic SA on Sink-Free Delta^+(D) <= 6 (from C_4[I_3]+3p prev-all, 400k steps) ===\n";
    mt19937_64 rng(999);
    Digraph base = make_ck_ir_qp_prevall(4, 3, 3);
    int best_upp = 1000, best_cnt = 1000;
    for (int allow_digon = 0; allow_digon <= 1; allow_digon++) {
        for (int run = 0; run < 20; run++) {
            Digraph D = base;
            int n = D.n;
            Score cur = score_graph(D);
            auto obj = [](const Score& s) { return s.max_upp * 1000.0 + s.cnt_nonneg * 10.0 + s.sum_pos * 0.5; };
            double cur_o = obj(cur);
            for (int step = 0; step < 10000; step++) {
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
                Score ns = score_graph(D);
                double no = obj(ns);
                double temp = 20.0 * pow(0.02, (double)step / 10000.0);
                if (no <= cur_o || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_o - no) / temp)) {
                    cur = ns; cur_o = no;
                    if (cur.max_upp < best_upp || (cur.max_upp == best_upp && cur.cnt_nonneg < best_cnt)) {
                        best_upp = cur.max_upp; best_cnt = cur.cnt_nonneg;
                        cout << "  [dig=" << allow_digon << " run=" << run << " step=" << step
                             << "] max_U++=" << cur.max_upp << " cnt_nonneg=" << cur.cnt_nonneg << "\n";
                        if (cur.max_upp < 0) {
                            cout << "  FOUND SINK-FREE Delta^+<=6 U++ COUNTEREXAMPLE!\n";
                            for (int i = 0; i < n; i++) {
                                cout << "    " << i << ":";
                                for (int j = 0; j < n; j++) if (D.has_arc(i, j)) cout << " " << j;
                                cout << "\n";
                            }
                            return 0;
                        }
                    }
                } else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
        }
    }
    cout << "Lex-SA done: best max_U++=" << best_upp << " (min cnt_nonneg=" << best_cnt << ")\n";
    return 0;
}
