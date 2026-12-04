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
            if (deg < best_deg) {
                best_deg = deg;
                best_bit = b;
                if (deg <= 1) break;
            }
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

int eval_upp_vertex(const Digraph& D, int v) {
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
    return 1 + dplus + s_sz + t_sz - 2 * s_rep;
}

int max_upp(const Digraph& D) {
    int best = -1000000;
    for (int v = 0; v < D.n; v++) {
        if (D.out[v] == 0) continue;
        best = max(best, eval_upp_vertex(D, v));
    }
    return best;
}

Digraph make_cayley_plus(int m, const vector<int>& gens, int q, const vector<int>& shifts) {
    int n = m * (1 + q);
    Digraph D(n);
    for (int h = 0; h < m; h++) {
        for (int g : gens) D.add_arc(h, (h + g) % m);
        for (int j = 0; j < q; j++) {
            int p = m + h * q + j;
            D.add_arc(h, p);
            if (j < (int)shifts.size() && shifts[j] >= 0) D.add_arc(p, (h + shifts[j]) % m);
        }
    }
    return D;
}

Digraph make_sl_t5_ir_qp(int r, int q, int pmode) {
    int H = 5 * r;
    int n = H * (1 + q);
    Digraph D(n);
    auto hid = [&](int i, int a) { return i * r + a; };
    for (int i = 0; i < 5; i++) {
        for (int a = 0; a < r; a++) {
            int u = hid(i, a);
            for (int g : {1, 2}) {
                for (int b = 0; b < r; b++) D.add_arc(u, hid((i + g) % 5, b));
            }
            for (int j = 0; j < q; j++) {
                int p = H + u * q + j;
                D.add_arc(u, p);
                if (pmode == 0) D.add_arc(p, hid(i, (a + 1) % r));
                else if (pmode == 1) D.add_arc(p, hid((i + 4) % 5, a));
                else if (pmode == 2) D.add_arc(p, hid((i + 3) % 5, a));
            }
        }
    }
    return D;
}

Digraph make_sl_ck_ir_qp(int k, int r, int q, int pmode) {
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
                if (pmode == 0) D.add_arc(p, hid(i, (a + 1) % r));
                else if (pmode == 1) D.add_arc(p, hid((i + k - 1) % k, a));
            }
        }
    }
    return D;
}

int main() {
    cout << "=== 1. SL-T5[I_r] + qp (2r + q <= 6) ===\n";
    for (int r = 1; r <= 3; r++) {
        int q = 6 - 2 * r;
        if (q < 0) continue;
        if (5 * r * (1 + q) > 64) continue;
        for (int pm = 0; pm <= 2; pm++) {
            if (r == 1 && pm == 0) continue;
            auto D = make_sl_t5_ir_qp(r, q, pm);
            cout << "  SL-T5[I" << r << "]+" << q << "p (pm=" << pm << ", n=" << D.n
                 << ", D+=" << D.max_out() << "): U++=" << max_upp(D) << "\n";
        }
    }

    cout << "\n=== 2. Cay(Z_12, {1,3,7}) + 3p with 2-arc partners ===\n";
    {
        vector<int> gens = {1, 3, 7};
        int best_v = 1000;
        for (int s1 = 1; s1 < 12; s1++) {
            for (int s2 = s1 + 1; s2 < 12; s2++) {
                Digraph D(48);
                for (int h = 0; h < 12; h++) {
                    for (int g : gens) D.add_arc(h, (h + g) % 12);
                    for (int j = 0; j < 3; j++) {
                        int p = 12 + h * 3 + j;
                        D.add_arc(h, p);
                        D.add_arc(p, (h + s1) % 12);
                        D.add_arc(p, (h + s2) % 12);
                    }
                }
                int v = max_upp(D);
                if (v < best_v) {
                    best_v = v;
                    cout << "  2-arc partners shifts=(" << s1 << "," << s2 << "): U++=" << v << "\n";
                }
            }
        }
    }

    cout << "\n=== 3. Seeded SA from tight U++=0 seeds (300,000 steps) ===\n";
    vector<pair<string, Digraph>> seeds;
    seeds.push_back({"Cay(Z_12,{1,3,7})+3p(sh=5)", make_cayley_plus(12, {1, 3, 7}, 3, {5, 5, 5})});
    seeds.push_back({"SL-C4[I3]+3p(pm=1)", make_sl_ck_ir_qp(4, 3, 3, 1)});
    seeds.push_back({"SL-C4[I2]+4p(pm=1)", make_sl_ck_ir_qp(4, 2, 4, 1)});
    seeds.push_back({"Cay(Z_9,{1,2,4})+3p(sh=5)", make_cayley_plus(9, {1, 2, 4}, 3, {5, 5, 5})});
    seeds.push_back({"Cay(Z_11,{1,3,4})+3p(sh=7)", make_cayley_plus(11, {1, 3, 4}, 3, {7, 7, 7})});
    seeds.push_back({"SL-T5[I2]+2p(pm=1)", make_sl_t5_ir_qp(2, 2, 1)});

    mt19937_64 rng(2026);
    for (auto& [name, base] : seeds) {
        int best_ori = max_upp(base), best_dig = max_upp(base);
        for (int allow_digon = 0; allow_digon <= 1; allow_digon++) {
            for (int run = 0; run < 5; run++) {
                Digraph D = base;
                int n = D.n;
                int cur = max_upp(D);
                for (int step = 0; step < 5000; step++) {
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
                    int nv = max_upp(D);
                    double temp = 1.0 * pow(0.05, (double)step / 5000.0);
                    if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / temp)) {
                        cur = nv;
                        if (allow_digon == 0) best_ori = min(best_ori, cur);
                        else best_dig = min(best_dig, cur);
                        if (cur < 0) {
                            cout << "  FOUND COUNTEREXAMPLE from " << name << " (digon=" << allow_digon
                                 << ", n=" << n << "): U++=" << cur << "\n";
                            for (int i = 0; i < n; i++) {
                                cout << "    " << i << ":";
                                for (int j = 0; j < n; j++) if (D.has_arc(i, j)) cout << " " << j;
                                cout << "\n";
                            }
                            return 0;
                        }
                    } else {
                        if (had) D.add_arc(u, v); else D.del_arc(u, v);
                    }
                }
            }
        }
        cout << "  seed " << setw(28) << left << name << ": min_ori=" << best_ori << " min_dig=" << best_dig << "\n";
    }
    return 0;
}
