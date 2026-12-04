#include <bits/stdc++.h>
using namespace std;

struct Graph {
    int n;
    vector<uint64_t> out, in;
    Graph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add(int u, int v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); }
    void rem(int u, int v) { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
    bool has(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

Graph build_G(int k, int m, int L) {
    int stride = m * (1 + L);
    int n = k * stride;
    Graph g(n);
    auto hub = [&](int c, int j) { return ((c % k + k) % k) * stride + j; };
    auto leaf = [&](int c, int j, int l) { return ((c % k + k) % k) * stride + m + j * L + l; };
    for (int c = 0; c < k; c++) {
        for (int j = 0; j < m; j++) {
            int h = hub(c, j);
            for (int j2 = 0; j2 < m; j2++) g.add(h, hub(c + 1, j2));
            for (int l = 0; l < L; l++) {
                int lf = leaf(c, j, l);
                g.add(h, lf);
                for (int j2 = 0; j2 < m; j2++) if (j2 != j) g.add(lf, hub(c, j2));
            }
        }
    }
    return g;
}

struct Eval {
    int score;
    int sf_viol;
    int trans_viol;
    int thm21_def;
    int dom_viol;
    int max_dout;
    int max_din;
};

Eval evaluate(const Graph& g) {
    int n = g.n;
    int e = (n % 2 == 0) ? 1 : 0;
    Eval res{0, 0, 0, 0, 0, 0, 0};
    uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    for (int v = 0; v < n; v++) {
        int dout = __builtin_popcountll(g.out[v]);
        int din = __builtin_popcountll(g.in[v]);
        res.max_dout = max(res.max_dout, dout);
        res.max_din = max(res.max_din, din);
        if (dout == 0) res.sf_viol++;
        if (din == 0) res.sf_viol++;
        uint64_t nu = g.out[v], tmp = nu;
        while (tmp) {
            int w = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if (g.out[w] & nu) res.trans_viol += __builtin_popcountll(g.out[w] & nu);
        }
    }
    for (int v = 0; v < n; v++) {
        uint64_t del = g.out[v] | (1ULL << v);
        uint64_t rem = full & ~del;
        uint64_t Q0 = 0, R0 = 0;
        while (true) {
            int q = -1;
            uint64_t tmp = rem;
            while (tmp) {
                int x = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                if ((g.in[x] & rem) == 0 && (g.out[x] & rem) != 0) { q = x; break; }
            }
            if (q == -1) break;
            Q0 |= (1ULL << q);
            uint64_t oq = g.out[q] & rem;
            R0 |= oq;
            rem &= ~((1ULL << q) | oq);
        }
        uint64_t S_iso = 0, tmp = rem;
        while (tmp) {
            int x = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if ((g.in[x] & rem) == 0) S_iso |= (1ULL << x);
        }
        int s_un = 0, i_cov = 0;
        uint64_t cov_out = 0;
        tmp = S_iso;
        while (tmp) {
            int s = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            cov_out |= g.out[s];
            if (g.in[s] & R0) i_cov++;
            else s_un++;
        }
        int dout = __builtin_popcountll(g.out[v]);
        int q0c = __builtin_popcountll(Q0);
        int r0c = __builtin_popcountll(R0);
        int margin = s_un - (dout + 2 + e + (r0c - q0c) + i_cov);
        if (margin < 0) res.thm21_def += (-margin);
        if (dout > 0 && (g.out[v] & cov_out) == g.out[v]) res.dom_viol++;
    }
    res.score = 100 * res.sf_viol + 15 * res.trans_viol + 8 * res.thm21_def + 6 * res.dom_viol;
    return res;
}

void run_seeded(Graph g, int steps, int seed, const string& name) {
    mt19937_64 rng(seed);
    int n = g.n;
    Eval cur = evaluate(g);
    cout << name << " INIT: score=" << cur.score << " (sf=" << cur.sf_viol
         << " tr=" << cur.trans_viol << " t21=" << cur.thm21_def << " dom=" << cur.dom_viol << ")\n";
    Eval best = cur;
    Graph best_g = g;
    double T0 = 12.0, T1 = 0.1;
    for (int st = 0; st < steps; st++) {
        double T = T0 * pow(T1 / T0, (double)st / steps);
        int u = rng() % n, v = rng() % n;
        if (u == v) continue;
        bool had_uv = g.has(u, v), had_vu = g.has(v, u);
        int op = rng() % 2;
        if (op == 0) {
            if (had_uv) g.rem(u, v);
            else if (!had_vu) g.add(u, v);
            else continue;
        } else {
            if (had_uv) { g.rem(u, v); g.add(v, u); }
            else if (had_vu) { g.rem(v, u); g.add(u, v); }
            else continue;
        }
        Eval nxt = evaluate(g);
        int d = nxt.score - cur.score;
        if (d <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-d / T)) {
            cur = nxt;
            if (cur.score < best.score) { best = cur; best_g = g; }
        } else {
            if (had_uv) g.add(u, v); else g.rem(u, v);
            if (had_vu) g.add(v, u); else g.rem(v, u);
        }
        if (best.score == 0) break;
    }
    cout << name << " BEST: score=" << best.score << " (sf=" << best.sf_viol
         << " tr=" << best.trans_viol << " t21=" << best.thm21_def << " dom=" << best.dom_viol
         << " D+=" << best.max_dout << " D-=" << best.max_din << ")\n";
    if (best.score == 0) {
        cout << ">>> FOUND ZERO-VIOLATION WITNESS FOR " << name << "! <<<\n";
        for (int u = 0; u < n; u++) {
            cout << "ADJ " << u << ":";
            for (int v = 0; v < n; v++) if (best_g.has(u, v)) cout << " " << v;
            cout << "\n";
        }
    }
}

int main() {
    run_seeded(build_G(3, 3, 4), 80000, 11, "G(3,3,4)");
    run_seeded(build_G(3, 3, 4), 80000, 22, "G(3,3,4)_s2");
    run_seeded(build_G(3, 4, 4), 80000, 33, "G(3,4,4)");
    run_seeded(build_G(3, 3, 6), 80000, 44, "G(3,3,6)");
    return 0;
}
