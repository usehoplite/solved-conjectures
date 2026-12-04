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
    int sf_viol, trans_viol, thm21_def, dom_viol;
    int max_dout, max_din;
};

Eval evaluate(const Graph& g) {
    int n = g.n;
    int e = (n % 2 == 0) ? 1 : 0;
    Eval res{0, 0, 0, 0, 0, 0};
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
    return res;
}

int main() {
    Graph g = build_G(3, 4, 4);
    int n = g.n;
    Eval cur = evaluate(g);
    cout << "G(3,4,4) init: sf=" << cur.sf_viol << " tr=" << cur.trans_viol
         << " t21=" << cur.thm21_def << " dom=" << cur.dom_viol << "\n";
    int round = 0;
    while (cur.dom_viol > 0 && round < 100) {
        round++;
        int best_dom = cur.dom_viol;
        int best_u = -1, best_v = -1, best_op = -1;
        for (int u = 0; u < n; u++) {
            for (int v = 0; v < n; v++) {
                if (u == v) continue;
                bool had_uv = g.has(u, v), had_vu = g.has(v, u);
                if (had_uv) {
                    g.rem(u, v);
                    Eval e1 = evaluate(g);
                    if (e1.sf_viol == 0 && e1.trans_viol == 0 && e1.thm21_def == 0 && e1.dom_viol < best_dom) {
                        best_dom = e1.dom_viol; best_u = u; best_v = v; best_op = 0;
                    }
                    g.add(u, v);
                } else if (!had_vu) {
                    g.add(u, v);
                    Eval e1 = evaluate(g);
                    if (e1.sf_viol == 0 && e1.trans_viol == 0 && e1.thm21_def == 0 && e1.dom_viol < best_dom) {
                        best_dom = e1.dom_viol; best_u = u; best_v = v; best_op = 1;
                    }
                    g.rem(u, v);
                }
            }
        }
        if (best_u == -1) break;
        if (best_op == 0) g.rem(best_u, best_v);
        else g.add(best_u, best_v);
        cur = evaluate(g);
        cout << "Step " << round << ": op=" << (best_op ? "ADD " : "REM ")
             << best_u << "->" << best_v << " => dom=" << cur.dom_viol
             << " D+=" << cur.max_dout << " D-=" << cur.max_din << "\n";
    }
    cout << "FINAL G(3,4,4) greedy: dom=" << cur.dom_viol
         << " sf=" << cur.sf_viol << " tr=" << cur.trans_viol << " t21=" << cur.thm21_def
         << " D+=" << cur.max_dout << " D-=" << cur.max_din << "\n";
    if (cur.dom_viol == 0) {
        cout << ">>> ZERO DOM VIOLATIONS ACHIEVED!! <<<\n";
    }
    return 0;
}
