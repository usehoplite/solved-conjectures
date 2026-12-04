#include <bits/stdc++.h>
using namespace std;

struct Graph {
    int n;
    vector<uint64_t> out, in;
    Graph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add(int u, int v) {
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rem(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

struct Eval {
    int score;
    int sf_viol;
    int trans_viol;
    int thm21_def;
    int dom_viol;
    int max_dout;
    int max_din;
};

Eval evaluate(const Graph& g, int max_dout_cap, int max_din_cap) {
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
        if (max_dout_cap > 0 && dout > max_dout_cap) res.sf_viol += (dout - max_dout_cap);
        if (max_din_cap > 0 && din > max_din_cap) res.sf_viol += (din - max_din_cap);
        uint64_t nu = g.out[v];
        uint64_t tmp = nu;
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
                if ((g.in[x] & rem) == 0 && (g.out[x] & rem) != 0) {
                    q = x;
                    break;
                }
            }
            if (q == -1) break;
            Q0 |= (1ULL << q);
            uint64_t oq = g.out[q] & rem;
            R0 |= oq;
            rem &= ~((1ULL << q) | oq);
        }
        uint64_t S_iso = 0;
        uint64_t tmp = rem;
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
        if (dout > 0 && (g.out[v] & cov_out) == g.out[v]) {
            res.dom_viol++;
        }
    }
    res.score = 100 * res.sf_viol + 10 * res.trans_viol + 5 * res.thm21_def + 8 * res.dom_viol;
    return res;
}

void run_sa(int n, int max_dout, int max_din, int steps, int seed, const string& label) {
    mt19937_64 rng(seed);
    Graph g(n);
    for (int i = 0; i < n; i++) g.add(i, (i + 1) % n);
    int target_m = min(n * 4, n * (n - 1) / 4);
    for (int k = 0; k < target_m; k++) {
        int u = rng() % n, v = rng() % n;
        if (u != v && !g.has(u, v) && !g.has(v, u)) g.add(u, v);
    }
    Eval cur = evaluate(g, max_dout, max_din);
    Eval best = cur;
    double T0 = 20.0, T1 = 0.2;
    for (int st = 0; st < steps; st++) {
        double T = T0 * pow(T1 / T0, (double)st / steps);
        int u = rng() % n, v = rng() % n;
        if (u == v) continue;
        int op = rng() % 3;
        bool had_uv = g.has(u, v), had_vu = g.has(v, u);
        if (op == 0) {
            if (had_uv) g.rem(u, v);
            else if (!had_vu) g.add(u, v);
            else continue;
        } else if (op == 1) {
            if (had_uv) { g.rem(u, v); g.add(v, u); }
            else if (had_vu) { g.rem(v, u); g.add(u, v); }
            else continue;
        } else {
            if (!had_uv) continue;
            int w = rng() % n;
            if (w == u || w == v || g.has(u, w) || g.has(w, u)) continue;
            g.rem(u, v);
            g.add(u, w);
            Eval nxt = evaluate(g, max_dout, max_din);
            int d = nxt.score - cur.score;
            if (d <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-d / T)) {
                cur = nxt;
                if (cur.score < best.score) best = cur;
            } else {
                g.rem(u, w);
                g.add(u, v);
            }
            if (best.score == 0) break;
            continue;
        }
        Eval nxt = evaluate(g, max_dout, max_din);
        int d = nxt.score - cur.score;
        if (d <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-d / T)) {
            cur = nxt;
            if (cur.score < best.score) best = cur;
        } else {
            if (had_uv) g.add(u, v); else g.rem(u, v);
            if (had_vu) g.add(v, u); else g.rem(v, u);
        }
        if (best.score == 0) break;
    }
    cout << label << " n=" << n << " seed=" << seed
         << " best_score=" << best.score
         << " (sf=" << best.sf_viol << " tr=" << best.trans_viol
         << " t21=" << best.thm21_def << " dom=" << best.dom_viol
         << " D+=" << best.max_dout << " D-=" << best.max_din << ")\n";
}

int main() {
    for (int n : {25, 31, 37, 45, 51}) {
        run_sa(n, 0, 0, 50000, 100 + n, "UNBOUNDED");
    }
    for (int n : {25, 31, 37}) {
        run_sa(n, 6, 0, 50000, 200 + n, "DOUT<=6  ");
    }
    for (int n : {25, 29, 35}) {
        run_sa(n, 0, 6, 50000, 300 + n, "DIN<=6   ");
    }
    return 0;
}
