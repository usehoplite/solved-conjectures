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

struct UInfo {
    int delta, t_sz, uplus_gap, a1, r1;
};

UInfo eval_v(const Digraph& D, int v) {
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t U = np | S | nS;
    uint64_t T = U & ~(np | S);
    int a1 = ((nS >> v) & 1ULL) ? 0 : 1;
    int s_cnt = __builtin_popcountll(S);
    int d_v = D.d_out(v);
    int t_cnt = __builtin_popcountll(T);
    return {s_cnt - d_v, t_cnt, (s_cnt - d_v) - t_cnt, a1, (int)__builtin_popcountll(U) - 2*(s_cnt + a1)};
}

Digraph build_sl_ck(int k, int r, int q) {
    int hubs = k * r;
    int n = hubs * (1 + q);
    Digraph D(n);
    for (int c = 0; c < k; c++) {
        int nc = (c + 1) % k;
        for (int i = 0; i < r; i++) {
            int u = c * r + i;
            for (int j = 0; j < r; j++) D.add_arc(u, nc * r + j);
            for (int p = 0; p < q; p++) {
                int pv = hubs + u * q + p;
                D.add_arc(u, pv);
                for (int i2 = 0; i2 < r; i2++) if (i2 != i) D.add_arc(pv, c * r + i2);
            }
        }
    }
    return D;
}

// SA to maximize sum_{v} (Delta(v) - |T(v)|) on oriented sink-free Delta^- <= 4
int main() {
    mt19937_64 rng(424242);
    int best_sum_ug = -1e9;
    int best_sum_ug_t1fail = -1e9;
    int best_min_ug = -1e9;
    int best_min_delta = -1e9;
    Digraph seed18 = build_sl_ck(3, 2, 2);
    Digraph seed24 = build_sl_ck(4, 2, 2);

    for (int tr = 0; tr < 120; tr++) {
        Digraph D = (tr % 3 == 0) ? seed18 : ((tr % 3 == 1) ? seed24 : Digraph(10 + (tr % 16)));
        if (tr % 3 == 2) {
            for (int i = 0; i < D.n; i++) D.add_arc(i, (i + 1) % D.n);
            for (int e = 0; e < 2 * D.n; e++) {
                int u = rng() % D.n, v = rng() % D.n;
                if (u != v && !D.has_arc(u, v) && !D.has_arc(v, u) && D.d_in(v) < 4) D.add_arc(u, v);
            }
        }
        int n = D.n;
        auto score = [&](const Digraph& G) -> double {
            int sum_ug = 0, min_ug = 1e9;
            for (int v = 0; v < G.n; v++) {
                UInfo inf = eval_v(G, v);
                sum_ug += inf.uplus_gap;
                min_ug = min(min_ug, inf.uplus_gap);
            }
            return (tr % 2 == 0) ? (double)sum_ug : (min_ug * 100.0 + sum_ug);
        };
        double cur = score(D);
        for (int st = 0; st < 2500; st++) {
            double temp = 10.0 * pow(0.01, (double)st / 2500.0);
            int mv = rng() % 4;
            int u = rng() % n, v = rng() % n, w = rng() % n;
            if (u == v) continue;
            int op = 0;
            if (mv == 0 && !D.has_arc(u, v) && !D.has_arc(v, u) && D.d_in(v) < 4) { D.add_arc(u, v); op = 1; }
            else if (mv == 1 && D.has_arc(u, v) && D.d_in(v) >= 2 && D.d_out(u) >= 2) { D.del_arc(u, v); op = 2; }
            else if (mv == 2 && D.has_arc(u, v) && !D.has_arc(v, u) && D.d_in(u) < 4 && D.d_in(v) >= 2 && D.d_out(u) >= 2) { D.del_arc(u, v); D.add_arc(v, u); op = 3; }
            else if (mv == 3 && w != u && w != v && D.has_arc(u, v) && !D.has_arc(u, w) && !D.has_arc(w, u) && D.d_in(v) >= 2 && D.d_in(w) < 4) { D.del_arc(u, v); D.add_arc(u, w); op = 4; }
            if (!op) continue;
            double ns = score(D);
            if (ns >= cur || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((ns - cur) / temp)) cur = ns;
            else {
                if (op == 1) D.del_arc(u, v);
                else if (op == 2) D.add_arc(u, v);
                else if (op == 3) { D.del_arc(v, u); D.add_arc(u, v); }
                else if (op == 4) { D.del_arc(u, w); D.add_arc(u, v); }
            }
        }
        int sum_ug = 0, min_ug = 1e9, min_d = 1e9, max_r1 = -1e9;
        for (int v = 0; v < n; v++) {
            UInfo inf = eval_v(D, v);
            sum_ug += inf.uplus_gap;
            min_ug = min(min_ug, inf.uplus_gap);
            min_d = min(min_d, inf.delta);
            max_r1 = max(max_r1, inf.r1);
        }
        best_sum_ug = max(best_sum_ug, sum_ug);
        if (max_r1 < 0) best_sum_ug_t1fail = max(best_sum_ug_t1fail, sum_ug);
        best_min_ug = max(best_min_ug, min_ug);
        best_min_delta = max(best_min_delta, min_d);
    }
    cout << "Oriented sink-free Delta^- <= 4 SA (300,000 steps):\n"
         << "  max sum(Delta - |T|) = " << best_sum_ug << "\n"
         << "  max sum(Delta - |T|) on t1-fail = " << best_sum_ug_t1fail << "\n"
         << "  max min(Delta - |T|) = " << best_min_ug << "\n"
         << "  max Delta*_W = " << best_min_delta << "\n";
    return 0;
}
