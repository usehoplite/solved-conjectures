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

struct UInfo { int delta, t_sz, uplus_gap; };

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
    int s_cnt = __builtin_popcountll(S);
    int d_v = D.d_out(v);
    int t_cnt = __builtin_popcountll(T);
    return {s_cnt - d_v, t_cnt, (s_cnt - d_v) - t_cnt};
}

void test_obj(int mode, const string& name) {
    mt19937_64 rng(12345 + mode * 97);
    int best_val = -1e9;
    int best_min_d = -1e9, best_min_ug = -1e9;
    for (int tr = 0; tr < 80; tr++) {
        int n = 10 + (tr % 18);
        Digraph D(n);
        for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
        for (int e = 0; e < 2 * n; e++) {
            int u = rng() % n, v = rng() % n;
            if (u != v && !D.has_arc(u, v) && !D.has_arc(v, u) && D.d_in(v) < 4) D.add_arc(u, v);
        }
        auto eval_obj = [&](const Digraph& G) -> int {
            int sum = 0;
            for (int v = 0; v < G.n; v++) {
                UInfo inf = eval_v(G, v);
                int w = G.d_in(v) - 1;
                if (mode == 0) sum += w * inf.delta;
                else if (mode == 1) sum += w * inf.uplus_gap;
                else if (mode == 2) sum += (w > 0 ? 1 : 0) * inf.delta;
                else if (mode == 3) sum += (w > 0 ? 1 : 0) * inf.uplus_gap;
            }
            return sum;
        };
        int cur = eval_obj(D);
        for (int st = 0; st < 2000; st++) {
            double temp = 12.0 * pow(0.01, (double)st / 2000.0);
            int mv = rng() % 4;
            int u = rng() % n, v = rng() % n, w = rng() % n;
            if (u == v) continue;
            int op = 0;
            if (mv == 0 && !D.has_arc(u, v) && !D.has_arc(v, u) && D.d_in(v) < 4) { D.add_arc(u, v); op = 1; }
            else if (mv == 1 && D.has_arc(u, v) && D.d_in(v) >= 2 && D.d_out(u) >= 2) { D.del_arc(u, v); op = 2; }
            else if (mv == 2 && D.has_arc(u, v) && !D.has_arc(v, u) && D.d_in(u) < 4 && D.d_in(v) >= 2 && D.d_out(u) >= 2) { D.del_arc(u, v); D.add_arc(v, u); op = 3; }
            else if (mv == 3 && w != u && w != v && D.has_arc(u, v) && !D.has_arc(u, w) && !D.has_arc(w, u) && D.d_in(v) >= 2 && D.d_in(w) < 4) { D.del_arc(u, v); D.add_arc(u, w); op = 4; }
            if (!op) continue;
            int ns = eval_obj(D);
            if (ns >= cur || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((ns - cur) / temp)) cur = ns;
            else {
                if (op == 1) D.del_arc(u, v);
                else if (op == 2) D.add_arc(u, v);
                else if (op == 3) { D.del_arc(v, u); D.add_arc(u, v); }
                else if (op == 4) { D.del_arc(u, w); D.add_arc(u, v); }
            }
        }
        if (cur > best_val) best_val = cur;
        int md = 1e9, mug = 1e9;
        for (int v = 0; v < n; v++) {
            UInfo inf = eval_v(D, v);
            md = min(md, inf.delta);
            mug = min(mug, inf.uplus_gap);
        }
        best_min_d = max(best_min_d, md);
        best_min_ug = max(best_min_ug, mug);
    }
    cout << name << ": max=" << best_val << " (max min_Delta=" << best_min_d << ", max min_U+_gap=" << best_min_ug << ")\n";
}

int main() {
    test_obj(0, "sum (d^--1)*Delta");
    test_obj(1, "sum (d^--1)*(Delta-|T|)");
    test_obj(2, "sum [d^->=2]*Delta");
    test_obj(3, "sum [d^->=2]*(Delta-|T|)");
    return 0;
}
