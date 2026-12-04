#include <bits/stdc++.h>
using namespace std;

// Support up to 128 vertices using two uint64_t words
struct Bits {
    uint64_t lo = 0, hi = 0;
    void set(int i) { if (i < 64) lo |= (1ULL << i); else hi |= (1ULL << (i - 64)); }
    void reset(int i) { if (i < 64) lo &= ~(1ULL << i); else hi &= ~(1ULL << (i - 64)); }
    bool test(int i) const { return (i < 64) ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL); }
    int count() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
    bool empty() const { return (lo | hi) == 0; }
    Bits operator|(const Bits& o) const { return {lo | o.lo, hi | o.hi}; }
    Bits operator&(const Bits& o) const { return {lo & o.lo, hi & o.hi}; }
    Bits operator~() const { return {~lo, ~hi}; }
    Bits& operator|=(const Bits& o) { lo |= o.lo; hi |= o.hi; return *this; }
};

struct Digraph {
    int n;
    vector<Bits> out, in;
    Digraph(int n = 0) : n(n), out(n), in(n) {}
    void add_arc(int u, int v) { if (u != v) { out[u].set(v); in[v].set(u); } }
    void del_arc(int u, int v) { out[u].reset(v); in[v].reset(u); }
    bool has_arc(int u, int v) const { return out[u].test(v); }
    int max_indeg() const { int m = 0; for (int i = 0; i < n; ++i) m = max(m, in[i].count()); return m; }
    int max_outdeg() const { int m = 0; for (int i = 0; i < n; ++i) m = max(m, out[i].count()); return m; }
};

inline int margin_t1(const Digraph& D, int v) {
    Bits np = D.out[v]; np.set(v);
    Bits not_np = ~np;
    Bits S, outS;
    for (int i = 0; i < D.n; ++i) {
        if (!np.test(i) && (D.in[i] & not_np).empty()) {
            S.set(i);
            outS |= D.out[i];
        }
    }
    Bits U = np | S | outS;
    int a = outS.test(v) ? 0 : 1;
    return U.count() - 2 * (S.count() + a);
}

inline int margin_t2_is(const Digraph& D, int u, int v) {
    Bits np = D.out[u] | D.out[v]; np.set(u); np.set(v);
    Bits not_np = ~np;
    Bits S, outS;
    for (int i = 0; i < D.n; ++i) {
        if (!np.test(i) && (D.in[i] & not_np).empty()) {
            S.set(i);
            outS |= D.out[i];
        }
    }
    Bits U = np | S | outS;
    int a = (outS.test(u) ? 0 : 1) + (outS.test(v) ? 0 : 1);
    return U.count() - 2 * (S.count() + a);
}

inline int margin_t2_arc(const Digraph& D, int u, int v) {
    Bits np = D.out[u] | D.out[v]; np.set(u); np.set(v);
    Bits not_np = ~np;
    Bits S, outS;
    for (int i = 0; i < D.n; ++i) {
        if (!np.test(i) && (D.in[i] & not_np).empty()) {
            S.set(i);
            outS |= D.out[i];
        }
    }
    Bits U = np | S | outS;
    int a = (outS.test(u) && outS.test(v)) ? 0 : 1;
    return U.count() - 2 * (S.count() + a);
}

struct EvalRes {
    int best_t1 = -1e9, best_t2_is = -1e9, best_t2_arc = -1e9;
    int best_all() const { return max({best_t1, best_t2_is, best_t2_arc}); }
};

EvalRes evaluate(const Digraph& D) {
    EvalRes r;
    for (int u = 0; u < D.n; ++u) {
        r.best_t1 = max(r.best_t1, margin_t1(D, u));
        for (int v = u + 1; v < D.n; ++v) {
            bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
            if (!uv && !vu) {
                r.best_t2_is = max(r.best_t2_is, margin_t2_is(D, u, v));
            } else {
                if (uv) r.best_t2_arc = max(r.best_t2_arc, margin_t2_arc(D, u, v));
                if (vu) r.best_t2_arc = max(r.best_t2_arc, margin_t2_arc(D, v, u));
            }
        }
    }
    return r;
}

// 5-colorable oriented sink-free family: C_5[I_k] + m leaves per vertex
// Blocks B_0..B_4 of size k, B_i -> B_{i+1}, B_{i+2}
// Each vertex (i, j) has m leaves pointing to (i+4, j) (or all of B_{i+4}?)
Digraph make_C5_Ik_leaves(int k, int m, bool point_all_prev) {
    int H = 5 * k;
    int n = H * (1 + m);
    Digraph D(n);
    auto id = [&](int b, int j) { return b * k + j; };
    for (int b = 0; b < 5; ++b) {
        for (int j = 0; j < k; ++j) {
            int u = id(b, j);
            for (int nb : {(b + 1) % 5, (b + 2) % 5})
                for (int j2 = 0; j2 < k; ++j2)
                    D.add_arc(u, id(nb, j2));
            for (int l = 0; l < m; ++l) {
                int lf = H + u * m + l;
                D.add_arc(u, lf);
                int pb = (b + 4) % 5;
                if (point_all_prev) {
                    for (int j2 = 0; j2 < k; ++j2) D.add_arc(lf, id(pb, j2));
                } else {
                    D.add_arc(lf, id(pb, j));
                }
            }
        }
    }
    return D;
}

// 4-colorable / 5-colorable Cayley circulant C_n(S) + m leaves per vertex
// E.g. C_9(1,2,3) is 4-colorable? Wait: C_9 has chi<=3 if bipartite? No, 9=3*3, blocks of 3!
// C_10(1,2,3,4) -> 5-colorable? Wait: i mod 5 gives 5 colors, diffs {1,2,3,4} mod 5 are all != 0 mod 5!
// Check oriented: in Z_10, if we pick diffs {1, 2, 3, 4}, none of -d is in {1,2,3,4} (since -1=9,-2=8,-3=7,-4=6)!
// YES!! C_10(1,2,3,4) is ORIENTED, 4-regular, and 5-COLORABLE (color(x) = x mod 5)!!
// And leaves of x -> x+9 (mod 10) touch colors x%5 and (x+4)%5, so color leaf with (x+1)%5 -> 5-COLORABLE!!
Digraph make_C10_leaves(int m, int shift) {
    int n = 10 * (1 + m);
    Digraph D(n);
    int diffs[4] = {1, 2, 3, 4};
    for (int x = 0; x < 10; ++x) {
        for (int d : diffs) D.add_arc(x, (x + d) % 10);
        for (int l = 0; l < m; ++l) {
            int lf = 10 + x * m + l;
            D.add_arc(x, lf);
            D.add_arc(lf, (x + shift) % 10);
        }
    }
    return D;
}

// Even better: C_15(1,2,3,4,6,7) -> diffs != 0 mod 5, oriented (no d and 15-d both in S!), 6-regular, 5-COLORABLE!!
// Wait: 15-1=14, 15-2=13, 15-3=12, 15-4=11, 15-6=9, 15-7=8 -> NONE collide!
// 6-regular oriented 5-colorable on 15 vertices! With m leaves -> n = 15*(1+m)!
Digraph make_C15_5col_leaves(int m, int shift) {
    int n = 15 * (1 + m);
    Digraph D(n);
    int diffs[6] = {1, 2, 3, 4, 6, 7};
    for (int x = 0; x < 15; ++x) {
        for (int d : diffs) D.add_arc(x, (x + d) % 15);
        for (int l = 0; l < m; ++l) {
            int lf = 15 + x * m + l;
            D.add_arc(x, lf);
            D.add_arc(lf, (x + shift) % 15);
        }
    }
    return D;
}

// Targeted SA for Delta^- <= 4 oriented sink-free, minimizing ONLY best_t1 first!
void run_sa_delta4_t1(int n, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int global_min_t1 = 1e9;
    Digraph bestD;
    long long evals = 0;
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        double p = 0.15 + 0.10 * (r % 3);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) {
                if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
                if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                    int a = u, b = v;
                    if (rng() & 1) swap(a, b);
                    if (D.in[b].count() >= 4) continue;
                    D.add_arc(a, b);
                }
            }
        auto eval_t1 = [&](const Digraph& G) -> pair<int, double> {
            int mx = -1e9;
            vector<int> vs(G.n);
            for (int i = 0; i < G.n; ++i) { vs[i] = margin_t1(G, i); mx = max(mx, vs[i]); }
            double s = 0;
            for (int x : vs) s += exp(1.5 * (x - mx));
            return {mx, mx + log(s) / 1.5};
        };
        auto cur = eval_t1(D);
        evals++;
        for (int st = 0; st < steps; ++st) {
            double T = 1.2 * pow(0.01, (double)st / steps);
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            int op = 0;
            if (D.has_arc(u, v)) op = (rng() & 1) ? 2 : 3;
            else if (D.has_arc(v, u)) { swap(u, v); op = (rng() & 1) ? 2 : 3; }
            else op = 1;

            if (op == 1) {
                if (D.in[v].count() >= 4) continue;
                D.add_arc(u, v);
            } else if (op == 2) {
                if (D.out[u].count() <= 1 || D.in[v].count() <= 1) continue;
                D.del_arc(u, v);
            } else {
                if (D.out[u].count() <= 1 || D.in[v].count() <= 1 || D.in[u].count() >= 4) continue;
                D.del_arc(u, v); D.add_arc(v, u);
            }
            auto nxt = eval_t1(D);
            evals++;
            if (nxt.second <= cur.second || uniform_real_distribution<double>(0, 1)(rng) < exp((cur.second - nxt.second) / T)) {
                cur = nxt;
                if (cur.first < global_min_t1) {
                    global_min_t1 = cur.first;
                    bestD = D;
                }
            } else {
                if (op == 1) D.del_arc(u, v);
                else if (op == 2) D.add_arc(u, v);
                else { D.del_arc(v, u); D.add_arc(u, v); }
            }
        }
    }
    EvalRes er = evaluate(bestD);
    cout << "[Delta^-<=4 t=1 SA n=" << n << "] evals=" << evals
         << " min(best_t1)=" << global_min_t1
         << " (at witness: t2_is=" << er.best_t2_is << ", t2_arc=" << er.best_t2_arc << ")\n";
}

int main() {
    auto test_bench = [&](const string& name, const Digraph& D) {
        EvalRes r = evaluate(D);
        cout << left << setw(28) << name
             << " n=" << setw(3) << D.n
             << " D-=" << setw(2) << D.max_indeg()
             << " D+=" << setw(2) << D.max_outdeg()
             << " | t1=" << setw(4) << r.best_t1
             << " t2_is=" << setw(4) << r.best_t2_is
             << " t2_arc=" << setw(4) << r.best_t2_arc
             << " | BEST=" << setw(4) << r.best_all()
             << (r.best_all() >= 0 ? " [PASS]" : " [FAIL!]") << "\n";
    };

    cout << "=== 5-COLORABLE ORIENTED SINK-FREE FAMILIES ===\n";
    for (int m : {2, 3, 4, 5})
        test_bench("C5[I2]+" + to_string(m) + "lf(1)", make_C5_Ik_leaves(2, m, false));
    for (int m : {2, 3, 4, 5})
        test_bench("C5[I2]+" + to_string(m) + "lf(all)", make_C5_Ik_leaves(2, m, true));
    for (int m : {2, 3, 4, 5, 6})
        test_bench("C10(1234)+" + to_string(m) + "lf->x+9", make_C10_leaves(m, 9));
    for (int m : {2, 3, 4, 5, 6})
        test_bench("C10(1234)+" + to_string(m) + "lf->x+5", make_C10_leaves(m, 5));
    for (int m : {2, 3, 4, 5})
        test_bench("C15(123467)+" + to_string(m) + "lf->x+14", make_C15_5col_leaves(m, 14));
    for (int m : {2, 3, 4, 5})
        test_bench("C15(123467)+" + to_string(m) + "lf->x+10", make_C15_5col_leaves(m, 10));

    cout << "\n=== DELTA^- <= 4 ORIENTED SINK-FREE t=1 SA ===\n";
    for (int n : {12, 15, 18, 21, 24})
        run_sa_delta4_t1(n, 20, 4000, 77777 + n);

    return 0;
}
