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
    int max_indeg() const {
        int m = 0;
        for (int i = 0; i < n; ++i) m = max(m, __builtin_popcountll(in[i]));
        return m;
    }
    int max_outdeg() const {
        int m = 0;
        for (int i = 0; i < n; ++i) m = max(m, __builtin_popcountll(out[i]));
        return m;
    }
};

inline int margin_t1(const Digraph& D, int v) {
    uint64_t np_v = (1ULL << v) | D.out[v];
    uint64_t S = 0, outS = 0;
    for (int i = 0; i < D.n; ++i) {
        if (!((np_v >> i) & 1ULL) && (D.in[i] & ~np_v) == 0) {
            S |= (1ULL << i);
            outS |= D.out[i];
        }
    }
    uint64_t U = np_v | S | outS;
    int a = ((outS >> v) & 1ULL) ? 0 : 1;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a);
}

inline int margin_t2_is(const Digraph& D, int u, int v) {
    uint64_t np_X = (1ULL << u) | (1ULL << v) | D.out[u] | D.out[v];
    uint64_t S = 0, outS = 0;
    for (int i = 0; i < D.n; ++i) {
        if (!((np_X >> i) & 1ULL) && (D.in[i] & ~np_X) == 0) {
            S |= (1ULL << i);
            outS |= D.out[i];
        }
    }
    uint64_t U = np_X | S | outS;
    int a = (((outS >> u) & 1ULL) ? 0 : 1) + (((outS >> v) & 1ULL) ? 0 : 1);
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a);
}

inline int margin_t2_arc(const Digraph& D, int u, int v) {
    uint64_t np_X = (1ULL << u) | (1ULL << v) | D.out[u] | D.out[v];
    uint64_t S = 0, outS = 0;
    for (int i = 0; i < D.n; ++i) {
        if (!((np_X >> i) & 1ULL) && (D.in[i] & ~np_X) == 0) {
            S |= (1ULL << i);
            outS |= D.out[i];
        }
    }
    uint64_t U = np_X | S | outS;
    bool u_cov = ((outS >> u) & 1ULL);
    bool v_cov = ((outS >> v) & 1ULL);
    int a = (u_cov && v_cov) ? 0 : 1;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a);
}

struct EvalRes {
    int best_t1 = -1e9;
    int best_t2_is = -1e9;
    int best_t2_arc = -1e9;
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

Digraph make_O_T5(int m) {
    int n = 5 * (1 + m);
    Digraph D(n);
    for (int x = 0; x < 5; ++x) {
        D.add_arc(x, (x + 1) % 5);
        D.add_arc(x, (x + 2) % 5);
        for (int j = 0; j < m; ++j) {
            int id = 5 + x * m + j;
            D.add_arc(x, id);
            D.add_arc(id, (x + 3) % 5);
        }
    }
    return D;
}

Digraph make_P7_sinks(int k) {
    int n = 7 * (1 + k);
    Digraph D(n);
    int qr[3] = {1, 2, 4};
    for (int x = 0; x < 7; ++x) {
        for (int d : qr) D.add_arc(x, (x + d) % 7);
        for (int j = 0; j < k; ++j) {
            int id = 7 + x * k + j;
            D.add_arc(x, id);
        }
    }
    return D;
}

Digraph make_G17_dig() {
    int n = 17;
    Digraph D(n);
    for (int b = 0; b < 3; ++b) {
        int u = 2*b, v = 2*b + 1;
        D.add_arc(u, v); D.add_arc(v, u);
        int nb = (b + 1) % 3;
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j)
                D.add_arc(2*b + i, 2*nb + j);
    }
    int cur = 6;
    int cnts[6] = {2, 2, 2, 2, 2, 1};
    for (int u = 0; u < 6; ++u)
        for (int j = 0; j < cnts[u]; ++j)
            D.add_arc(u, cur++);
    return D;
}

Digraph make_G_P11(int m) {
    int n = 11 * (1 + m);
    Digraph D(n);
    int qr[5] = {1, 3, 4, 5, 9};
    for (int x = 0; x < 11; ++x) {
        for (int d : qr) D.add_arc(x, (x + d) % 11);
        for (int j = 0; j < m; ++j) {
            int id = 11 + x * m + j;
            D.add_arc(x, id);
            D.add_arc(id, (x + 2) % 11);
        }
    }
    return D;
}

void run_sa(int mode, int n, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    vector<int> col(n);
    for (int i = 0; i < n; ++i) col[i] = i % 5;
    if (mode == 2 && col[n-1] == col[0]) {
        col[n-1] = (col[n-2] + 1) % 5;
        if (col[n-1] == col[0]) col[n-1] = (col[n-1] + 1) % 5;
    }

    auto valid_arc = [&](int u, int v) -> bool {
        if (u == v) return false;
        if (mode == 2 && col[u] == col[v]) return false;
        return true;
    };

    int global_min_all = 1e9, global_min_t1 = 1e9, global_min_is = 1e9, global_min_arc = 1e9;
    Digraph bestD;
    long long evals = 0;

    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        double p = (mode == 1 || mode == 3) ? 0.15 : 0.25;
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (D.has_arc(u, v) || D.has_arc(v, u) || !valid_arc(u, v)) continue;
                if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                    int a = u, b = v;
                    if (rng() & 1) swap(a, b);
                    if (mode == 1 && __builtin_popcountll(D.in[b]) >= 4) continue;
                    if (mode == 3 && __builtin_popcountll(D.out[a]) >= 3) continue;
                    D.add_arc(a, b);
                }
            }
        }
        EvalRes cur = evaluate(D);
        evals++;
        auto score = [&](const EvalRes& e) -> double {
            return 100.0 * e.best_all() + 1.0 * e.best_t1 + 1.0 * e.best_t2_is + 1.0 * e.best_t2_arc;
        };
        double cur_sc = score(cur);

        for (int st = 0; st < steps; ++st) {
            double T = 15.0 * pow(0.02, (double)st / steps);
            int u = rng() % n, v = rng() % n;
            if (u == v || !valid_arc(u, v)) continue;
            int op = 0;
            if (D.has_arc(u, v)) op = (rng() & 1) ? 2 : 3;
            else if (D.has_arc(v, u)) { swap(u, v); op = (rng() & 1) ? 2 : 3; }
            else op = 1;

            if (op == 1) {
                if (mode == 1 && __builtin_popcountll(D.in[v]) >= 4) continue;
                if (mode == 3 && __builtin_popcountll(D.out[u]) >= 3) continue;
                D.add_arc(u, v);
            } else if (op == 2) {
                if (__builtin_popcountll(D.out[u]) <= 1 || __builtin_popcountll(D.in[v]) <= 1) continue;
                D.del_arc(u, v);
            } else {
                if (__builtin_popcountll(D.out[u]) <= 1 || __builtin_popcountll(D.in[v]) <= 1) continue;
                if (mode == 1 && __builtin_popcountll(D.in[u]) >= 4) continue;
                if (mode == 3 && __builtin_popcountll(D.out[v]) >= 3) continue;
                D.del_arc(u, v);
                D.add_arc(v, u);
            }

            EvalRes nxt = evaluate(D);
            evals++;
            double nxt_sc = score(nxt);
            if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_sc - nxt_sc) / T)) {
                cur = nxt;
                cur_sc = nxt_sc;
                if (cur.best_all() < global_min_all) {
                    global_min_all = cur.best_all();
                    global_min_t1 = cur.best_t1;
                    global_min_is = cur.best_t2_is;
                    global_min_arc = cur.best_t2_arc;
                    bestD = D;
                }
            } else {
                if (op == 1) D.del_arc(u, v);
                else if (op == 2) D.add_arc(u, v);
                else { D.del_arc(v, u); D.add_arc(u, v); }
            }
        }
    }

    const char* names[4] = {"General-Ori-SF", "Delta-<=4-Ori-SF", "5-Col-Ori-SF", "Delta+<=3-Ori-SF"};
    cout << "[SA " << names[mode] << " n=" << n << "] evals=" << evals
         << " min(best_all)=" << global_min_all
         << " (at witness: t1=" << global_min_t1
         << ", t2_is=" << global_min_is
         << ", t2_arc=" << global_min_arc << ")\n";
    if (global_min_all < 0) {
        cout << "  !!! COUNTEREXAMPLE FOUND !!! adj=[";
        for (int i = 0; i < bestD.n; ++i) cout << bestD.out[i] << (i + 1 < bestD.n ? "," : "");
        cout << "]\n";
    }
}

int main() {
    cout << "=== BENCHMARK EVALUATION (t=1, t=2 IS, t=2 ARC) ===\n";
    auto test_bench = [&](const string& name, const Digraph& D) {
        EvalRes r = evaluate(D);
        cout << left << setw(22) << name
             << " n=" << setw(3) << D.n
             << " D-=" << setw(2) << D.max_indeg()
             << " D+=" << setw(2) << D.max_outdeg()
             << " | t1=" << setw(4) << r.best_t1
             << " t2_is=" << setw(4) << r.best_t2_is
             << " t2_arc=" << setw(4) << r.best_t2_arc
             << " | BEST=" << setw(4) << r.best_all()
             << (r.best_all() >= 0 ? " [PASS]" : " [FAIL!]") << "\n";
    };

    test_bench("D_15 = O(T5,2)", make_O_T5(2));
    test_bench("O(T5,4) n=25", make_O_T5(4));
    test_bench("O(T5,5) n=30", make_O_T5(5));
    test_bench("O(T5,7) n=40", make_O_T5(7));
    test_bench("O(T5,10) n=55", make_O_T5(10));
    test_bench("P7+2sinks (G21)", make_P7_sinks(2));
    test_bench("P7+3sinks (n=28)", make_P7_sinks(3));
    test_bench("P7+4sinks (n=35)", make_P7_sinks(4));
    test_bench("P7+5sinks (n=42)", make_P7_sinks(5));
    test_bench("G17_dig", make_G17_dig());
    test_bench("G(P11,2) n=33", make_G_P11(2));
    test_bench("G(P11,3) n=44", make_G_P11(3));
    test_bench("G(P11,4) n=55", make_G_P11(4));

    cout << "\n=== SA SEARCH ON ORIENTED SINK-FREE CLASSES ===\n";
    for (int mode = 0; mode < 4; ++mode) {
        for (int n : {10, 14, 18, 20}) {
            run_sa(mode, n, 12, 2000, 12345 + mode * 1000 + n);
        }
    }
    return 0;
}
