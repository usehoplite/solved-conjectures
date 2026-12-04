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
    int best_t1 = -1e9, best_t2_is = -1e9, best_t2_arc = -1e9;
    double soft_max = 0.0;
    int best_all() const { return max({best_t1, best_t2_is, best_t2_arc}); }
};

EvalRes evaluate_full(const Digraph& D) {
    EvalRes r;
    vector<int> vals;
    vals.reserve(D.n * D.n);
    for (int u = 0; u < D.n; ++u) {
        int m1 = margin_t1(D, u);
        r.best_t1 = max(r.best_t1, m1);
        vals.push_back(m1);
        for (int v = u + 1; v < D.n; ++v) {
            bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
            if (!uv && !vu) {
                int m2 = margin_t2_is(D, u, v);
                r.best_t2_is = max(r.best_t2_is, m2);
                vals.push_back(m2);
            } else {
                if (uv) {
                    int ma = margin_t2_arc(D, u, v);
                    r.best_t2_arc = max(r.best_t2_arc, ma);
                    vals.push_back(ma);
                }
                if (vu) {
                    int ma = margin_t2_arc(D, v, u);
                    r.best_t2_arc = max(r.best_t2_arc, ma);
                    vals.push_back(ma);
                }
            }
        }
    }
    int mx = r.best_all();
    double sum_exp = 0.0;
    for (int x : vals) sum_exp += exp(1.5 * (x - mx));
    r.soft_max = mx + log(sum_exp) / 1.5;
    return r;
}

// Corrected O(T5, m): x -> v_{x,j} -> x + shift (mod 5)
Digraph make_O_T5_shift(int m, int shift) {
    int n = 5 * (1 + m);
    Digraph D(n);
    for (int x = 0; x < 5; ++x) {
        D.add_arc(x, (x + 1) % 5);
        D.add_arc(x, (x + 2) % 5);
        for (int j = 0; j < m; ++j) {
            int id = 5 + x * m + j;
            D.add_arc(x, id);
            D.add_arc(id, (x + shift) % 5);
        }
    }
    return D;
}

// O(P7, m): P7 + m leaves per vertex x -> v_{x,j} -> x + shift (mod 7)
Digraph make_O_P7_shift(int m, int shift) {
    int n = 7 * (1 + m);
    Digraph D(n);
    int qr[3] = {1, 2, 4};
    for (int x = 0; x < 7; ++x) {
        for (int d : qr) D.add_arc(x, (x + d) % 7);
        for (int j = 0; j < m; ++j) {
            int id = 7 + x * m + j;
            D.add_arc(x, id);
            D.add_arc(id, (x + shift) % 7);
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

// Blowup / subdivided leaf gadget for Delta^- <= 4:
// Start from P_7 (d^-=3), each hub x -> v_{x,1} -> v_{x,2} -> ... -> x+3
// Or tournament T_k with leaf trees!
Digraph make_P7_leaf_trees(int depth_leaves) {
    // Each x in P_7 has 1 child c_x (d^-=1), c_x has depth_leaves children l_{x,j} (d^-=1)
    // and all l_{x,j} point to ... wait: if l_{x,j} point to hubs, hub indeg increases!
    // Instead, l_{x,j} point to c_{x+3}! Then hub indeg stays 3, c_x indeg = 1 + depth_leaves!
    // For depth_leaves = 3, c_x has indeg 4, hub has indeg 3 -> Delta^- = 4!!
    int n = 7 * (2 + depth_leaves);
    Digraph D(n);
    int qr[3] = {1, 2, 4};
    for (int x = 0; x < 7; ++x) {
        for (int d : qr) D.add_arc(x, (x + d) % 7);
        int cx = 7 + x;
        D.add_arc(x, cx);
        for (int j = 0; j < depth_leaves; ++j) {
            int lx = 14 + x * depth_leaves + j;
            D.add_arc(cx, lx);
            D.add_arc(lx, 7 + (x + 3) % 7);
        }
    }
    return D;
}

void run_smooth_sa(int mode, int n, int restarts, int steps, uint64_t seed) {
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
        // Start denser or sparse depending on restart
        double p = (r % 3 == 0) ? 0.12 : ((r % 3 == 1) ? 0.25 : 0.40);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (D.has_arc(u, v) || D.has_arc(v, u) || !valid_arc(u, v)) continue;
                if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                    int a = u, b = v;
                    if (rng() & 1) swap(a, b);
                    if (mode == 1 && __builtin_popcountll(D.in[b]) >= 4) continue;
                    D.add_arc(a, b);
                }
            }
        }
        EvalRes cur = evaluate_full(D);
        evals++;
        double cur_sc = cur.soft_max;

        for (int st = 0; st < steps; ++st) {
            double T = 1.5 * pow(0.01, (double)st / steps);
            int u = rng() % n, v = rng() % n;
            if (u == v || !valid_arc(u, v)) continue;
            int op = 0;
            if (D.has_arc(u, v)) op = (rng() & 1) ? 2 : 3;
            else if (D.has_arc(v, u)) { swap(u, v); op = (rng() & 1) ? 2 : 3; }
            else op = 1;

            if (op == 1) {
                if (mode == 1 && __builtin_popcountll(D.in[v]) >= 4) continue;
                D.add_arc(u, v);
            } else if (op == 2) {
                if (__builtin_popcountll(D.out[u]) <= 1 || __builtin_popcountll(D.in[v]) <= 1) continue;
                D.del_arc(u, v);
            } else {
                if (__builtin_popcountll(D.out[u]) <= 1 || __builtin_popcountll(D.in[v]) <= 1) continue;
                if (mode == 1 && __builtin_popcountll(D.in[u]) >= 4) continue;
                D.del_arc(u, v);
                D.add_arc(v, u);
            }

            EvalRes nxt = evaluate_full(D);
            evals++;
            double nxt_sc = nxt.soft_max;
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

    const char* names[3] = {"General-Ori-SF", "Delta-<=4-Ori-SF", "5-Col-Ori-SF"};
    cout << "[SmoothSA " << names[mode] << " n=" << n << "] evals=" << evals
         << " min(best_all)=" << global_min_all
         << " (t1=" << global_min_t1
         << ", t2_is=" << global_min_is
         << ", t2_arc=" << global_min_arc << ")\n";
    if (global_min_all <= 1) {
        cout << "  witness adj=[";
        for (int i = 0; i < bestD.n; ++i) cout << bestD.out[i] << (i + 1 < bestD.n ? "," : "");
        cout << "]\n";
    }
}

int main() {
    auto test_bench = [&](const string& name, const Digraph& D) {
        EvalRes r = evaluate_full(D);
        cout << left << setw(24) << name
             << " n=" << setw(3) << D.n
             << " D-=" << setw(2) << D.max_indeg()
             << " D+=" << setw(2) << D.max_outdeg()
             << " | t1=" << setw(4) << r.best_t1
             << " t2_is=" << setw(4) << r.best_t2_is
             << " t2_arc=" << setw(4) << r.best_t2_arc
             << " | BEST=" << setw(4) << r.best_all()
             << (r.best_all() >= 0 ? " [PASS]" : " [FAIL!]") << "\n";
    };

    cout << "=== O(T5, m) SHIFT=4 (5-COLORABLE!) ===\n";
    for (int m : {2, 4, 5, 6, 7, 8, 10})
        test_bench("O(T5," + to_string(m) + ")->x+4", make_O_T5_shift(m, 4));

    cout << "\n=== O(P7, m) SHIFT=3 (NON-QR) ===\n";
    for (int m : {1, 2, 3, 4, 5, 6, 7})
        test_bench("O(P7," + to_string(m) + ")->x+3", make_O_P7_shift(m, 3));

    cout << "\n=== P7 + k SINKS/V (Delta^- = 3, d^-(z) = 1) ===\n";
    for (int k : {2, 3, 4, 5, 6, 7})
        test_bench("P7+" + to_string(k) + "sinks", make_P7_sinks(k));

    cout << "\n=== P7 LEAF TREES (Delta^- <= 4, ORIENTED SINK-FREE!) ===\n";
    for (int dl : {1, 2, 3})
        test_bench("P7_leaftree(dl=" + to_string(dl) + ")", make_P7_leaf_trees(dl));

    cout << "\n=== SMOOTH-MAX SA (General, Delta^-<=4, 5-Col, n=12,16,20) ===\n";
    for (int mode = 0; mode < 3; ++mode) {
        for (int n : {12, 16, 20}) {
            run_smooth_sa(mode, n, 18, 3000, 99999 + mode * 1000 + n);
        }
    }
    return 0;
}
