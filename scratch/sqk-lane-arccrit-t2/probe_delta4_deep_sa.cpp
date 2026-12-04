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
};

inline int margin_t1(const Digraph& D, int v) {
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0, outS = 0;
    for (int i = 0; i < D.n; ++i) {
        if (!((np >> i) & 1ULL) && (D.in[i] & ~np) == 0) { S |= (1ULL << i); outS |= D.out[i]; }
    }
    uint64_t U = np | S | outS;
    int a = ((outS >> v) & 1ULL) ? 0 : 1;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a);
}

inline int margin_t2_is(const Digraph& D, int u, int v) {
    uint64_t np = (1ULL << u) | (1ULL << v) | D.out[u] | D.out[v];
    uint64_t S = 0, outS = 0;
    for (int i = 0; i < D.n; ++i) {
        if (!((np >> i) & 1ULL) && (D.in[i] & ~np) == 0) { S |= (1ULL << i); outS |= D.out[i]; }
    }
    uint64_t U = np | S | outS;
    int a = (((outS >> u) & 1ULL) ? 0 : 1) + (((outS >> v) & 1ULL) ? 0 : 1);
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a);
}

inline int margin_t2_arc(const Digraph& D, int u, int v) {
    uint64_t np = (1ULL << u) | (1ULL << v) | D.out[u] | D.out[v];
    uint64_t S = 0, outS = 0;
    for (int i = 0; i < D.n; ++i) {
        if (!((np >> i) & 1ULL) && (D.in[i] & ~np) == 0) { S |= (1ULL << i); outS |= D.out[i]; }
    }
    uint64_t U = np | S | outS;
    int a = (((outS >> u) & 1ULL) && ((outS >> v) & 1ULL)) ? 0 : 1;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a);
}

struct EvalRes {
    int best_t1 = -1e9, best_t2_is = -1e9, best_t2_arc = -1e9;
    double soft_max = 0.0;
    int best_all() const { return max({best_t1, best_t2_is, best_t2_arc}); }
};

EvalRes eval_smooth(const Digraph& D) {
    EvalRes r;
    int vals[600];
    int cnt = 0;
    for (int u = 0; u < D.n; ++u) {
        int m1 = margin_t1(D, u);
        r.best_t1 = max(r.best_t1, m1);
        vals[cnt++] = m1;
        for (int v = u + 1; v < D.n; ++v) {
            bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
            if (!uv && !vu) {
                int m2 = margin_t2_is(D, u, v);
                r.best_t2_is = max(r.best_t2_is, m2);
                vals[cnt++] = m2;
            } else {
                if (uv) {
                    int ma = margin_t2_arc(D, u, v);
                    r.best_t2_arc = max(r.best_t2_arc, ma);
                    vals[cnt++] = ma;
                }
                if (vu) {
                    int ma = margin_t2_arc(D, v, u);
                    r.best_t2_arc = max(r.best_t2_arc, ma);
                    vals[cnt++] = ma;
                }
            }
        }
    }
    int mx = r.best_all();
    double s = 0;
    for (int i = 0; i < cnt; ++i) s += exp(1.5 * (vals[i] - mx));
    r.soft_max = mx + log(s) / 1.5;
    return r;
}

Digraph make_Ck_I2_partner(int k) {
    int H = 2 * k, n = 3 * H;
    Digraph D(n);
    for (int b = 0; b < k; ++b) {
        int nb = (b + 1) % k;
        for (int j = 0; j < 2; ++j) {
            int u = 2 * b + j, partner = 2 * b + (1 - j);
            D.add_arc(u, 2 * nb); D.add_arc(u, 2 * nb + 1);
            for (int l = 0; l < 2; ++l) {
                int lf = H + u * 2 + l;
                D.add_arc(u, lf); D.add_arc(lf, partner);
            }
        }
    }
    return D;
}

void run_seeded_sa(const string& label, const Digraph& initD, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int n = initD.n;
    int global_min = 1e9, bt1 = 0, bis = 0, barc = 0;
    Digraph bestD = initD;
    long long evals = 0;

    for (int r = 0; r < restarts; ++r) {
        Digraph D = initD;
        // Perturb slightly on restarts > 0
        if (r > 0) {
            for (int k = 0; k < (r % 5) * 3; ++k) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (D.has_arc(u, v)) {
                    if (__builtin_popcountll(D.out[u]) > 1 && __builtin_popcountll(D.in[v]) > 1)
                        D.del_arc(u, v);
                } else if (!D.has_arc(v, u) && __builtin_popcountll(D.in[v]) < 4) {
                    D.add_arc(u, v);
                }
            }
        }
        EvalRes cur = eval_smooth(D);
        evals++;
        if (cur.best_all() < global_min) {
            global_min = cur.best_all(); bt1 = cur.best_t1; bis = cur.best_t2_is; barc = cur.best_t2_arc; bestD = D;
        }
        for (int st = 0; st < steps; ++st) {
            double T = 1.0 * pow(0.01, (double)st / steps);
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            int op = 0;
            if (D.has_arc(u, v)) op = (rng() & 1) ? 2 : 3;
            else if (D.has_arc(v, u)) { swap(u, v); op = (rng() & 1) ? 2 : 3; }
            else op = 1;

            if (op == 1) {
                if (__builtin_popcountll(D.in[v]) >= 4) continue;
                D.add_arc(u, v);
            } else if (op == 2) {
                if (__builtin_popcountll(D.out[u]) <= 1 || __builtin_popcountll(D.in[v]) <= 1) continue;
                D.del_arc(u, v);
            } else {
                if (__builtin_popcountll(D.out[u]) <= 1 || __builtin_popcountll(D.in[v]) <= 1 || __builtin_popcountll(D.in[u]) >= 4) continue;
                D.del_arc(u, v); D.add_arc(v, u);
            }
            EvalRes nxt = eval_smooth(D);
            evals++;
            if (nxt.soft_max <= cur.soft_max || uniform_real_distribution<double>(0, 1)(rng) < exp((cur.soft_max - nxt.soft_max) / T)) {
                cur = nxt;
                if (cur.best_all() < global_min) {
                    global_min = cur.best_all(); bt1 = cur.best_t1; bis = cur.best_t2_is; barc = cur.best_t2_arc; bestD = D;
                }
            } else {
                if (op == 1) D.del_arc(u, v);
                else if (op == 2) D.add_arc(u, v);
                else { D.del_arc(v, u); D.add_arc(u, v); }
            }
        }
    }
    cout << "[SeededSA " << left << setw(18) << label << " n=" << setw(2) << n << "] evals=" << evals
         << " min(best_all)=" << global_min
         << " (t1=" << bt1 << ", t2_is=" << bis << ", t2_arc=" << barc << ")\n";
    if (global_min <= 0) {
        cout << "  WITNESS adj=[";
        for (int i = 0; i < bestD.n; ++i) cout << bestD.out[i] << (i + 1 < bestD.n ? "," : "");
        cout << "]\n";
    }
}

int main() {
    run_seeded_sa("C3[I2]+2partner", make_Ck_I2_partner(3), 25, 3000, 1001);
    run_seeded_sa("C4[I2]+2partner", make_Ck_I2_partner(4), 25, 3000, 1002);
    // Also test n=16, 20, 22 random 2-regular+2-leaf seeds
    for (int n : {16, 20, 22}) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        run_seeded_sa("Cycle-seed", D, 20, 3000, 2000 + n);
    }
    return 0;
}
