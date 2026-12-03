#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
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

u64 cov1_of(const Digraph& D, u64 Q) {
    u64 c = Q;
    u64 tmp = Q;
    while (tmp) {
        int v = __builtin_ctzll(tmp);
        c |= D.out[v];
        tmp &= tmp - 1;
    }
    return c;
}

u64 cov2_of(const Digraph& D, u64 Q) {
    u64 c1 = cov1_of(D, Q);
    u64 c2 = c1;
    u64 tmp = c1;
    while (tmp) {
        int v = __builtin_ctzll(tmp);
        c2 |= D.out[v];
        tmp &= tmp - 1;
    }
    return c2;
}

bool is_indep(const Digraph& D, u64 Q) {
    u64 tmp = Q;
    while (tmp) {
        int v = __builtin_ctzll(tmp);
        if (D.out[v] & Q) return false;
        tmp &= tmp - 1;
    }
    return true;
}

// Find an out-kernel of a bipartite induced subgraph D[A U B] (A, B independent).
// Richardson / Gale-Shapley / iterative absorption:
// Start with K = A (covers A); while some b in B is uncovered (no arc from K to b):
// Wait: in out-domination convention, a kernel K satisfies K indep and N^+[K] = A U B.
// Simple exact construction for bipartite D[A U B]:
// Repeat: find any vertex v in A U B with no in-neighbor in A U B? No, can have even cycles!
// Standard bipartite kernel algorithm (Maffray / Richardson):
// Let X = A. Repeat:
//   U_B = B \ N^+(X)  (uncovered in B)
//   if U_B == 0: return X
//   Wait: U_B has no arcs from X. Remove from X any a in X that has an arc FROM U_B? No, that could uncover B!
//   Correct bipartite kernel (Knuth / Gale-Shapley style):
//   Keep current subset X subseteq A (starts as X = A).
//   At each step, let Y = B \ N^+(X) (vertices of B not beaten by X).
//   If no arc from Y to X, then X U Y is a kernel!
//   Otherwise, remove from X all vertices beaten by Y: X' = X \ N^+(Y).
//   Since X shrinks monotonically, this terminates in <= |A| steps, and at termination X U Y is a kernel!
u64 bipartite_kernel(const Digraph& D, u64 A, u64 B) {
    u64 X = A;
    while (true) {
        u64 outX = 0, tmp = X;
        while (tmp) { int v = __builtin_ctzll(tmp); outX |= D.out[v]; tmp &= tmp - 1; }
        u64 Y = B & ~outX;
        u64 outY = 0; tmp = Y;
        while (tmp) { int v = __builtin_ctzll(tmp); outY |= D.out[v]; tmp &= tmp - 1; }
        if ((X & outY) == 0) {
            return X | Y;
        }
        X &= ~outY;
    }
}

// For a 4-coloring I[0..3], build the 24-permutation greedy color-lifting QKs AND the 6+12 pair-lift QKs.
vector<u64> build_4col_family(const Digraph& D, const vector<u64>& I, bool include_perms = true, bool include_pairs = true) {
    vector<u64> masks;
    u64 full = (1ULL << D.n) - 1ULL;

    // 1. 24 permutations: for pi = (a, b, c, d):
    //    Start from Q = empty, S = empty.
    //    Wait: lifting order (a -> b -> c -> d):
    //    Actually, for independent sets, lifting from LAST to FIRST:
    //    Q_1 = I_a (independent)
    //    Let W_1 = V \ N^+[I_a]; ...
    //    More simply, recursively lift:
    //    lift(I_a, Q_rest): Q_rest is a QK of D[V \ N^+[I_a]], return Q_rest U (I_a \ N^+[Q_rest]).
    if (include_perms) {
        vector<int> p = {0, 1, 2, 3};
        do {
            // Base: Q in D[W3] where W3 subseteq I_{p[3]} -> Q = W3
            // Wait: we compute W0 = V, W1 = W0 \ N^+[I_{p[0]} cap W0], W2 = W1 \ N^+[I_{p[1]} cap W1], W3 = W2 \ N^+[I_{p[2]} cap W2]
            u64 W[4];
            W[0] = full;
            for (int k = 0; k < 3; ++k) {
                u64 Ik = I[p[k]] & W[k];
                W[k + 1] = W[k] & ~cov1_of(D, Ik);
            }
            u64 Q = W[3]; // subset of I_{p[3]}
            for (int k = 2; k >= 0; --k) {
                u64 Ik = I[p[k]] & W[k];
                Q |= (Ik & ~cov1_of(D, Q));
            }
            // Verify Q is a QK of D
            if (!is_indep(D, Q) || cov2_of(D, Q) != full) {
                cerr << "BUG: perm Q not QK!\n"; exit(1);
            }
            masks.push_back(cov1_of(D, Q));
        } while (next_permutation(p.begin(), p.end()));
    }

    // 2. 6 pair-lifts (both orders of bipartite kernel: A-first and B-first!):
    if (include_pairs) {
        for (int a = 0; a < 4; ++a) {
            for (int b = a + 1; b < 4; ++b) {
                int c = -1, d = -1;
                for (int x = 0; x < 4; ++x) if (x != a && x != b) { if (c == -1) c = x; else d = x; }
                u64 S = I[a] | I[b];
                u64 U = (I[c] | I[d]) & ~cov1_of(D, S);
                for (int ordU = 0; ordU < 2; ++ordU) {
                    u64 QU = (ordU == 0) ? bipartite_kernel(D, I[c] & U, I[d] & U)
                                         : bipartite_kernel(D, I[d] & U, I[c] & U);
                    u64 covQU = cov1_of(D, QU);
                    for (int ordS = 0; ordS < 2; ++ordS) {
                        u64 KS = (ordS == 0) ? bipartite_kernel(D, I[a] & ~covQU, I[b] & ~covQU)
                                             : bipartite_kernel(D, I[b] & ~covQU, I[a] & ~covQU);
                        u64 Q = QU | KS;
                        if (!is_indep(D, Q) || cov2_of(D, Q) != full) {
                            cerr << "BUG: pair Q not QK!\n"; exit(1);
                        }
                        masks.push_back(cov1_of(D, Q));
                    }
                }
            }
        }
        // 3. 12 single-class lifts of 3-colorable pair-lifts:
        for (int a = 0; a < 4; ++a) {
            u64 W = full & ~cov1_of(D, I[a]);
            vector<int> rem;
            for (int x = 0; x < 4; ++x) if (x != a) rem.push_back(x);
            for (int idx_d = 0; idx_d < 3; ++idx_d) {
                int d = rem[idx_d];
                int b = rem[(idx_d + 1) % 3], c = rem[(idx_d + 2) % 3];
                u64 S = (I[b] | I[c]) & W;
                u64 U = (I[d] & W) & ~cov1_of(D, S);
                u64 covU = cov1_of(D, U);
                for (int ordS = 0; ordS < 2; ++ordS) {
                    u64 KS = (ordS == 0) ? bipartite_kernel(D, (I[b] & W) & ~covU, (I[c] & W) & ~covU)
                                         : bipartite_kernel(D, (I[c] & W) & ~covU, (I[b] & W) & ~covU);
                    u64 QW = U | KS;
                    u64 Q = QW | (I[a] & ~cov1_of(D, QW));
                    if (!is_indep(D, Q) || cov2_of(D, Q) != full) {
                        cerr << "BUG: single+pair Q not QK!\n"; exit(1);
                    }
                    masks.push_back(cov1_of(D, Q));
                }
            }
        }
    }

    sort(masks.begin(), masks.end());
    masks.erase(unique(masks.begin(), masks.end()), masks.end());
    return masks;
}

void project_simplex(vector<double>& x) {
    int n = (int)x.size();
    vector<double> u = x;
    sort(u.begin(), u.end(), greater<double>());
    double cssv = 0.0;
    int rho = -1;
    for (int i = 0; i < n; ++i) {
        cssv += u[i];
        double t = (cssv - 1.0) / (i + 1);
        if (u[i] - t > 0) rho = i;
    }
    double theta = (accumulate(u.begin(), u.begin() + rho + 1, 0.0) - 1.0) / (rho + 1);
    for (int i = 0; i < n; ++i) x[i] = max(0.0, x[i] - theta);
}

double eval_psi(int n, const vector<u64>& masks, const vector<double>& f, int* argmax_idx = nullptr, double* out_phi = nullptr) {
    double best = -1e18;
    int bi = -1;
    for (int i = 0; i < (int)masks.size(); ++i) {
        u64 m = masks[i];
        double s = 0.0;
        while (m) { int v = __builtin_ctzll(m); s += f[v]; m &= m - 1; }
        if (s > best) { best = s; bi = i; }
    }
    double l2 = 0.0;
    for (int v = 0; v < n; ++v) l2 += f[v] * f[v];
    double phi = best - 0.5 - 0.5 * l2;
    if (argmax_idx) *argmax_idx = bi;
    if (out_phi) *out_phi = phi;
    double denom = 1.0 - l2;
    if (denom < 1e-8) return 1e9;
    return phi / denom;
}

struct OptResult { double min_psi, min_phi; vector<double> best_f; };

OptResult minimize_psi(int n, const vector<u64>& masks, mt19937_64& rng, int restarts = 12, int iters = 200) {
    OptResult res{1e18, 1e18, vector<double>(n, 1.0 / n)};
    u64 full = (1ULL << n) - 1ULL;
    for (u64 m : masks) if (m == full) return {0.5, 0.5 * (1.0 - 1.0 / n), res.best_f};
    uniform_real_distribution<double> U(0, 1);
    vector<double> g(n);
    auto run_from = [&](vector<double> f) {
        double best_psi = 1e18;
        vector<double> best_f = f;
        for (int t = 0; t < iters; ++t) {
            int bi = 0; double phi = 0;
            double psi = eval_psi(n, masks, f, &bi, &phi);
            if (psi < best_psi) { best_psi = psi; best_f = f; }
            double l2 = 0; for (double x : f) l2 += x * x;
            double denom = max(1e-6, 1.0 - l2);
            double S = phi + 0.5 + 0.5 * l2;
            u64 m = masks[bi];
            double gn = 0;
            for (int v = 0; v < n; ++v) {
                double iv = ((m >> v) & 1ULL) ? 1.0 : 0.0;
                g[v] = (iv * denom + 2.0 * f[v] * (S - 1.0)) / (denom * denom);
                gn += g[v] * g[v];
            }
            gn = sqrt(max(1e-12, gn));
            double step = 0.25 / sqrt(t + 4.0);
            for (int v = 0; v < n; ++v) f[v] -= step * (g[v] / gn);
            project_simplex(f);
        }
        double fphi = 0, fpsi = eval_psi(n, masks, best_f, nullptr, &fphi);
        if (fpsi < res.min_psi) { res.min_psi = fpsi; res.min_phi = fphi; res.best_f = best_f; }
    };
    run_from(vector<double>(n, 1.0 / n));
    for (int r = 1; r < restarts; ++r) {
        vector<double> f(n, 0.0);
        double s = 0;
        for (int i = 0; i < n; ++i) { f[i] = -log(max(1e-12, U(rng))); s += f[i]; }
        for (int i = 0; i < n; ++i) f[i] /= s;
        run_from(f);
    }
    return res;
}

int main() {
    mt19937_64 rng(99999ULL);
    cout << "=== Testing constructive 4-colorable QK families against Quadratic LQK ===\n";
    for (int mode = 0; mode < 3; ++mode) {
        string mname = (mode == 0) ? "24-perms ONLY" : (mode == 1 ? "Pair+SinglePair ONLY" : "Union (24-perms + Pair + SinglePair)");
        bool inc_p = (mode != 1), inc_pr = (mode != 0);
        cout << "\n--- Mode: " << mname << " ---\n";
        for (int n : {6, 8, 10, 12}) {
            vector<u64> I(4, 0);
            vector<int> col(n);
            for (int i = 0; i < n; ++i) { col[i] = i % 4; I[col[i]] |= (1ULL << i); }
            vector<pair<int,int>> edges;
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (col[u] != col[v]) edges.push_back({u, v});

            uniform_real_distribution<double> U(0, 1);
            auto make_rand = [&](double p) {
                Digraph D(n);
                for (auto [u, v] : edges) {
                    if (U(rng) < p) {
                        if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                }
                return D;
            };

            double best_psi = 1e18;
            Digraph bestD(n);
            OptResult bestR;
            int viol = 0;

            for (int trial = 0; trial < 200; ++trial) {
                Digraph D = make_rand(0.5 + 0.5 * ((trial % 5) / 4.0));
                auto masks = build_4col_family(D, I, inc_p, inc_pr);
                auto r = minimize_psi(n, masks, rng, 10, 160);
                if (r.min_psi < -1e-4) viol++;
                if (r.min_psi < best_psi) { best_psi = r.min_psi; bestD = D; bestR = r; }
            }
            Digraph curD = bestD;
            double cur_psi = best_psi;
            for (int step = 0; step < 1000; ++step) {
                Digraph cand = curD;
                auto [u, v] = edges[rng() % edges.size()];
                int nst = rng() % 3;
                cand.del_arc(u, v); cand.del_arc(v, u);
                if (nst == 1) cand.add_arc(u, v);
                else if (nst == 2) cand.add_arc(v, u);
                auto masks = build_4col_family(cand, I, inc_p, inc_pr);
                auto r = minimize_psi(n, masks, rng, 8, 150);
                if (r.min_psi < -1e-4) viol++;
                double temp = 0.03 * pow(0.01, step / 1000.0);
                if (r.min_psi < cur_psi || U(rng) < exp((cur_psi - r.min_psi) / temp)) {
                    curD = cand; cur_psi = r.min_psi;
                    if (r.min_psi < best_psi) { best_psi = r.min_psi; bestD = cand; bestR = r; }
                }
            }
            cout << "n=" << n << ": viol=" << viol << ", best_psi=" << fixed << setprecision(6)
                 << bestR.min_psi << ", best_phi=" << bestR.min_phi << "\n";
            if (bestR.min_psi < -1e-3) {
                cout << "  FAIL f=[";
                for (int i = 0; i < n; ++i) cout << (i ? "," : "") << setprecision(4) << bestR.best_f[i];
                cout << "] arcs=[";
                bool first = true;
                for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v)
                    if (bestD.has_arc(u, v)) { cout << (first ? "" : ",") << "(" << u << "," << v << ")"; first = false; }
                cout << "]\n";
            }
        }
    }
    return 0;
}
