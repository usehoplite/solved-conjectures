#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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

struct QKEnum {
    int n;
    u64 full;
    vector<u64> out, in, nb, cov1_v, cov2_v;
    vector<u64> cov_masks;
    int max_qks;
    bool hit_limit;

    void init(const Digraph& D, int limit = 200000) {
        n = D.n;
        full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        out = D.out;
        in = D.in;
        nb.resize(n);
        cov1_v.resize(n);
        cov2_v.resize(n);
        for (int v = 0; v < n; ++v) {
            nb[v] = (1ULL << v) | out[v] | in[v];
            u64 c1 = (1ULL << v) | out[v];
            u64 c2 = c1;
            u64 o = out[v];
            while (o) {
                int w = __builtin_ctzll(o);
                c2 |= out[w];
                o &= o - 1;
            }
            cov1_v[v] = c1;
            cov2_v[v] = c2;
        }
        cov_masks.clear();
        max_qks = limit;
        hit_limit = false;
    }

    void bk(u64 R, u64 P, u64 X, u64 cov1, u64 cov2) {
        if (hit_limit) return;
        if (P == 0 && X == 0) {
            if (cov2 == full) {
                cov_masks.push_back(cov1);
                if ((int)cov_masks.size() >= max_qks) hit_limit = true;
            }
            return;
        }
        if (cov2 != full) {
            u64 reach = cov2;
            u64 tmp = P;
            while (tmp) {
                int u = __builtin_ctzll(tmp);
                reach |= cov2_v[u];
                tmp &= tmp - 1;
            }
            if (reach != full) return;
        }
        u64 px = P | X;
        int pivot = __builtin_ctzll(px);
        int best_nonnb = -1;
        u64 tmp = px;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            int cnt = __builtin_popcountll(P & ~nb[u]);
            if (cnt > best_nonnb) { best_nonnb = cnt; pivot = u; }
            tmp &= tmp - 1;
        }
        u64 cands = P & nb[pivot];
        while (cands) {
            int v = __builtin_ctzll(cands);
            u64 bit = 1ULL << v;
            cands &= cands - 1;
            bk(R | bit, P & ~nb[v], X & ~nb[v], cov1 | cov1_v[v], cov2 | cov2_v[v]);
            P &= ~bit;
            X |= bit;
            if (hit_limit) return;
        }
    }

    vector<u64> maximal_coverages() {
        bk(0, full, 0, 0, 0);
        if (cov_masks.empty()) return {};
        sort(cov_masks.begin(), cov_masks.end());
        cov_masks.erase(unique(cov_masks.begin(), cov_masks.end()), cov_masks.end());
        sort(cov_masks.begin(), cov_masks.end(), [](u64 a, u64 b) {
            int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
            if (pa != pb) return pa > pb;
            return a > b;
        });
        vector<u64> maximal;
        for (u64 m : cov_masks) {
            bool sub = false;
            for (u64 k : maximal) {
                if ((m & k) == m) { sub = true; break; }
            }
            if (!sub) maximal.push_back(m);
        }
        return maximal;
    }
};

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

// Psi(f) = (max_m f(m) - 0.5 - 0.5*||f||_2^2) / (1 - ||f||_2^2)
double eval_psi(int n, const vector<u64>& masks, const vector<double>& f, int* argmax_idx = nullptr, double* out_phi = nullptr) {
    double best = -1e18;
    int bi = -1;
    for (int i = 0; i < (int)masks.size(); ++i) {
        u64 m = masks[i];
        double s = 0.0;
        while (m) {
            int v = __builtin_ctzll(m);
            s += f[v];
            m &= m - 1;
        }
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

struct OptResult {
    double min_psi;
    double min_phi;
    vector<double> best_f;
};

OptResult minimize_psi(int n, const vector<u64>& masks, mt19937_64& rng, int restarts = 10, int iters = 200, bool polish = true) {
    OptResult res;
    res.min_psi = 1e18;
    res.min_phi = 1e18;
    res.best_f.assign(n, 1.0 / n);

    // Quick check: if some mask is full, Psi(f) = 0.5 identically!
    u64 full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    for (u64 m : masks) {
        if (m == full) {
            res.min_psi = 0.5;
            res.min_phi = 0.5 * (1.0 - 1.0 / n);
            return res;
        }
    }

    uniform_real_distribution<double> U(0.0, 1.0);
    vector<double> g(n);

    auto run_from = [&](vector<double> f) {
        double cur_best_psi = 1e18;
        vector<double> cur_best_f = f;
        for (int t = 0; t < iters; ++t) {
            int bi = 0;
            double phi = 0.0;
            double psi = eval_psi(n, masks, f, &bi, &phi);
            if (psi < cur_best_psi) {
                cur_best_psi = psi;
                cur_best_f = f;
            }
            double l2 = 0.0;
            for (int v = 0; v < n; ++v) l2 += f[v] * f[v];
            double denom = max(1e-6, 1.0 - l2);
            double S = phi + 0.5 + 0.5 * l2;
            u64 m = masks[bi];
            double gnorm = 0.0;
            for (int v = 0; v < n; ++v) {
                double iv = ((m >> v) & 1ULL) ? 1.0 : 0.0;
                g[v] = (iv * denom + 2.0 * f[v] * (S - 1.0)) / (denom * denom);
                gnorm += g[v] * g[v];
            }
            gnorm = sqrt(max(1e-12, gnorm));
            double step = 0.25 / sqrt(t + 4.0);
            for (int v = 0; v < n; ++v) f[v] -= step * (g[v] / gnorm);
            project_simplex(f);
        }
        f = cur_best_f;
        if (polish) {
            for (int pass = 0; pass < 3; ++pass) {
                bool improved = false;
                for (int a = 0; a < n; ++a) {
                    for (int b = a + 1; b < n; ++b) {
                        double lo = -f[a], hi = f[b];
                        if (hi - lo < 1e-10) continue;
                        double best_d = 0.0;
                        double best_v = eval_psi(n, masks, f);
                        double orig_a = f[a], orig_b = f[b];
                        for (double frac : {0.0, 0.25, 0.5, 0.75, 1.0}) {
                            double d = lo + frac * (hi - lo);
                            f[a] = orig_a + d; f[b] = orig_b - d;
                            double v = eval_psi(n, masks, f);
                            if (v < best_v - 1e-10) { best_v = v; best_d = d; }
                        }
                        double rad = 0.25 * (hi - lo);
                        for (int k = 0; k < 10; ++k) {
                            for (double sgn : {-1.0, 1.0}) {
                                double d = clamp(best_d + sgn * rad, lo, hi);
                                f[a] = orig_a + d; f[b] = orig_b - d;
                                double v = eval_psi(n, masks, f);
                                if (v < best_v - 1e-10) { best_v = v; best_d = d; }
                            }
                            rad *= 0.5;
                        }
                        f[a] = orig_a + best_d; f[b] = orig_b - best_d;
                        if (abs(best_d) > 1e-8) improved = true;
                    }
                }
                if (!improved) break;
            }
        }
        double fphi = 0.0;
        double fpsi = eval_psi(n, masks, f, nullptr, &fphi);
        if (fpsi < res.min_psi) {
            res.min_psi = fpsi;
            res.min_phi = fphi;
            res.best_f = f;
        }
    };

    run_from(vector<double>(n, 1.0 / n));
    for (int r = 1; r < restarts; ++r) {
        vector<double> f(n, 0.0);
        if (r % 3 == 1) {
            double s = 0;
            for (int i = 0; i < n; ++i) { f[i] = -log(max(1e-12, U(rng))); s += f[i]; }
            for (int i = 0; i < n; ++i) f[i] /= s;
        } else if (r % 3 == 2) {
            int k = 3 + (rng() % max(1, min(n, 6) - 2));
            double s = 0;
            for (int j = 0; j < k; ++j) f[rng() % n] += -log(max(1e-12, U(rng)));
            for (int i = 0; i < n; ++i) s += f[i];
            for (int i = 0; i < n; ++i) f[i] /= s;
        } else {
            int v = rng() % n;
            double p = 0.4 + 0.45 * U(rng);
            for (int i = 0; i < n; ++i) f[i] = (1.0 - p) / max(1, n - 1);
            f[v] = p;
        }
        run_from(f);
    }
    return res;
}

Digraph circulant(int n, const vector<int>& S) {
    Digraph D(n);
    for (int i = 0; i < n; ++i)
        for (int s : S)
            D.add_arc(i, (i + s) % n);
    return D;
}

Digraph build_T36() {
    auto idx = [](int i, int j, int k) { return i * 9 + (j - 1) * 3 + (k - 1); };
    auto cyc_next = [](int x) { return (x % 3) + 1; };
    auto cyc_prev = [](int x) { return ((x + 1) % 3) + 1; };
    Digraph D(36);
    for (int i = 0; i < 4; ++i)
        for (int j = 1; j <= 3; ++j)
            for (int k = 1; k <= 3; ++k)
                D.add_arc(idx(i, j, k), idx(i, j, cyc_next(k)));
    for (int i = 0; i < 4; ++i)
        for (int j = 1; j <= 3; ++j)
            for (int k1 = 1; k1 <= 3; ++k1)
                for (int k2 = 1; k2 <= 3; ++k2)
                    D.add_arc(idx(i, j, k1), idx(i, cyc_next(j), k2));
    for (int j = 1; j <= 3; ++j)
        for (int k = 1; k <= 3; ++k)
            for (int l = 1; l <= 3; ++l)
                for (int r = 1; r <= 3; ++r)
                    D.add_arc(idx(0, j, k), idx(j, l, r));
    for (int j = 1; j <= 3; ++j)
        for (int k = 1; k <= 3; ++k)
            for (int l = 1; l <= 3; ++l)
                for (int r = 1; r <= 3; ++r) {
                    if (k == l) D.add_arc(idx(0, j, k), idx(cyc_prev(j), l, r));
                    else D.add_arc(idx(cyc_prev(j), l, r), idx(0, j, k));
                }
    for (int j = 1; j <= 3; ++j)
        for (int k = 1; k <= 3; ++k)
            for (int r = 1; r <= 3; ++r)
                for (int l = 1; l <= 3; ++l) {
                    if (k == l) D.add_arc(idx(0, j, k), idx(cyc_next(j), r, l));
                    else D.add_arc(idx(cyc_next(j), r, l), idx(0, j, k));
                }
    for (int j = 1; j <= 3; ++j)
        for (int k = 1; k <= 3; ++k)
            for (int r1 = 1; r1 <= 3; ++r1)
                for (int r2 = 1; r2 <= 3; ++r2)
                    for (int l = 1; l <= 3; ++l) {
                        if (k == cyc_prev(l)) D.add_arc(idx(j, k, r1), idx(cyc_prev(j), r2, l));
                        else D.add_arc(idx(cyc_prev(j), r2, l), idx(j, k, r1));
                    }
    return D;
}

void print_graph_and_f(const string& tag, const Digraph& D, const OptResult& r) {
    cout << "[" << tag << "] n=" << D.n << " min_psi=" << fixed << setprecision(8) << r.min_psi
         << " min_phi=" << r.min_phi << "\n";
    cout << "  f = [";
    for (int i = 0; i < D.n; ++i) cout << (i ? ", " : "") << setprecision(5) << r.best_f[i];
    cout << "]\n  arcs = [";
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) {
                if (!first) cout << ", ";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
    cout << "]\n";
}

int main() {
    mt19937_64 rng(20261203ULL);

    cout << "=== 1. Exhaustive n=3 (64), n=4 (4096), and all n=5 oriented (59049) ===\n";
    for (int n : {3, 4}) {
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (u != v) pairs.push_back({u, v});
        int E = (int)pairs.size();
        double global_min = 1e18;
        Digraph bestD(n);
        OptResult bestR;
        int neg_cnt = 0;
        for (int mask = 0; mask < (1 << E); ++mask) {
            Digraph D(n);
            for (int i = 0; i < E; ++i)
                if ((mask >> i) & 1) D.add_arc(pairs[i].first, pairs[i].second);
            QKEnum qk; qk.init(D);
            auto masks = qk.maximal_coverages();
            auto r = minimize_psi(n, masks, rng, 6, 120, false);
            if (r.min_psi < -1e-5) neg_cnt++;
            if (r.min_psi < global_min) { global_min = r.min_psi; bestD = D; bestR = r; }
        }
        QKEnum qk; qk.init(bestD);
        bestR = minimize_psi(n, qk.maximal_coverages(), rng, 20, 300, true);
        cout << "All digraphs n=" << n << " (" << (1 << E) << "): violations=" << neg_cnt
             << ", min_psi=" << fixed << setprecision(8) << bestR.min_psi << ", min_phi=" << bestR.min_phi << "\n";
        if (bestR.min_psi < 0.001) print_graph_and_f("Exhaustive n=" + to_string(n), bestD, bestR);
    }

    // All 3^10 = 59049 oriented graphs on n=5
    {
        int n = 5;
        vector<pair<int,int>> edges;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) edges.push_back({u, v});
        int total = 59049;
        double global_min = 1e18;
        Digraph bestD(n);
        OptResult bestR;
        int neg_cnt = 0;
        for (int code = 0; code < total; ++code) {
            Digraph D(n);
            int x = code;
            for (auto [u, v] : edges) {
                int st = x % 3; x /= 3;
                if (st == 1) D.add_arc(u, v);
                else if (st == 2) D.add_arc(v, u);
            }
            QKEnum qk; qk.init(D);
            auto masks = qk.maximal_coverages();
            auto r = minimize_psi(n, masks, rng, 4, 80, false);
            if (r.min_psi < -1e-5) neg_cnt++;
            if (r.min_psi < global_min) { global_min = r.min_psi; bestD = D; bestR = r; }
        }
        QKEnum qk; qk.init(bestD);
        bestR = minimize_psi(n, qk.maximal_coverages(), rng, 20, 300, true);
        cout << "All oriented n=5 (" << total << "): violations=" << neg_cnt
             << ", min_psi=" << fixed << setprecision(8) << bestR.min_psi << ", min_phi=" << bestR.min_phi << "\n";
        if (bestR.min_psi < 0.001) print_graph_and_f("Exhaustive n=5", bestD, bestR);
    }

    cout << "\n=== 2. Named hard targets ===\n";
    vector<pair<string, Digraph>> named = {
        {"C9(1,4)", circulant(9, {1, 4})},
        {"C11(1,3,4,5)", circulant(11, {1, 3, 4, 5})},
        {"C18(1,3,4,7)", circulant(18, {1, 3, 4, 7})},
    };
    for (auto& [name, D] : named) {
        QKEnum qk; qk.init(D);
        auto masks = qk.maximal_coverages();
        auto r = minimize_psi(D.n, masks, rng, 30, 400, true);
        cout << name << ": |max_cov|=" << masks.size()
             << ", min_psi=" << fixed << setprecision(8) << r.min_psi << ", min_phi=" << r.min_phi << "\n";
        if (r.min_psi < 0.01) print_graph_and_f(name, D, r);
    }
    {
        Digraph D = build_T36();
        vector<u64> masks;
        u64 full = (1ULL << 36) - 1ULL;
        for (int v = 0; v < 36; ++v) {
            u64 c1 = (1ULL << v) | D.out[v];
            u64 c2 = c1;
            u64 o = D.out[v];
            while (o) { int w = __builtin_ctzll(o); c2 |= D.out[w]; o &= o - 1; }
            if (c2 == full) masks.push_back(c1);
        }
        auto r = minimize_psi(36, masks, rng, 40, 500, true);
        cout << "T36 (tournament): kings=" << masks.size()
             << ", min_psi=" << fixed << setprecision(8) << r.min_psi << ", min_phi=" << r.min_phi << "\n";
    }

    cout << "\n=== 3. 4-colorable digraphs (Psi-SA, oriented & digons) ===\n";
    for (int n : {6, 8, 10, 12}) {
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = i % 4;
        vector<pair<int,int>> edges;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (col[u] != col[v]) edges.push_back({u, v});

        for (int allow_digon = 0; allow_digon <= 1; ++allow_digon) {
            double best_psi = 1e18;
            Digraph bestD(n);
            OptResult bestR;
            int neg_cnt = 0;
            uniform_real_distribution<double> U(0, 1);

            auto make_rand = [&](double p) {
                Digraph D(n);
                for (auto [u, v] : edges) {
                    if (U(rng) < p) {
                        if (allow_digon && U(rng) < 0.2) { D.add_arc(u, v); D.add_arc(v, u); }
                        else if (U(rng) < 0.5) D.add_arc(u, v);
                        else D.add_arc(v, u);
                    }
                }
                return D;
            };

            QKEnum qk;
            for (int trial = 0; trial < 200; ++trial) {
                double p = 0.5 + 0.5 * ((trial % 5) / 4.0);
                Digraph D = make_rand(p);
                qk.init(D, 50000);
                auto masks = qk.maximal_coverages();
                if (qk.hit_limit) continue;
                auto r = minimize_psi(n, masks, rng, 8, 150, false);
                if (r.min_psi < -1e-5) neg_cnt++;
                if (r.min_psi < best_psi) { best_psi = r.min_psi; bestD = D; bestR = r; }
            }
            Digraph curD = bestD;
            double cur_psi = best_psi;
            int sa_steps = (n <= 10) ? 1200 : 500;
            for (int step = 0; step < sa_steps; ++step) {
                Digraph cand = curD;
                auto [u, v] = edges[rng() % edges.size()];
                int st = (cand.has_arc(u, v) ? 1 : 0) | (cand.has_arc(v, u) ? 2 : 0);
                int nst = allow_digon ? (rng() % 4) : (rng() % 3);
                if (nst == st) nst = (nst + 1) % (allow_digon ? 4 : 3);
                cand.del_arc(u, v); cand.del_arc(v, u);
                if (nst & 1) cand.add_arc(u, v);
                if (nst & 2) cand.add_arc(v, u);
                qk.init(cand, 50000);
                auto masks = qk.maximal_coverages();
                if (qk.hit_limit) continue;
                auto r = minimize_psi(n, masks, rng, 8, 140, false);
                if (r.min_psi < -1e-5) neg_cnt++;
                double temp = 0.03 * pow(0.01, (double)step / sa_steps);
                if (r.min_psi < cur_psi || U(rng) < exp((cur_psi - r.min_psi) / temp)) {
                    curD = cand; cur_psi = r.min_psi;
                    if (r.min_psi < best_psi) { best_psi = r.min_psi; bestD = cand; bestR = r; }
                }
            }
            qk.init(bestD, 200000);
            bestR = minimize_psi(n, qk.maximal_coverages(), rng, 30, 400, true);
            cout << "4-col n=" << n << (allow_digon ? " (digons)" : " (oriented)")
                 << ": violations=" << neg_cnt << ", best_psi=" << fixed << setprecision(8) << bestR.min_psi
                 << ", best_phi=" << bestR.min_phi << "\n";
            if (bestR.min_psi < 0.01) print_graph_and_f("4-col MIN", bestD, bestR);
        }
    }

    cout << "\n=== 4. Break digraphs (Psi-SA) ===\n";
    for (int n : {6, 8, 10, 12}) {
        for (int s_sz : {1, 2, n / 2}) {
            double best_psi = 1e18;
            Digraph bestD(n);
            OptResult bestR;
            int neg_cnt = 0;
            uniform_real_distribution<double> U(0, 1);

            auto make_break = [&](double p_st) {
                Digraph D(n);
                for (int u = 0; u < s_sz; ++u)
                    for (int v = u + 1; v < s_sz; ++v)
                        if (U(rng) < 0.5) D.add_arc(u, v);
                for (int u = s_sz; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                for (int u = 0; u < s_sz; ++u)
                    for (int v = s_sz; v < n; ++v)
                        if (U(rng) < p_st) {
                            if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                        }
                return D;
            };

            QKEnum qk;
            for (int trial = 0; trial < 150; ++trial) {
                Digraph D = make_break(0.3 + 0.6 * ((trial % 4) / 3.0));
                qk.init(D, 50000);
                auto masks = qk.maximal_coverages();
                if (qk.hit_limit) continue;
                auto r = minimize_psi(n, masks, rng, 8, 140, false);
                if (r.min_psi < -1e-5) neg_cnt++;
                if (r.min_psi < best_psi) { best_psi = r.min_psi; bestD = D; bestR = r; }
            }
            Digraph curD = bestD;
            double cur_psi = best_psi;
            int sa_steps = 500;
            for (int step = 0; step < sa_steps; ++step) {
                Digraph cand = curD;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (u > v) swap(u, v);
                if (u < s_sz && v < s_sz) {
                    if (cand.has_arc(u, v)) cand.del_arc(u, v); else cand.add_arc(u, v);
                } else if (u >= s_sz && v >= s_sz) {
                    if (cand.has_arc(u, v)) { cand.del_arc(u, v); cand.add_arc(v, u); }
                    else { cand.del_arc(v, u); cand.add_arc(u, v); }
                } else {
                    int nst = rng() % 4;
                    cand.del_arc(u, v); cand.del_arc(v, u);
                    if (nst & 1) cand.add_arc(u, v);
                    if (nst & 2) cand.add_arc(v, u);
                }
                qk.init(cand, 50000);
                auto masks = qk.maximal_coverages();
                if (qk.hit_limit) continue;
                auto r = minimize_psi(n, masks, rng, 8, 140, false);
                if (r.min_psi < -1e-5) neg_cnt++;
                double temp = 0.03 * pow(0.01, (double)step / sa_steps);
                if (r.min_psi < cur_psi || U(rng) < exp((cur_psi - r.min_psi) / temp)) {
                    curD = cand; cur_psi = r.min_psi;
                    if (r.min_psi < best_psi) { best_psi = r.min_psi; bestD = cand; bestR = r; }
                }
            }
            qk.init(bestD, 200000);
            bestR = minimize_psi(n, qk.maximal_coverages(), rng, 30, 400, true);
            cout << "Break n=" << n << " |S|=" << s_sz << ": violations=" << neg_cnt
                 << ", best_psi=" << fixed << setprecision(8) << bestR.min_psi
                 << ", best_phi=" << bestR.min_phi << "\n";
            if (bestR.min_psi < -1e-5) print_graph_and_f("Break COUNTEREXAMPLE", bestD, bestR);
        }
    }

    cout << "\n=== 5. General digraphs Psi-SA ===\n";
    for (int n : {6, 7, 8, 9, 10}) {
        double best_psi = 1e18;
        Digraph bestD(n);
        OptResult bestR;
        int neg_cnt = 0;
        uniform_real_distribution<double> U(0, 1);

        Digraph curD(n);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (U(rng) < 0.7) {
                    if (U(rng) < 0.5) curD.add_arc(u, v); else curD.add_arc(v, u);
                }
        QKEnum qk; qk.init(curD, 50000);
        auto curR = minimize_psi(n, qk.maximal_coverages(), rng, 8, 140, false);
        double cur_psi = curR.min_psi;
        best_psi = cur_psi; bestD = curD; bestR = curR;

        int sa_steps = 1500;
        for (int step = 0; step < sa_steps; ++step) {
            Digraph cand = curD;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (cand.has_arc(u, v)) cand.del_arc(u, v); else cand.add_arc(u, v);
            qk.init(cand, 50000);
            auto masks = qk.maximal_coverages();
            if (qk.hit_limit) continue;
            auto r = minimize_psi(n, masks, rng, 8, 140, false);
            if (r.min_psi < -1e-5) neg_cnt++;
            double temp = 0.03 * pow(0.01, (double)step / sa_steps);
            if (r.min_psi < cur_psi || U(rng) < exp((cur_psi - r.min_psi) / temp)) {
                curD = cand; cur_psi = r.min_psi;
                if (r.min_psi < best_psi) { best_psi = r.min_psi; bestD = cand; bestR = r; }
            }
        }
        qk.init(bestD, 200000);
        bestR = minimize_psi(n, qk.maximal_coverages(), rng, 30, 400, true);
        cout << "General n=" << n << ": violations=" << neg_cnt
             << ", best_psi=" << fixed << setprecision(8) << bestR.min_psi
             << ", best_phi=" << bestR.min_phi << "\n";
        if (bestR.min_psi < -1e-5) print_graph_and_f("General COUNTEREXAMPLE", bestD, bestR);
    }

    return 0;
}
