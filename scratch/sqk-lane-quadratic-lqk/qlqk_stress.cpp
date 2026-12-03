#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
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
    vector<u64> out;
    vector<u64> in;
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
    bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1ULL;
    }
};

struct QKEnum {
    int n;
    u64 full;
    vector<u64> out, in, nb, n2_in;
    vector<u64> cov_masks;
    int max_qks;
    bool hit_limit;

    void init(const Digraph& D, int limit = 200000) {
        n = D.n;
        full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        out = D.out;
        in = D.in;
        nb.resize(n);
        n2_in.resize(n);
        for (int v = 0; v < n; ++v) {
            nb[v] = (1ULL << v) | out[v] | in[v];
            u64 m = (1ULL << v) | in[v];
            u64 m2 = m;
            u64 tmp = in[v];
            while (tmp) {
                int u = __builtin_ctzll(tmp);
                m2 |= in[u];
                tmp &= tmp - 1;
            }
            n2_in[v] = m2;
        }
        cov_masks.clear();
        max_qks = limit;
        hit_limit = false;
    }

    void dfs(u64 Q, u64 cov1, u64 cov2, u64 allowed) {
        if (hit_limit) return;
        u64 uncov = full & ~cov2;
        if (uncov == 0) {
            cov_masks.push_back(cov1);
            if ((int)cov_masks.size() >= max_qks) hit_limit = true;
            return;
        }
        int best_v = -1;
        int best_cnt = 1e9;
        u64 tmp = uncov;
        while (tmp) {
            int v = __builtin_ctzll(tmp);
            u64 cands = n2_in[v] & allowed;
            int cnt = __builtin_popcountll(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_v = v;
                if (cnt == 1) break;
            }
            tmp &= tmp - 1;
        }
        u64 cands = n2_in[best_v] & allowed;
        u64 cur_allowed = allowed;
        while (cands) {
            int u = __builtin_ctzll(cands);
            u64 bit = 1ULL << u;
            cands &= cands - 1;
            u64 u_cov1 = bit | out[u];
            u64 u_cov2 = u_cov1;
            u64 o = out[u];
            while (o) {
                int w = __builtin_ctzll(o);
                u_cov2 |= out[w];
                o &= o - 1;
            }
            dfs(Q | bit, cov1 | u_cov1, cov2 | u_cov2, cur_allowed & ~nb[u]);
            cur_allowed &= ~bit;
            if (hit_limit) return;
        }
    }

    vector<u64> maximal_coverages() {
        dfs(0, 0, 0, full);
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

double eval_phi(int n, const vector<u64>& masks, const vector<double>& f, int* argmax_idx = nullptr) {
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
    if (argmax_idx) *argmax_idx = bi;
    return best - 0.5 - 0.5 * l2;
}

struct OptResult {
    double min_phi;
    vector<double> best_f;
};

OptResult minimize_phi(int n, const vector<u64>& masks, mt19937_64& rng, int restarts = 12, int iters = 250) {
    OptResult res;
    res.min_phi = 1e18;
    res.best_f.assign(n, 1.0 / n);

    uniform_real_distribution<double> U(0.0, 1.0);

    auto run_from = [&](vector<double> f) {
        double cur_best = 1e18;
        vector<double> cur_best_f = f;
        for (int t = 0; t < iters; ++t) {
            int bi = 0;
            double val = eval_phi(n, masks, f, &bi);
            if (val < cur_best) {
                cur_best = val;
                cur_best_f = f;
            }
            double step = 0.5 / sqrt(t + 4.0);
            u64 m = masks[bi];
            for (int v = 0; v < n; ++v) {
                double g = ((m >> v) & 1ULL ? 1.0 : 0.0) - f[v];
                f[v] -= step * g;
            }
            project_simplex(f);
        }
        f = cur_best_f;
        for (int pass = 0; pass < 4; ++pass) {
            bool improved = false;
            for (int a = 0; a < n; ++a) {
                for (int b = a + 1; b < n; ++b) {
                    double lo = -f[a], hi = f[b];
                    if (hi - lo < 1e-12) continue;
                    double best_d = 0.0;
                    double best_v = eval_phi(n, masks, f);
                    double orig_a = f[a], orig_b = f[b];
                    for (double frac : {0.0, 0.25, 0.5, 0.75, 1.0}) {
                        double d = lo + frac * (hi - lo);
                        f[a] = orig_a + d;
                        f[b] = orig_b - d;
                        double v = eval_phi(n, masks, f);
                        if (v < best_v - 1e-12) {
                            best_v = v;
                            best_d = d;
                        }
                    }
                    double rad = 0.25 * (hi - lo);
                    for (int k = 0; k < 12; ++k) {
                        for (double sgn : {-1.0, 1.0}) {
                            double d = clamp(best_d + sgn * rad, lo, hi);
                            f[a] = orig_a + d;
                            f[b] = orig_b - d;
                            double v = eval_phi(n, masks, f);
                            if (v < best_v - 1e-12) {
                                best_v = v;
                                best_d = d;
                            }
                        }
                        rad *= 0.5;
                    }
                    f[a] = orig_a + best_d;
                    f[b] = orig_b - best_d;
                    if (abs(best_d) > 1e-9) improved = true;
                }
            }
            if (!improved) break;
        }
        double fv = eval_phi(n, masks, f);
        if (fv < res.min_phi) {
            res.min_phi = fv;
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
            for (int j = 0; j < k; ++j) {
                int v = rng() % n;
                f[v] += -log(max(1e-12, U(rng)));
            }
            for (int i = 0; i < n; ++i) s += f[i];
            for (int i = 0; i < n; ++i) f[i] /= s;
        } else {
            int v = rng() % n;
            double p = 0.5 + 0.45 * U(rng);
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
    cout << "[" << tag << "] n=" << D.n << " min_phi=" << fixed << setprecision(8) << r.min_phi << "\n";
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

    cout << "=== 1. Exhaustive all digraphs n=3 (64) and n=4 (4096) ===\n";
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
            auto r = minimize_phi(n, masks, rng, 8, 150);
            if (r.min_phi < -1e-6) neg_cnt++;
            if (r.min_phi < global_min) {
                global_min = r.min_phi;
                bestD = D;
                bestR = r;
            }
        }
        cout << "n=" << n << ": tested " << (1 << E) << " digraphs, violations=" << neg_cnt
             << ", min_phi=" << fixed << setprecision(8) << global_min << "\n";
        if (neg_cnt > 0 || global_min < 1e-4) print_graph_and_f("Exhaustive n=" + to_string(n), bestD, bestR);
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
        auto r = minimize_phi(D.n, masks, rng, 30, 400);
        cout << name << ": |max_cov|=" << masks.size() << " (hit_limit=" << qk.hit_limit
             << "), min_phi=" << fixed << setprecision(8) << r.min_phi << "\n";
        if (r.min_phi < -1e-6) print_graph_and_f(name, D, r);
    }
    {
        Digraph D = build_T36();
        vector<u64> masks;
        u64 full = (1ULL << 36) - 1ULL;
        for (int v = 0; v < 36; ++v) {
            u64 c1 = (1ULL << v) | D.out[v];
            u64 c2 = c1;
            u64 o = D.out[v];
            while (o) {
                int w = __builtin_ctzll(o);
                c2 |= D.out[w];
                o &= o - 1;
            }
            if (c2 == full) masks.push_back(c1);
        }
        auto r = minimize_phi(36, masks, rng, 40, 500);
        cout << "T36 (tournament): kings=" << masks.size() << ", min_phi=" << fixed << setprecision(8) << r.min_phi << "\n";
    }

    cout << "\n=== 3. 4-colorable digraphs (random + SA) ===\n";
    for (int n : {6, 8, 10, 12}) {
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = i % 4;
        vector<pair<int,int>> edges;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (col[u] != col[v]) edges.push_back({u, v});

        for (int allow_digon = 0; allow_digon <= 1; ++allow_digon) {
            double best_phi = 1e18;
            Digraph bestD(n);
            OptResult bestR;
            int neg_cnt = 0;

            auto make_rand = [&](double p) {
                Digraph D(n);
                uniform_real_distribution<double> U(0, 1);
                for (auto [u, v] : edges) {
                    if (U(rng) < p) {
                        if (allow_digon && U(rng) < 0.2) {
                            D.add_arc(u, v); D.add_arc(v, u);
                        } else if (U(rng) < 0.5) {
                            D.add_arc(u, v);
                        } else {
                            D.add_arc(v, u);
                        }
                    }
                }
                return D;
            };

            Digraph curD = make_rand(0.75);
            QKEnum qk; qk.init(curD, 50000);
            auto curR = minimize_phi(n, qk.maximal_coverages(), rng, 10, 180);
            double cur_phi = curR.min_phi;
            best_phi = cur_phi; bestD = curD; bestR = curR;

            for (int trial = 0; trial < 200; ++trial) {
                double p = 0.4 + 0.6 * ((trial % 5) / 4.0);
                Digraph D = make_rand(p);
                qk.init(D, 50000);
                auto masks = qk.maximal_coverages();
                if (qk.hit_limit) continue;
                auto r = minimize_phi(n, masks, rng, 10, 180);
                if (r.min_phi < -1e-6) neg_cnt++;
                if (r.min_phi < best_phi) {
                    best_phi = r.min_phi; bestD = D; bestR = r;
                    curD = D; cur_phi = r.min_phi;
                }
            }

            uniform_real_distribution<double> U(0, 1);
            int sa_steps = (n <= 10) ? 1000 : 400;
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
                auto r = minimize_phi(n, masks, rng, 8, 160);
                if (r.min_phi < -1e-6) neg_cnt++;
                double temp = 0.02 * pow(0.01, (double)step / sa_steps);
                if (r.min_phi < cur_phi || U(rng) < exp((cur_phi - r.min_phi) / temp)) {
                    curD = cand; cur_phi = r.min_phi;
                    if (r.min_phi < best_phi) {
                        best_phi = r.min_phi; bestD = cand; bestR = r;
                    }
                }
            }

            qk.init(bestD, 200000);
            bestR = minimize_phi(n, qk.maximal_coverages(), rng, 30, 500);
            best_phi = bestR.min_phi;
            cout << "4-col n=" << n << (allow_digon ? " (digons)" : " (oriented)")
                 << ": violations=" << neg_cnt << ", best_phi=" << fixed << setprecision(8) << best_phi << "\n";
            if (best_phi < -1e-5) print_graph_and_f("4-col COUNTEREXAMPLE", bestD, bestR);
        }
    }

    cout << "\n=== 4. Break digraphs (V = S U T, D[S] acyclic, D[T] tournament) ===\n";
    for (int n : {6, 8, 10, 12}) {
        for (int s_sz : {1, 2, n / 2}) {
            double best_phi = 1e18;
            Digraph bestD(n);
            OptResult bestR;
            int neg_cnt = 0;

            auto make_break = [&](double p_st) {
                Digraph D(n);
                uniform_real_distribution<double> U(0, 1);
                for (int u = 0; u < s_sz; ++u)
                    for (int v = u + 1; v < s_sz; ++v)
                        if (U(rng) < 0.5) D.add_arc(u, v);
                for (int u = s_sz; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                for (int u = 0; u < s_sz; ++u)
                    for (int v = s_sz; v < n; ++v) {
                        double x = U(rng);
                        if (x < p_st) {
                            if (U(rng) < 0.5) D.add_arc(u, v);
                            else D.add_arc(v, u);
                        }
                    }
                return D;
            };

            QKEnum qk;
            for (int trial = 0; trial < 200; ++trial) {
                Digraph D = make_break(0.3 + 0.6 * ((trial % 4) / 3.0));
                qk.init(D, 50000);
                auto masks = qk.maximal_coverages();
                if (qk.hit_limit) continue;
                auto r = minimize_phi(n, masks, rng, 10, 180);
                if (r.min_phi < -1e-6) neg_cnt++;
                if (r.min_phi < best_phi) {
                    best_phi = r.min_phi; bestD = D; bestR = r;
                }
            }
            Digraph curD = bestD;
            double cur_phi = best_phi;
            uniform_real_distribution<double> U(0, 1);
            int sa_steps = 400;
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
                auto r = minimize_phi(n, masks, rng, 8, 160);
                if (r.min_phi < -1e-6) neg_cnt++;
                double temp = 0.02 * pow(0.01, (double)step / sa_steps);
                if (r.min_phi < cur_phi || U(rng) < exp((cur_phi - r.min_phi) / temp)) {
                    curD = cand; cur_phi = r.min_phi;
                    if (r.min_phi < best_phi) {
                        best_phi = r.min_phi; bestD = cand; bestR = r;
                    }
                }
            }
            qk.init(bestD, 200000);
            bestR = minimize_phi(n, qk.maximal_coverages(), rng, 30, 500);
            best_phi = bestR.min_phi;
            cout << "Break n=" << n << " |S|=" << s_sz << ": violations=" << neg_cnt
                 << ", best_phi=" << fixed << setprecision(8) << best_phi << "\n";
            if (best_phi < -1e-5) print_graph_and_f("Break COUNTEREXAMPLE", bestD, bestR);
        }
    }

    cout << "\n=== 5. General digraphs SA ===\n";
    for (int n : {6, 7, 8, 9, 10}) {
        double best_phi = 1e18;
        Digraph bestD(n);
        OptResult bestR;
        int neg_cnt = 0;
        uniform_real_distribution<double> U(0, 1);

        Digraph curD(n);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (U(rng) < 0.65) {
                    if (U(rng) < 0.5) curD.add_arc(u, v); else curD.add_arc(v, u);
                }
        QKEnum qk; qk.init(curD, 50000);
        auto curR = minimize_phi(n, qk.maximal_coverages(), rng, 10, 180);
        double cur_phi = curR.min_phi;
        best_phi = cur_phi; bestD = curD; bestR = curR;

        int sa_steps = 1500;
        for (int step = 0; step < sa_steps; ++step) {
            Digraph cand = curD;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (cand.has_arc(u, v)) cand.del_arc(u, v); else cand.add_arc(u, v);
            qk.init(cand, 50000);
            auto masks = qk.maximal_coverages();
            if (qk.hit_limit) continue;
            auto r = minimize_phi(n, masks, rng, 8, 160);
            if (r.min_phi < -1e-6) neg_cnt++;
            double temp = 0.02 * pow(0.01, (double)step / sa_steps);
            if (r.min_phi < cur_phi || U(rng) < exp((cur_phi - r.min_phi) / temp)) {
                curD = cand; cur_phi = r.min_phi;
                if (r.min_phi < best_phi) {
                    best_phi = r.min_phi; bestD = cand; bestR = r;
                }
            }
        }
        qk.init(bestD, 200000);
        bestR = minimize_phi(n, qk.maximal_coverages(), rng, 30, 500);
        best_phi = bestR.min_phi;
        cout << "General n=" << n << ": violations=" << neg_cnt
             << ", best_phi=" << fixed << setprecision(8) << best_phi << "\n";
        if (best_phi < -1e-5) print_graph_and_f("General COUNTEREXAMPLE", bestD, bestR);
    }

    return 0;
}
