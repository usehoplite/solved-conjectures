#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>
#include <cassert>
#include <string>

using namespace std;

struct Digraph {
    int n;
    vector<vector<int>> out, in;
    vector<vector<char>> adj;
    Digraph(int n_ = 0) : n(n_), out(n_), in(n_), adj(n_, vector<char>(n_, 0)) {}
    void add_arc(int u, int v) {
        if (u == v || adj[u][v]) return;
        adj[u][v] = 1;
        out[u].push_back(v);
        in[v].push_back(u);
    }
    void remove_arc(int u, int v) {
        if (!adj[u][v]) return;
        adj[u][v] = 0;
        out[u].erase(find(out[u].begin(), out[u].end(), v));
        in[v].erase(find(in[v].begin(), in[v].end(), u));
    }
};

struct EvalRes {
    int best_t1 = -1e9;
    int best_lh = -1e9;
    int best_t2_arc = -1e9;
    int best_t2_is = -1e9;
    int n_dplus1 = 0;
    int n_dminus1 = 0;
    double smooth_lh = 0.0;
    double smooth_all = 0.0;
};

int eval_seed(const Digraph& D, const int* X, int k, bool is_arc) {
    int n = D.n;
    static char in_NX[128], in_U[128], in_NpS[128];
    for (int i = 0; i < n; ++i) in_NX[i] = 0;
    for (int j = 0; j < k; ++j) {
        int x = X[j];
        in_NX[x] = 1;
        for (int y : D.out[x]) in_NX[y] = 1;
    }
    int S_buf[128], S_sz = 0;
    for (int s = 0; s < n; ++s) {
        if (in_NX[s]) continue;
        bool all_in = true;
        for (int p : D.in[s]) {
            if (!in_NX[p]) { all_in = false; break; }
        }
        if (all_in) S_buf[S_sz++] = s;
    }
    for (int i = 0; i < n; ++i) { in_U[i] = in_NX[i]; in_NpS[i] = 0; }
    for (int j = 0; j < S_sz; ++j) {
        int s = S_buf[j];
        in_U[s] = 1;
        for (int y : D.out[s]) {
            in_U[y] = 1;
            in_NpS[y] = 1;
        }
    }
    int U_sz = 0;
    for (int i = 0; i < n; ++i) U_sz += in_U[i];
    int a = 0;
    if (is_arc) {
        bool all_cov = true;
        for (int j = 0; j < k; ++j) if (!in_NpS[X[j]]) { all_cov = false; break; }
        a = all_cov ? 0 : 1;
    } else {
        for (int j = 0; j < k; ++j) if (!in_NpS[X[j]]) ++a;
    }
    return U_sz - 2 * (S_sz + a);
}

EvalRes evaluate(const Digraph& D, bool check_full_t2 = true) {
    EvalRes R;
    int n = D.n;
    for (int v = 0; v < n; ++v) {
        if (D.out[v].size() == 1) R.n_dplus1++;
        if (D.in[v].size() == 1) R.n_dminus1++;
        int X[1] = {v};
        int m = eval_seed(D, X, 1, false);
        if (m > R.best_t1) R.best_t1 = m;
        if (m >= 0) { R.smooth_lh += (m + 1); R.smooth_all += (m + 1); }
    }
    for (int u = 0; u < n; ++u) {
        for (int v : D.out[u]) {
            bool is_lh = (D.out[u].size() == 1);
            if (!check_full_t2 && !is_lh) continue;
            int X[2] = {u, v};
            int m = eval_seed(D, X, 2, true);
            if (is_lh) {
                if (m > R.best_lh) R.best_lh = m;
                if (m >= 0) R.smooth_lh += (m + 1);
            }
            if (check_full_t2) {
                if (m > R.best_t2_arc) R.best_t2_arc = m;
                if (m >= 0) R.smooth_all += (m + 1);
            }
        }
    }
    if (check_full_t2) {
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (D.adj[u][v] || D.adj[v][u]) continue;
                int X[2] = {u, v};
                int m = eval_seed(D, X, 2, false);
                if (m > R.best_t2_is) R.best_t2_is = m;
                if (m >= 0) R.smooth_all += (m + 1);
            }
        }
    }
    return R;
}

Digraph build_ck_i2_2partner(int k) {
    int H = 2 * k;
    int n = 6 * k;
    Digraph D(n);
    for (int i = 0; i < k; ++i) {
        int nxt = (i + 1) % k;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                D.add_arc(2 * i + a, 2 * nxt + b);
    }
    for (int i = 0; i < k; ++i) {
        for (int a = 0; a < 2; ++a) {
            int h = 2 * i + a;
            int partner = 2 * i + (1 - a);
            for (int t = 0; t < 2; ++t) {
                int lf = H + 2 * h + t;
                D.add_arc(h, lf);
                D.add_arc(lf, partner);
            }
        }
    }
    return D;
}

Digraph random_ori_d4in(int n, mt19937& rng) {
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    int extra = uniform_int_distribution<int>(n / 2, 2 * n)(rng);
    for (int e = 0; e < extra; ++e) {
        int u = rng() % n, v = rng() % n;
        if (u == v || D.adj[u][v] || D.adj[v][u]) continue;
        if ((int)D.in[v].size() >= 4) continue;
        D.add_arc(u, v);
    }
    return D;
}

void print_graph(const Digraph& D) {
    cout << "n=" << D.n << " arcs:";
    for (int u = 0; u < D.n; ++u)
        for (int v : D.out[u]) cout << " (" << u << "," << v << ")";
    cout << "\n";
}

int main() {
    mt19937 rng(20261204);
    cout << "=== Target 1: Adversarial SA attacking max(t1, lh-arc) and full t<=2 on ori sf Delta^-<=4 ===\n";
    int min_t1_lh = 1e9, min_full = 1e9;
    long long total_evals = 0;

    for (int mode = 0; mode < 2; ++mode) {
        string mname = (mode == 0 ? "ATTACK_LH_ARC" : "ATTACK_FULL_T2");
        vector<int> ns = {12, 15, 18, 21, 24, 27, 30};
        for (int n : ns) {
            int restarts = (mode == 0 ? 12 : 6);
            int steps = (mode == 0 ? 1200 : 600);
            for (int r = 0; r < restarts; ++r) {
                Digraph D = (n % 6 == 0 && r % 2 == 0) ? build_ck_i2_2partner(n / 6) : random_ori_d4in(n, rng);
                EvalRes cur = evaluate(D, mode == 1);
                total_evals++;
                auto score = [&](const EvalRes& E) -> double {
                    if (mode == 0) {
                        int mx = max(E.best_t1, E.best_lh);
                        return mx * 1000.0 + E.smooth_lh;
                    } else {
                        int mx = max({E.best_t1, E.best_t2_arc, E.best_t2_is});
                        return mx * 1000.0 + E.smooth_all;
                    }
                };
                double cur_sc = score(cur);

                for (int st = 0; st < steps; ++st) {
                    int mv = rng() % 3;
                    int u1 = -1, v1 = -1, u2 = -1, v2 = -1;
                    bool ok = false;
                    if (mv == 0) {
                        for (int tries = 0; tries < 10; ++tries) {
                            int u = rng() % n, v = rng() % n;
                            if (u != v && !D.adj[u][v] && !D.adj[v][u] && (int)D.in[v].size() < 4) {
                                D.add_arc(u, v); u1 = u; v1 = v; ok = true; break;
                            }
                        }
                    } else if (mv == 1) {
                        for (int tries = 0; tries < 10; ++tries) {
                            int u = rng() % n;
                            if (D.out[u].size() <= 1) continue;
                            int v = D.out[u][rng() % D.out[u].size()];
                            if (D.in[v].size() <= 1) continue;
                            D.remove_arc(u, v); u1 = u; v1 = v; ok = true; break;
                        }
                    } else {
                        for (int tries = 0; tries < 10; ++tries) {
                            int u = rng() % n;
                            int v = D.out[u][rng() % D.out[u].size()];
                            if (rng() % 2 == 0) {
                                if (D.in[v].size() <= 1) continue;
                                int w = rng() % n;
                                if (w == u || w == v || D.adj[u][w] || D.adj[w][u] || (int)D.in[w].size() >= 4) continue;
                                D.remove_arc(u, v); D.add_arc(u, w);
                                u1 = u; v1 = v; u2 = u; v2 = w; ok = true; break;
                            } else {
                                if (D.out[u].size() <= 1) continue;
                                int x = rng() % n;
                                if (x == u || x == v || D.adj[x][v] || D.adj[v][x]) continue;
                                D.remove_arc(u, v); D.add_arc(x, v);
                                u1 = u; v1 = v; u2 = x; v2 = v; ok = true; break;
                            }
                        }
                    }
                    if (!ok) continue;

                    EvalRes nxt = evaluate(D, mode == 1);
                    total_evals++;
                    double nxt_sc = score(nxt);
                    double T = 15.0 * pow(0.05, (double)st / steps);
                    if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                        cur = nxt; cur_sc = nxt_sc;
                        int mx_lh = max(cur.best_t1, cur.best_lh);
                        if (mode == 0 && mx_lh < min_t1_lh) {
                            min_t1_lh = mx_lh;
                            EvalRes fullR = evaluate(D, true);
                            cout << "[" << mname << " n=" << n << "] NEW MIN max(t1,lh)=" << min_t1_lh
                                 << " (t1=" << fullR.best_t1 << ", lh=" << fullR.best_lh
                                 << ", t2_arc=" << fullR.best_t2_arc << ", t2_is=" << fullR.best_t2_is
                                 << ", d+1=" << fullR.n_dplus1 << ", d-1=" << fullR.n_dminus1 << ")\n";
                            if (min_t1_lh < 0) print_graph(D);
                        }
                        if (mode == 1) {
                            int mx_all = max({cur.best_t1, cur.best_t2_arc, cur.best_t2_is});
                            if (mx_all < min_full) {
                                min_full = mx_all;
                                cout << "[" << mname << " n=" << n << "] NEW MIN full_t2=" << min_full
                                     << " (t1=" << cur.best_t1 << ", lh=" << cur.best_lh
                                     << ", t2_arc=" << cur.best_t2_arc << ", t2_is=" << cur.best_t2_is << ")\n";
                                if (min_full < 0) print_graph(D);
                            }
                        }
                    } else {
                        if (mv == 0) D.remove_arc(u1, v1);
                        else if (mv == 1) D.add_arc(u1, v1);
                        else { D.remove_arc(u2, v2); D.add_arc(u1, v1); }
                    }
                }
            }
        }
    }
    cout << "DONE. total_evals=" << total_evals << " min_max(t1,lh)=" << min_t1_lh
         << " min_full_t2=" << min_full << "\n";
    return 0;
}
