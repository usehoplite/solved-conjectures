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
    bool is_valid_d4out(bool allow_digons) const {
        for (int u = 0; u < n; ++u) {
            if (in[u].empty() || out[u].empty()) return false;
            if ((int)out[u].size() > 4) return false;
            if (!allow_digons) {
                for (int v : out[u]) if (adj[v][u]) return false;
            }
        }
        return true;
    }
};

struct EvalRes {
    int best_t1 = -1e9;
    int best_t2_arc = -1e9;
    int best_t2_is = -1e9;
    int best_all = -1e9;
    double smooth = 0.0;
};

int eval_seed(const Digraph& D, const int* X, int k, bool is_arc) {
    int n = D.n;
    static char in_NX[256], in_U[256], in_NpS[256];
    for (int i = 0; i < n; ++i) in_NX[i] = 0;
    for (int j = 0; j < k; ++j) {
        int x = X[j];
        in_NX[x] = 1;
        for (int y : D.out[x]) in_NX[y] = 1;
    }
    int S_buf[256], S_sz = 0;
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

EvalRes evaluate(const Digraph& D) {
    EvalRes R;
    int n = D.n;
    for (int v = 0; v < n; ++v) {
        int X[1] = {v};
        int m = eval_seed(D, X, 1, false);
        if (m > R.best_t1) R.best_t1 = m;
        if (m >= 0) R.smooth += (m + 1);
    }
    for (int u = 0; u < n; ++u) {
        for (int v : D.out[u]) {
            int X[2] = {u, v};
            int m = eval_seed(D, X, 2, true);
            if (m > R.best_t2_arc) R.best_t2_arc = m;
            if (m >= 0) R.smooth += (m + 1);
        }
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (D.adj[u][v] || D.adj[v][u]) continue;
            int X[2] = {u, v};
            int m = eval_seed(D, X, 2, false);
            if (m > R.best_t2_is) R.best_t2_is = m;
            if (m >= 0) R.smooth += (m + 1);
        }
    }
    R.best_all = max({R.best_t1, R.best_t2_arc, R.best_t2_is});
    return R;
}

void print_graph(const Digraph& D) {
    cout << "n=" << D.n << " arcs:";
    for (int u = 0; u < D.n; ++u)
        for (int v : D.out[u]) cout << " (" << u << "," << v << ")";
    cout << "\n";
}

Digraph build_digon_core_leaves(int k, bool clique_core, int m, int leaf_mode) {
    int n = k * (1 + m);
    Digraph D(n);
    for (int i = 0; i < k; ++i) {
        if (clique_core) {
            for (int j = 0; j < k; ++j) if (i != j) D.add_arc(i, j);
        } else {
            D.add_arc(i, (i + 1) % k);
            D.add_arc(i, (i + k - 1) % k);
        }
        for (int t = 0; t < m; ++t) {
            int lf = k + i * m + t;
            D.add_arc(i, lf);
            if (leaf_mode == 0) {
                D.add_arc(lf, i);
            } else if (leaf_mode == 1) {
                D.add_arc(lf, i);
                D.add_arc(lf, (i + 1) % k);
            } else if (leaf_mode == 2) {
                D.add_arc(lf, (i + 1) % k);
                D.add_arc(lf, (i + k - 1) % k);
            } else if (leaf_mode == 3) {
                D.add_arc(lf, i);
                int lf2 = k + i * m + ((t + 1) % m);
                if (lf2 != lf) D.add_arc(lf, lf2);
            }
        }
    }
    return D;
}

Digraph build_ck_ir_leaves(int k, int r, int m, int route_mode) {
    int H = k * r;
    int n = H * (1 + m);
    Digraph D(n);
    for (int i = 0; i < k; ++i) {
        int nxt = (i + 1) % k;
        for (int a = 0; a < r; ++a)
            for (int b = 0; b < r; ++b)
                D.add_arc(i * r + a, nxt * r + b);
    }
    for (int i = 0; i < k; ++i) {
        for (int a = 0; a < r; ++a) {
            int h = i * r + a;
            for (int t = 0; t < m; ++t) {
                int lf = H + h * m + t;
                D.add_arc(h, lf);
                if (route_mode == 0) {
                    int p = i * r + ((a + 1) % r);
                    D.add_arc(lf, p);
                } else if (route_mode == 1) {
                    for (int b = 0; b < r; ++b) if (b != a) D.add_arc(lf, i * r + b);
                } else if (route_mode == 2) {
                    D.add_arc(lf, h);
                } else if (route_mode == 3) {
                    int p = i * r + ((a + 1) % r);
                    int prev = ((i + k - 1) % k) * r + a;
                    D.add_arc(lf, p);
                    D.add_arc(lf, prev);
                } else if (route_mode == 4) {
                    int t2 = ((i + 2) % k) * r + ((a + t) % r);
                    D.add_arc(lf, t2);
                }
            }
        }
    }
    return D;
}

Digraph build_2level_d4out(int k, bool digon_core, int m1, int m2, bool sub_to_parent_hub) {
    int M = k * m1;
    int L = M * m2;
    int n = k + M + L;
    Digraph D(n);
    for (int i = 0; i < k; ++i) {
        D.add_arc(i, (i + 1) % k);
        if (digon_core) D.add_arc(i, (i + k - 1) % k);
        for (int a = 0; a < m1; ++a) {
            int mid = k + i * m1 + a;
            D.add_arc(i, mid);
            D.add_arc(mid, digon_core ? i : (i + k - 1) % k);
            for (int b = 0; b < m2; ++b) {
                int lf = k + M + (i * m1 + a) * m2 + b;
                D.add_arc(mid, lf);
                if (sub_to_parent_hub) D.add_arc(lf, i);
                else D.add_arc(lf, mid);
            }
        }
    }
    return D;
}

Digraph random_d4out(int n, bool allow_digons, mt19937& rng) {
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    int extra = uniform_int_distribution<int>(n / 2, 2 * n)(rng);
    for (int e = 0; e < extra; ++e) {
        int u = rng() % n, v = rng() % n;
        if (u == v || D.adj[u][v]) continue;
        if (!allow_digons && D.adj[v][u]) continue;
        if ((int)D.out[u].size() >= 4) continue;
        D.add_arc(u, v);
    }
    return D;
}

int main() {
    cout << "=== Target 2: Structured Blowups & Adversarial SA for Sink-Free Delta^+<=4 (t<=2) ===\n";
    int min_struct = 1e9;
    auto check_struct = [&](const string& name, const Digraph& D, bool allow_digons) {
        if (!D.is_valid_d4out(allow_digons)) return;
        EvalRes R = evaluate(D);
        if (R.best_all < min_struct || R.best_all <= 0) {
            cout << "[STRUCT] " << name << " (n=" << D.n << "): t1=" << R.best_t1
                 << " t2_is=" << R.best_t2_is << " t2_arc=" << R.best_t2_arc
                 << " BEST=" << R.best_all << "\n";
            if (R.best_all < min_struct) min_struct = R.best_all;
            if (R.best_all < 0) print_graph(D);
        }
    };

    for (int k : {3, 4, 5, 6}) {
        for (int clique = 0; clique <= 1; ++clique) {
            if (clique && k > 4) continue;
            int cdeg = clique ? (k - 1) : 2;
            for (int m = 1; m <= 4 - cdeg; ++m) {
                for (int lm = 0; lm <= 3; ++lm) {
                    Digraph D = build_digon_core_leaves(k, clique, m, lm);
                    check_struct("DigCore(k=" + to_string(k) + ",cl=" + to_string(clique) + ",m=" + to_string(m) + ",lm=" + to_string(lm) + ")", D, true);
                }
            }
        }
    }

    for (int k : {3, 4, 5, 6}) {
        for (int r = 1; r <= 3; ++r) {
            for (int m = 1; m <= 4 - r; ++m) {
                for (int rm = 0; rm <= 4; ++rm) {
                    if (r == 1 && (rm == 0 || rm == 1 || rm == 3)) continue;
                    Digraph D = build_ck_ir_leaves(k, r, m, rm);
                    check_struct("CkIr(k=" + to_string(k) + ",r=" + to_string(r) + ",m=" + to_string(m) + ",rm=" + to_string(rm) + ")", D, rm == 2);
                }
            }
        }
    }

    for (int k : {3, 4, 5}) {
        for (int dc = 0; dc <= 1; ++dc) {
            int cdeg = dc ? 2 : 1;
            for (int m1 = 1; m1 <= 4 - cdeg; ++m1) {
                for (int m2 = 1; m2 <= 3; ++m2) {
                    for (int sp = 0; sp <= 1; ++sp) {
                        Digraph D = build_2level_d4out(k, dc, m1, m2, sp);
                        check_struct("2Level(k=" + to_string(k) + ",dc=" + to_string(dc) + ",m1=" + to_string(m1) + ",m2=" + to_string(m2) + ",sp=" + to_string(sp) + ")", D, true);
                    }
                }
            }
        }
    }
    cout << "Structured min BEST = " << min_struct << "\n";

    mt19937 rng(20261205);
    long long total_evals = 0;
    for (int allow_digons : {1, 0}) {
        int min_sa = 1e9;
        string mode_s = allow_digons ? "DIGONS" : "ORIENTED";
        vector<int> ns = allow_digons ? vector<int>{9, 12, 15, 18, 21, 24, 27}
                                      : vector<int>{12, 15, 18, 21, 24, 27, 30};
        for (int n : ns) {
            int restarts = 8;
            int steps = 700;
            for (int r = 0; r < restarts; ++r) {
                Digraph D;
                if (allow_digons && n % 3 == 0 && r % 2 == 0) D = build_digon_core_leaves(n / 3, n == 9, 2, 0);
                else if (!allow_digons && n % 6 == 0 && r % 2 == 0) D = build_ck_ir_leaves(n / 6, 2, 2, 0);
                else D = random_d4out(n, allow_digons, rng);

                EvalRes cur = evaluate(D);
                total_evals++;
                double cur_sc = cur.best_all * 1000.0 + cur.smooth;

                for (int st = 0; st < steps; ++st) {
                    int mv = rng() % 3;
                    int u1 = -1, v1 = -1, u2 = -1, v2 = -1;
                    bool ok = false;
                    if (mv == 0) {
                        for (int tries = 0; tries < 10; ++tries) {
                            int u = rng() % n, v = rng() % n;
                            if (u != v && !D.adj[u][v] && (allow_digons || !D.adj[v][u]) && (int)D.out[u].size() < 4) {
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
                                if (w == u || w == v || D.adj[u][w] || (!allow_digons && D.adj[w][u])) continue;
                                D.remove_arc(u, v); D.add_arc(u, w);
                                u1 = u; v1 = v; u2 = u; v2 = w; ok = true; break;
                            } else {
                                if (D.out[u].size() <= 1) continue;
                                int x = rng() % n;
                                if (x == u || x == v || D.adj[x][v] || (!allow_digons && D.adj[v][x]) || (int)D.out[x].size() >= 4) continue;
                                D.remove_arc(u, v); D.add_arc(x, v);
                                u1 = u; v1 = v; u2 = x; v2 = v; ok = true; break;
                            }
                        }
                    }
                    if (!ok) continue;

                    EvalRes nxt = evaluate(D);
                    total_evals++;
                    double nxt_sc = nxt.best_all * 1000.0 + nxt.smooth;
                    double T = 15.0 * pow(0.05, (double)st / steps);
                    if (nxt_sc <= cur_sc || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur_sc - nxt_sc) / T)) {
                        cur = nxt; cur_sc = nxt_sc;
                        if (cur.best_all < min_sa) {
                            min_sa = cur.best_all;
                            cout << "[SA " << mode_s << " n=" << n << "] NEW MIN BEST=" << min_sa
                                 << " (t1=" << cur.best_t1 << ", t2_is=" << cur.best_t2_is
                                 << ", t2_arc=" << cur.best_t2_arc << ")\n";
                            if (min_sa < 0) print_graph(D);
                        }
                    } else {
                        if (mv == 0) D.remove_arc(u1, v1);
                        else if (mv == 1) D.add_arc(u1, v1);
                        else { D.remove_arc(u2, v2); D.add_arc(u1, v1); }
                    }
                }
            }
        }
        cout << "SA " << mode_s << " min BEST = " << min_sa << "\n";
    }
    cout << "DONE. total_evals=" << total_evals << "\n";
    return 0;
}
