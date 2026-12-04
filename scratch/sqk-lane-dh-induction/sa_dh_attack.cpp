#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint16_t out[16] = {};
    uint16_t in[16] = {};
    uint16_t all_mask = 0;

    Digraph(int n_) : n(n_), all_mask((1u << n_) - 1) {}

    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1;
    }

    vector<uint16_t> maximal_qk_cov() const {
        vector<uint16_t> covs;
        covs.reserve(256);

        uint16_t npp[16];
        for (int v = 0; v < n; v++) {
            uint16_t s = out[v] | (1u << v);
            uint16_t tmp = out[v];
            while (tmp) {
                int w = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                s |= out[w];
            }
            npp[v] = s;
        }

        auto dfs_full = [&](auto& self, int idx, uint16_t forb, uint16_t n1, uint16_t n2) -> void {
            if (n2 == all_mask) {
                covs.push_back(n1);
            }
            for (int v = idx; v < n; v++) {
                if ((forb >> v) & 1) continue;
                self(self, v + 1, forb | out[v] | in[v] | (1u << v), n1 | out[v] | (1u << v), n2 | npp[v]);
            }
        };
        dfs_full(dfs_full, 0, 0, 0, 0);

        sort(covs.begin(), covs.end());
        covs.erase(unique(covs.begin(), covs.end()), covs.end());

        vector<uint16_t> max_covs;
        sort(covs.begin(), covs.end(), [](uint16_t a, uint16_t b) {
            int pa = __builtin_popcount(a), pb = __builtin_popcount(b);
            return pa != pb ? pa > pb : a > b;
        });
        for (uint16_t m : covs) {
            bool sub = false;
            for (uint16_t mm : max_covs) {
                if ((m & mm) == m) { sub = true; break; }
            }
            if (!sub) max_covs.push_back(m);
        }
        return max_covs;
    }
};

struct DHResult {
    bool ok;
    int nodes;
    int sols;
    vector<uint16_t> assign;
};

DHResult solve_dh(const Digraph& D, const vector<uint16_t>& max_covs, int sol_limit = 1) {
    int n = D.n;
    int m = (int)max_covs.size();
    vector<vector<int>> dom(n);
    for (int x = 0; x < n; x++) {
        for (int i = 0; i < m; i++) {
            if ((max_covs[i] >> x) & 1) dom[x].push_back(i);
        }
        if (dom[x].empty()) return {false, 0, 0, {}};
    }

    vector<int> chosen(n, -1);
    vector<uint16_t> assign(n, 0);
    int nodes = 0, sols = 0;

    auto bt = [&](auto& self, vector<vector<int>>& cur_dom, int assigned_cnt) -> bool {
        nodes++;
        if (assigned_cnt == n) {
            sols++;
            if (sols == 1) {
                for (int x = 0; x < n; x++) assign[x] = max_covs[chosen[x]];
            }
            return sols >= sol_limit;
        }
        int best_x = -1, best_sz = 1e9;
        for (int x = 0; x < n; x++) {
            if (chosen[x] != -1) continue;
            int sz = (int)cur_dom[x].size();
            if (sz == 0) return false;
            if (sz < best_sz) { best_sz = sz; best_x = x; }
        }
        for (int cid : cur_dom[best_x]) {
            chosen[best_x] = cid;
            uint16_t mc = max_covs[cid];
            vector<vector<int>> next_dom = cur_dom;
            bool ok = true;
            for (int y = 0; y < n; y++) {
                if (chosen[y] != -1) continue;
                if ((mc >> y) & 1) continue;
                auto& dy = next_dom[y];
                int w = 0;
                for (int j : dy) {
                    if ((max_covs[j] >> best_x) & 1) dy[w++] = j;
                }
                dy.resize(w);
                if (w == 0) { ok = false; break; }
            }
            if (ok) {
                if (self(self, next_dom, assigned_cnt + 1)) {
                    chosen[best_x] = -1;
                    return true;
                }
            }
            chosen[best_x] = -1;
        }
        return false;
    };

    bt(bt, dom, 0);
    return {sols > 0, nodes, sols, assign};
}

double approx_fh_val(const Digraph& D, const vector<uint16_t>& max_covs, int iters = 25) {
    int n = D.n;
    int m = (int)max_covs.size();
    vector<vector<int>> dom(n);
    for (int x = 0; x < n; x++) {
        for (int i = 0; i < m; i++)
            if ((max_covs[i] >> x) & 1) dom[x].push_back(i);
        if (dom[x].empty()) return 0.0;
    }
    int P = n * (n - 1) / 2;
    vector<double> w(P, 1.0 / P);
    vector<double> avg_cov(P, 0.0);
    double eta = 0.7;

    for (int it = 0; it < iters; it++) {
        vector<uint16_t> bestM(n, 0);
        for (int x = 0; x < n; x++) {
            double best_s = -1.0;
            uint16_t bm = max_covs[dom[x][0]];
            for (int cid : dom[x]) {
                uint16_t mc = max_covs[cid];
                double s = 0.0;
                for (int y = 0; y < n; y++) {
                    if (y == x || !((mc >> y) & 1)) continue;
                    int a = min(x, y), b = max(x, y);
                    int pid = a * n - a * (a + 1) / 2 + (b - a - 1);
                    s += w[pid];
                }
                if (s > best_s) { best_s = s; bm = mc; }
            }
            bestM[x] = bm;
        }
        double sumw = 0.0;
        int pid = 0;
        for (int x = 0; x < n; x++) {
            for (int y = x + 1; y < n; y++) {
                double c = (((bestM[x] >> y) & 1) ? 1.0 : 0.0) + (((bestM[y] >> x) & 1) ? 1.0 : 0.0);
                avg_cov[pid] += c;
                w[pid] *= exp(-eta * c);
                sumw += w[pid];
                pid++;
            }
        }
        for (int i = 0; i < P; i++) w[i] /= sumw;
    }
    double mn = 1e9;
    for (int i = 0; i < P; i++) mn = min(mn, avg_cov[i] / iters);
    return mn;
}

bool is_source_free(const Digraph& D) {
    for (int v = 0; v < D.n; v++) if (D.in[v] == 0) return false;
    return true;
}

bool has_alpha_gt2(const Digraph& D) {
    int n = D.n;
    for (int i = 0; i < n; i++) {
        uint16_t ni = D.out[i] | D.in[i] | (1u << i);
        uint16_t mi = D.all_mask & ~ni;
        while (mi) {
            int j = __builtin_ctz(mi);
            mi &= mi - 1;
            if (j <= i) continue;
            uint16_t nj = D.out[j] | D.in[j] | (1u << j);
            if ((D.all_mask & ~(ni | nj)) != 0) return true;
        }
    }
    return false;
}

bool has_triangle(const Digraph& D) {
    int n = D.n;
    for (int i = 0; i < n; i++) {
        uint16_t adj_i = D.out[i] | D.in[i];
        uint16_t t = adj_i >> (i + 1);
        while (t) {
            int j = i + 1 + __builtin_ctz(t);
            t &= t - 1;
            uint16_t adj_j = D.out[j] | D.in[j];
            if ((adj_i & adj_j) >> (j + 1)) return true;
        }
    }
    return false;
}

void print_digraph(const Digraph& D, const string& tag) {
    cout << "=== " << tag << " (n=" << D.n << ") ===\n";
    for (int u = 0; u < D.n; u++) {
        cout << u << ":";
        for (int v = 0; v < D.n; v++) if (D.has_arc(u, v)) cout << " " << v;
        cout << "\n";
    }
}

int main() {
    mt19937_64 rng(20261204);

    auto run_sa = [&](const string& name, int n, int mode, int restarts, int steps) {
        int total_tested = 0;
        int dh_failures = 0;
        double min_fh = 1e9;
        int max_nodes = 0;
        int min_sols = 1e9;

        for (int r = 0; r < restarts; r++) {
            Digraph D(n);
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = i % (mode == 2 ? 4 : 5);

            if (mode == 5) {
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                for (int k = 0; k < n * 2; k++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool had_uv = D.has_arc(u, v), had_vu = D.has_arc(v, u);
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (has_alpha_gt2(D)) {
                        if (had_uv) D.add_arc(u, v);
                        if (had_vu) D.add_arc(v, u);
                    }
                }
            } else if (mode == 4) {
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if ((rng() % 100) < 40) {
                            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                            if (has_triangle(D)) { D.rem_arc(i, j); D.rem_arc(j, i); }
                        }
                    }
                }
            } else {
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if ((mode == 2 || mode == 3) && col[i] == col[j]) continue;
                        int p = rng() % 100;
                        if (mode == 0) {
                            if (p < 35) D.add_arc(i, j);
                            else if (p < 70) D.add_arc(j, i);
                            else if (p < 80) { D.add_arc(i, j); D.add_arc(j, i); }
                        } else {
                            if (p < 38) D.add_arc(i, j);
                            else if (p < 76) D.add_arc(j, i);
                        }
                    }
                }
            }

            auto eval = [&](const Digraph& G) -> double {
                auto covs = G.maximal_qk_cov();
                total_tested++;
                auto res = solve_dh(G, covs, 20);
                if (!res.ok) {
                    dh_failures++;
                    print_digraph(G, "DH COUNTEREXAMPLE in " + name);
                    return -1000.0;
                }
                if (res.nodes > max_nodes) max_nodes = res.nodes;
                if (res.sols < min_sols) min_sols = res.sols;
                double fh = approx_fh_val(G, covs, 18);
                if (fh < min_fh) min_fh = fh;
                double score = fh + 0.015 * res.sols - 0.002 * min(res.nodes, 500);
                if (!is_source_free(G)) score += 0.3;
                return score;
            };

            double cur_score = eval(D);
            if (dh_failures > 0) break;

            for (int st = 0; st < steps; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((mode == 2 || mode == 3) && col[u] == col[v]) continue;

                Digraph D2 = D;
                if (mode == 0) {
                    int op = rng() % 4;
                    D2.rem_arc(u, v); D2.rem_arc(v, u);
                    if (op == 1 || op == 3) D2.add_arc(u, v);
                    if (op == 2 || op == 3) D2.add_arc(v, u);
                } else {
                    int op = rng() % 3;
                    D2.rem_arc(u, v); D2.rem_arc(v, u);
                    if (op == 1) D2.add_arc(u, v);
                    if (op == 2) D2.add_arc(v, u);
                }
                if (mode == 4 && has_triangle(D2)) continue;
                if (mode == 5 && has_alpha_gt2(D2)) continue;

                double ns = eval(D2);
                if (dh_failures > 0) break;
                double T = 0.08 * (1.0 - (double)st / steps) + 0.005;
                if (ns <= cur_score || exp((cur_score - ns) / T) > (double)(rng() % 10000) / 10000.0) {
                    D = D2;
                    cur_score = ns;
                }
            }
            if (dh_failures > 0) break;
        }
        cout << "[" << name << "] n=" << n << " tested=" << total_tested
             << " dh_fail=" << dh_failures << " min_sols=" << min_sols
             << " max_nodes=" << max_nodes << " min_mwu_fh=" << fixed << setprecision(3) << min_fh << "\n";
    };

    run_sa("general", 7, 0, 15, 250);
    run_sa("oriented", 8, 1, 20, 300);
    run_sa("oriented", 9, 1, 20, 300);
    run_sa("oriented", 10, 1, 15, 250);
    run_sa("oriented", 11, 1, 10, 200);
    run_sa("4-colorable", 8, 2, 20, 300);
    run_sa("4-colorable", 10, 2, 15, 250);
    run_sa("4-colorable", 12, 2, 8, 150);
    run_sa("5-colorable", 10, 3, 15, 250);
    run_sa("triangle-free", 9, 4, 20, 300);
    run_sa("triangle-free", 11, 4, 12, 200);
    run_sa("alpha<=2", 9, 5, 20, 300);
    run_sa("alpha<=2", 10, 5, 20, 300);
    run_sa("alpha<=2", 11, 5, 15, 200);
    return 0;
}
