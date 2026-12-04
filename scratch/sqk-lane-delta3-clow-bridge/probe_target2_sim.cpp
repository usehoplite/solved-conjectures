#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    int d_out(int u) const { return __builtin_popcount(out[u]); }
    int d_in(int u) const { return __builtin_popcount(in[u]); }
};

struct QK {
    uint32_t qmask;
    uint32_t np_mask;
    int sz;
};

vector<QK> enumerate_qks(const Digraph& g, int max_qks = 20000) {
    int n = g.n;
    uint32_t all = (1u << n) - 1u;
    vector<uint32_t> n2(n, 0), adj(n, 0);
    for (int v = 0; v < n; ++v) {
        uint32_t np = g.out[v] | (1u << v);
        uint32_t reach2 = np;
        uint32_t m = g.out[v];
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            reach2 |= g.out[u];
        }
        n2[v] = reach2;
        adj[v] = g.out[v] | g.in[v] | (1u << v);
    }
    vector<QK> res;
    function<void(uint32_t, uint32_t, uint32_t, uint32_t)> dfs =
        [&](uint32_t qmask, uint32_t forbidden, uint32_t cov2, uint32_t np_mask) {
        if ((int)res.size() >= max_qks) return;
        if (cov2 == all) {
            res.push_back({qmask, np_mask, __builtin_popcount(qmask)});
            return;
        }
        uint32_t uncov = all & ~cov2;
        int best_cnt = 1e9;
        uint32_t best_cands = 0;
        uint32_t tmp = uncov;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            uint32_t cands = 0;
            uint32_t avail = all & ~forbidden;
            while (avail) {
                int v = __builtin_ctz(avail);
                avail &= avail - 1;
                if ((n2[v] >> u) & 1u) cands |= (1u << v);
            }
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_cands = cands;
                if (cnt == 1) break;
            }
        }
        uint32_t rem = best_cands;
        uint32_t extra_forbid = 0;
        while (rem) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(qmask | (1u << v), forbidden | adj[v] | extra_forbid,
                cov2 | n2[v], np_mask | g.out[v] | (1u << v));
            extra_forbid |= (1u << v);
        }
    };
    dfs(0, 0, 0, 0);
    return res;
}

double solve_sim_eps(int n, const vector<QK>& qks) {
    int K = (int)qks.size();
    if (K == 0) return 1e9;
    int m = n + 2;
    int nv = K + 2 + n;
    int total_vars = nv + m;
    vector<vector<double>> T(m + 1, vector<double>(total_vars + 1, 0.0));
    for (int j = 0; j < K; ++j) T[0][j] = 1.0;
    T[0][total_vars] = 1.0;
    for (int j = 0; j < K; ++j) T[1][j] = (double)qks[j].sz;
    T[1][K] = -1.0;
    T[1][K + 1] = 1.0;
    T[1][total_vars] = 0.5 * n;
    for (int u = 0; u < n; ++u) {
        for (int j = 0; j < K; ++j) {
            if ((qks[j].np_mask >> u) & 1u) T[2 + u][j] = 1.0;
        }
        T[2 + u][K] = 1.0;
        T[2 + u][K + 2 + u] = -1.0;
        T[2 + u][total_vars] = 0.5;
    }
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) {
        T[i][nv + i] = 1.0;
        basis[i] = nv + i;
    }
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j <= total_vars; ++j) T[m][j] -= T[i][j];
    }
    for (int i = 0; i < m; ++i) T[m][nv + i] = 0.0;

    auto pivot = [&](int r, int c) {
        double inv = 1.0 / T[r][c];
        for (int j = 0; j <= total_vars; ++j) T[r][j] *= inv;
        T[r][c] = 1.0;
        for (int i = 0; i <= m; ++i) {
            if (i == r) continue;
            double f = T[i][c];
            if (fabs(f) < 1e-13) continue;
            for (int j = 0; j <= total_vars; ++j) T[i][j] -= f * T[r][j];
            T[i][c] = 0.0;
        }
        basis[r] = c;
    };

    auto run_simplex = [&](int max_col) {
        for (int iter = 0; iter < 5000; ++iter) {
            int c = -1;
            double best = -1e-9;
            for (int j = 0; j < max_col; ++j) {
                if (T[m][j] < best) { best = T[m][j]; c = j; }
            }
            if (c == -1) break;
            int r = -1;
            double best_ratio = 1e100;
            for (int i = 0; i < m; ++i) {
                if (T[i][c] > 1e-10) {
                    double ratio = T[i][total_vars] / T[i][c];
                    if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && basis[i] > (r == -1 ? -1 : basis[r]))) {
                        best_ratio = ratio;
                        r = i;
                    }
                }
            }
            if (r == -1) break;
            pivot(r, c);
        }
    };

    run_simplex(total_vars);
    for (int i = 0; i < m; ++i) {
        if (basis[i] >= nv) {
            for (int j = 0; j < nv; ++j) {
                if (fabs(T[i][j]) > 1e-9) { pivot(i, j); break; }
            }
        }
    }
    fill(T[m].begin(), T[m].end(), 0.0);
    T[m][K] = 1.0;
    for (int i = 0; i < m; ++i) {
        if (basis[i] == K) {
            for (int j = 0; j <= total_vars; ++j) T[m][j] -= T[i][j];
        }
    }
    run_simplex(nv);
    double eps = -T[m][total_vars];
    if (eps < 1e-9) eps = 0.0;
    return eps;
}

Digraph make_paley7() {
    Digraph g(7);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; ++i)
        for (int q : qr) g.add_arc(i, (i + q) % 7);
    return g;
}

Digraph random_sf(int n, int max_din, bool sink_free, bool oriented, mt19937_64& rng) {
    Digraph g(n);
    for (int i = 0; i < n; ++i) g.add_arc(i, (i + 1) % n);
    int extra = rng() % (n * 2 + 1);
    for (int t = 0; t < extra; ++t) {
        int u = rng() % n, v = rng() % n;
        if (u == v || g.has_arc(u, v)) continue;
        if (oriented && g.has_arc(v, u)) continue;
        if (max_din > 0 && g.d_in(v) >= max_din) continue;
        g.add_arc(u, v);
    }
    (void)sink_free;
    return g;
}

void print_digraph(const Digraph& g, const string& label, double eps) {
    cout << "=== " << label << " (n=" << g.n << ", eps=" << fixed << setprecision(6) << eps << ") ===\n";
    for (int u = 0; u < g.n; ++u) {
        cout << "  " << u << " (d-=" << g.d_in(u) << ", d+=" << g.d_out(u) << "):";
        for (int v = 0; v < g.n; ++v) if (g.has_arc(u, v)) cout << " " << v;
        cout << "\n";
    }
}

void run_sa_sim(const string& name, int max_din, bool sink_free, bool oriented,
                const vector<int>& ns, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    double best_eps = -1.0;
    Digraph best_g;
    long long evals = 0;
    int ce_count = 0;

    for (int n : ns) {
        for (int r = 0; r < restarts; ++r) {
            Digraph g = random_sf(n, max_din, sink_free, oriented, rng);
            auto qks = enumerate_qks(g, 3000);
            if ((int)qks.size() >= 3000) continue;
            double cur = solve_sim_eps(n, qks);
            evals++;
            if (cur > best_eps) { best_eps = cur; best_g = g; }
            if (cur > 1e-6) ce_count++;
            for (int step = 0; step < steps; ++step) {
                double T = 0.05 * pow(0.05, (double)step / steps);
                Digraph ng = g;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool ok = false;
                if (ng.has_arc(u, v)) {
                    if (ng.d_in(v) > 1 && (!sink_free || ng.d_out(u) > 1)) {
                        ng.del_arc(u, v);
                        ok = true;
                    }
                } else {
                    if ((!oriented || !ng.has_arc(v, u)) && (max_din <= 0 || ng.d_in(v) < max_din)) {
                        ng.add_arc(u, v);
                        ok = true;
                    }
                }
                if (!ok) continue;
                auto nqks = enumerate_qks(ng, 3000);
                if ((int)nqks.size() >= 3000) continue;
                double nv = solve_sim_eps(n, nqks);
                evals++;
                if (nv > 1e-6) ce_count++;
                if (nv >= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((nv - cur) / T)) {
                    g = move(ng);
                    cur = nv;
                    if (cur > best_eps) {
                        best_eps = cur;
                        best_g = g;
                    }
                }
            }
        }
    }
    cout << "[" << name << "] evals=" << evals << " ce_hits=" << ce_count
         << " max_eps=" << fixed << setprecision(6) << best_eps << "\n";
    if (best_eps > 1e-6) print_digraph(best_g, name + " COUNTEREXAMPLE", best_eps);
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    {
        Digraph t7 = make_paley7();
        auto qks = enumerate_qks(t7);
        double eps = solve_sim_eps(7, qks);
        cout << "[Paley T_7] |QKs|=" << qks.size() << " eps=" << fixed << setprecision(6) << eps << "\n";
    }

    run_sa_sim("SF_DELTA_IN_LE3_ORI", 3, true, true,  {4, 5, 6, 7, 8, 9, 10, 11, 12}, 15, 250, 201);
    run_sa_sim("SF_DELTA_IN_LE3_DIG", 3, true, false, {4, 5, 6, 7, 8, 9, 10, 11, 12}, 15, 250, 202);
    run_sa_sim("GEN_SF_ORI", 0, false, true,  {4, 5, 6, 7, 8, 9, 10, 11}, 15, 250, 203);
    run_sa_sim("GEN_SF_DIG", 0, false, false, {4, 5, 6, 7, 8, 9, 10, 11}, 15, 250, 204);
    run_sa_sim("GEN_SINKFREE_ORI", 0, true, true,  {4, 5, 6, 7, 8, 9, 10, 11}, 15, 250, 205);
    run_sa_sim("GEN_SINKFREE_DIG", 0, true, false, {4, 5, 6, 7, 8, 9, 10, 11}, 15, 250, 206);
    return 0;
}
