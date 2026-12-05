#include <bits/stdc++.h>
using namespace std;

static double solve_lp_min_max(const vector<uint32_t>& rows, int n, vector<double>* w_out = nullptr) {
    int m = (int)rows.size();
    if (m == 0) return 0.0;
    for (int j = 0; j < n; ++j) {
        bool covered = false;
        for (int i = 0; i < m; ++i) if ((rows[i] >> j) & 1u) { covered = true; break; }
        if (!covered) return 0.0;
    }
    int cols = n + m + 1;
    vector<double> tab((m + 1) * cols, 0.0);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) tab[i * cols + j] = ((rows[i] >> j) & 1u) ? 1.0 : 0.0;
        tab[i * cols + n + i] = 1.0;
        tab[i * cols + n + m] = 1.0;
    }
    for (int j = 0; j < n; ++j) tab[m * cols + j] = -1.0;
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) basis[i] = n + i;

    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; ++iter) {
        int enter = -1;
        double best_c = -EPS;
        for (int c = 0; c < n + m; ++c) {
            double v = tab[m * cols + c];
            if (v < best_c) { best_c = v; enter = c; }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_r = 1e300;
        for (int r = 0; r < m; ++r) {
            double a = tab[r * cols + enter];
            if (a > EPS) {
                double ratio = tab[r * cols + n + m] / a;
                if (ratio < best_r - 1e-12 || (fabs(ratio - best_r) <= 1e-12 && basis[r] < basis[leave])) {
                    best_r = ratio;
                    leave = r;
                }
            }
        }
        if (leave == -1) return 0.0;
        double piv = tab[leave * cols + enter];
        for (int c = 0; c < cols; ++c) tab[leave * cols + c] /= piv;
        for (int r = 0; r <= m; ++r) {
            if (r == leave) continue;
            double f = tab[r * cols + enter];
            if (fabs(f) > 1e-15) {
                for (int c = 0; c < cols; ++c) tab[r * cols + c] -= f * tab[leave * cols + c];
            }
        }
        basis[leave] = enter;
    }
    double val = tab[m * cols + n + m];
    if (val <= EPS) return 1.0;
    double t = 1.0 / val;
    if (w_out) {
        w_out->assign(n, 0.0);
        for (int r = 0; r < m; ++r) {
            if (basis[r] < n) (*w_out)[basis[r]] = max(0.0, tab[r * cols + n + m] * t);
        }
    }
    return t;
}

static bool is_sc(const vector<uint32_t>& adj, int n) {
    uint32_t full = (1u << n) - 1u;
    for (int s = 0; s < n; ++s) {
        uint32_t seen = 1u << s, frontier = 1u << s;
        while (frontier) {
            uint32_t next = 0;
            while (frontier) {
                int u = __builtin_ctz(frontier);
                frontier &= frontier - 1;
                next |= adj[u];
            }
            frontier = next & ~seen;
            seen |= frontier;
        }
        if (seen != full) return false;
    }
    return true;
}

static bool is_alpha_le_2(const vector<uint32_t>& adj, int n) {
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> gbar(n, 0);
    for (int i = 0; i < n; ++i) {
        uint32_t sym = adj[i];
        for (int j = 0; j < n; ++j) if ((adj[j] >> i) & 1u) sym |= (1u << j);
        gbar[i] = (full ^ sym) & ~(1u << i);
    }
    for (int i = 0; i < n; ++i) {
        uint32_t m = gbar[i];
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            if (j > i && (gbar[i] & gbar[j])) return false;
        }
    }
    return true;
}

static void get_qks_and_K(const vector<uint32_t>& adj, int n, vector<uint32_t>& qk_covs, vector<uint32_t>& K_covs) {
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> gbar(n, 0);
    vector<uint32_t> kings_gbar(n, 0);
    vector<uint32_t> n1(n, 0), n2(n, 0);
    for (int i = 0; i < n; ++i) {
        n1[i] = (1u << i) | adj[i];
        uint32_t m2 = n1[i], t = adj[i];
        while (t) { int u = __builtin_ctz(t); t &= t - 1; m2 |= adj[u]; }
        n2[i] = m2;
        uint32_t sym = adj[i];
        for (int j = 0; j < n; ++j) if ((adj[j] >> i) & 1u) sym |= (1u << j);
        gbar[i] = (full ^ sym) & ~(1u << i);
    }
    for (int x = 0; x < n; ++x) {
        uint32_t gb = gbar[x];
        uint32_t t = gb;
        while (t) {
            int k = __builtin_ctz(t);
            t &= t - 1;
            uint32_t m1 = (1u << k) | (adj[k] & gb);
            uint32_t m2 = m1, tt = adj[k] & gb;
            while (tt) { int u = __builtin_ctz(tt); tt &= tt - 1; m2 |= (adj[u] & gb); }
            if (m2 == gb) kings_gbar[x] |= (1u << k);
        }
    }
    qk_covs.clear();
    K_covs.clear();
    for (int i = 0; i < n; ++i) {
        if (n2[i] == full) {
            qk_covs.push_back(n1[i]);
            K_covs.push_back(n1[i]);
        }
    }
    for (int i = 0; i < n; ++i) {
        uint32_t m = gbar[i] >> (i + 1);
        while (m) {
            int j = i + 1 + __builtin_ctz(m);
            m &= m - 1;
            if ((n2[i] | n2[j]) == full) {
                uint32_t cov = n1[i] | n1[j];
                qk_covs.push_back(cov);
                if (((kings_gbar[i] >> j) & 1u) || ((kings_gbar[j] >> i) & 1u)) {
                    K_covs.push_back(cov);
                }
            }
        }
    }
}

int main() {
    mt19937_64 rng(20261205ULL);
    double global_min_K = 1.0, global_min_QK = 1.0;
    vector<uint32_t> best_K_adj, best_QK_adj;
    int best_K_n = 0, best_QK_n = 0;

    for (int n : {7, 8, 9, 10, 11, 12, 13, 14}) {
        double min_K_n = 1.0, min_QK_n = 1.0;
        int restarts = (n <= 11) ? 40 : 20;
        int steps = (n <= 11) ? 600 : 300;
        for (int r = 0; r < restarts; ++r) {
            vector<uint32_t> adj(n, 0);
            if (r % 2 == 0) {
                int n1 = 2 + (rng() % (n - 3));
                double pmiss = (r % 4 == 0) ? 1.0 : 0.7;
                for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) {
                    bool same = (i < n1 && j < n1) || (i >= n1 && j >= n1);
                    if (same || (double)(rng() % 1000) / 1000.0 >= pmiss) {
                        if (rng() & 1) adj[i] |= (1u << j); else adj[j] |= (1u << i);
                    }
                }
            } else {
                vector<uint32_t> gbar(n, 0);
                vector<pair<int,int>> edges;
                for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) edges.push_back({i, j});
                shuffle(edges.begin(), edges.end(), rng);
                double pmiss = 0.2 + 0.7 * (double)(r % 5) / 4.0;
                for (auto [u, v] : edges) {
                    if ((double)(rng() % 1000) / 1000.0 < pmiss && (gbar[u] & gbar[v]) == 0) {
                        gbar[u] |= (1u << v); gbar[v] |= (1u << u);
                    }
                }
                for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) {
                    if (!((gbar[i] >> j) & 1u)) {
                        if (rng() & 1) adj[i] |= (1u << j); else adj[j] |= (1u << i);
                    }
                }
            }
            if (!is_sc(adj, n)) continue;
            vector<uint32_t> qk_covs, K_covs;
            get_qks_and_K(adj, n, qk_covs, K_covs);
            double cur_K = solve_lp_min_max(K_covs, n);
            double cur_QK = solve_lp_min_max(qk_covs, n);
            if (cur_K < min_K_n) min_K_n = cur_K;
            if (cur_QK < min_QK_n) min_QK_n = cur_QK;
            if (cur_K < global_min_K) { global_min_K = cur_K; best_K_adj = adj; best_K_n = n; }
            if (cur_QK < global_min_QK) { global_min_QK = cur_QK; best_QK_adj = adj; best_QK_n = n; }

            for (int st = 0; st < steps; ++st) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int state = (((adj[u] >> v) & 1u) ? 1 : (((adj[v] >> u) & 1u) ? 2 : 0));
                int nstate = (state + 1 + (rng() & 1)) % 3;
                uint32_t old_u = adj[u], old_v = adj[v];
                adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
                if (nstate == 1) adj[u] |= (1u << v);
                else if (nstate == 2) adj[v] |= (1u << u);

                if (nstate == 0 && !is_alpha_le_2(adj, n)) {
                    adj[u] = old_u; adj[v] = old_v; continue;
                }
                if (!is_sc(adj, n)) {
                    adj[u] = old_u; adj[v] = old_v; continue;
                }
                get_qks_and_K(adj, n, qk_covs, K_covs);
                double nxt_K = solve_lp_min_max(K_covs, n);
                double nxt_QK = solve_lp_min_max(qk_covs, n);
                if (nxt_K < min_K_n) min_K_n = nxt_K;
                if (nxt_QK < min_QK_n) min_QK_n = nxt_QK;
                if (nxt_K < global_min_K) { global_min_K = nxt_K; best_K_adj = adj; best_K_n = n; }
                if (nxt_QK < global_min_QK) { global_min_QK = nxt_QK; best_QK_adj = adj; best_QK_n = n; }

                double temp = 0.03 * (1.0 - (double)st / steps) + 0.001;
                if (nxt_K <= cur_K || exp((cur_K - nxt_K) / temp) > (double)(rng() % 10000) / 10000.0) {
                    cur_K = nxt_K; cur_QK = nxt_QK;
                } else {
                    adj[u] = old_u; adj[v] = old_v;
                }
            }
        }
        cout << "n=" << n << ": min_K_LP=" << fixed << setprecision(6) << min_K_n
             << "  min_QK_LP=" << min_QK_n << "  ((n+1)/(2n)=" << (double)(n+1)/(2*n) << ")\n" << flush;
    }
    cout << "\nGlobal min K(D) LP = " << global_min_K << " at n=" << best_K_n << " adj=[";
    for (int i = 0; i < best_K_n; ++i) cout << best_K_adj[i] << (i + 1 < best_K_n ? "," : "");
    cout << "]\n";
    cout << "Global min QK(D) LP = " << global_min_QK << " at n=" << best_QK_n << " adj=[";
    for (int i = 0; i < best_QK_n; ++i) cout << best_QK_adj[i] << (i + 1 < best_QK_n ? "," : "");
    cout << "]\n";
    return 0;
}
