#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct LPResult {
    double val;
    vector<double> x;
    vector<double> y;
};

LPResult solve_game_fast(const vector<vector<double>>& A) {
    int m = (int)A.size();
    int n = (int)A[0].size();
    double min_a = 1e300;
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < n; ++j)
            if (A[i][j] < min_a) min_a = A[i][j];
    double shift = (min_a <= 0.0) ? (1.0 - min_a) : 0.0;

    int ncols = n + m;
    vector<vector<double>> tab(m + 1, vector<double>(ncols + 1, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) tab[i][j] = A[i][j] + shift;
        tab[i][n + i] = 1.0;
        tab[i][ncols] = 1.0;
    }
    for (int j = 0; j < n; ++j) tab[m][j] = -1.0;
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) basis[i] = n + i;

    const double EPS = 1e-11;
    for (int iter = 0; iter < 50000; ++iter) {
        int enter = -1;
        double best_rc = -EPS;
        for (int c = 0; c < ncols; ++c) {
            if (tab[m][c] < best_rc) { best_rc = tab[m][c]; enter = c; }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_ratio = 1e300;
        for (int r = 0; r < m; ++r) {
            if (tab[r][enter] > EPS) {
                double ratio = tab[r][ncols] / tab[r][enter];
                if (ratio < best_ratio - 1e-13 ||
                    (fabs(ratio - best_ratio) <= 1e-13 && (leave == -1 || basis[r] < basis[leave]))) {
                    best_ratio = ratio; leave = r;
                }
            }
        }
        if (leave == -1) break;
        double piv = tab[leave][enter];
        for (int c = 0; c <= ncols; ++c) tab[leave][c] /= piv;
        for (int r = 0; r <= m; ++r) {
            if (r == leave) continue;
            double f = tab[r][enter];
            if (fabs(f) > 1e-15)
                for (int c = 0; c <= ncols; ++c) tab[r][c] -= f * tab[leave][c];
        }
        basis[leave] = enter;
    }
    vector<double> v(n, 0.0), u(m, 0.0);
    for (int r = 0; r < m; ++r) if (basis[r] < n) v[basis[r]] = max(0.0, tab[r][ncols]);
    for (int i = 0; i < m; ++i) u[i] = max(0.0, tab[m][n + i]);
    double sum_v = accumulate(v.begin(), v.end(), 0.0);
    double sum_u = accumulate(u.begin(), u.end(), 0.0);
    LPResult res;
    res.val = (sum_v > 0) ? (1.0 / sum_v - shift) : -1.0;
    res.x.resize(m, 0.0); res.y.resize(n, 0.0);
    if (sum_u > 0) for (int i = 0; i < m; ++i) res.x[i] = u[i] / sum_u;
    if (sum_v > 0) for (int j = 0; j < n; ++j) res.y[j] = v[j] / sum_v;
    return res;
}

inline uint32_t out_closed(const vector<uint32_t>& adj, uint32_t mask) {
    uint32_t res = mask, m = mask;
    while (m) { int u = __builtin_ctz(m); res |= adj[u]; m &= m - 1; }
    return res;
}

inline uint32_t out_two_closed(const vector<uint32_t>& adj, uint32_t mask) {
    return out_closed(adj, out_closed(adj, mask));
}

bool is_source_free(int n, const vector<uint32_t>& adj) {
    uint32_t has_in = 0;
    for (int u = 0; u < n; ++u) has_in |= adj[u];
    return has_in == ((1u << n) - 1);
}

vector<uint32_t> enumerate_qks_capped(int n, const vector<uint32_t>& adj, uint32_t sub_mask, int cap = 400) {
    vector<int> verts;
    for (int v = 0; v < n; ++v) if ((sub_mask >> v) & 1) verts.push_back(v);
    int k = (int)verts.size();
    vector<uint32_t> sadj(n, 0), conf(n, 0);
    for (int u : verts) sadj[u] = adj[u] & sub_mask;
    for (int u : verts) {
        uint32_t c = sadj[u];
        for (int v : verts) if ((sadj[v] >> u) & 1) c |= (1u << v);
        conf[u] = c;
    }
    vector<uint32_t> qks;
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forb) -> void {
        if ((int)qks.size() >= cap) return;
        if (idx == k) {
            uint32_t n1 = cur, m = cur;
            while (m) { int u = __builtin_ctz(m); n1 |= sadj[u]; m &= m - 1; }
            uint32_t n2 = n1; m = n1;
            while (m) { int u = __builtin_ctz(m); n2 |= sadj[u]; m &= m - 1; }
            if (n2 == sub_mask) qks.push_back(cur);
            return;
        }
        int v = verts[idx];
        self(self, idx + 1, cur, forb);
        if (!((forb >> v) & 1)) self(self, idx + 1, cur | (1u << v), forb | conf[v]);
    };
    dfs(dfs, 0, 0, 0);
    return qks;
}

inline uint32_t cl_lift(const vector<uint32_t>& adj, uint32_t S, uint32_t Qp) {
    uint32_t blk = 0, m = Qp;
    while (m) { int u = __builtin_ctz(m); blk |= adj[u]; m &= m - 1; }
    return Qp | (S & ~blk);
}

double val_fsqk_on_Q0(const vector<int>& q0_verts, const vector<uint32_t>& qks) {
    if (qks.empty()) return 1.0;
    int k = (int)q0_verts.size();
    // Deduplicate rows (projections onto q0_verts) to keep LP tiny!
    vector<uint32_t> projs;
    projs.reserve(qks.size());
    for (uint32_t Q : qks) {
        uint32_t p = 0;
        for (int j = 0; j < k; ++j) if ((Q >> q0_verts[j]) & 1) p |= (1u << j);
        projs.push_back(p);
    }
    sort(projs.begin(), projs.end());
    projs.erase(unique(projs.begin(), projs.end()), projs.end());
    vector<vector<double>> A(projs.size(), vector<double>(k, 1.0));
    for (size_t i = 0; i < projs.size(); ++i)
        for (int j = 0; j < k; ++j)
            if ((projs[i] >> j) & 1) A[i][j] = 0.0;
    auto res = solve_game_fast(A);
    return 1.0 - res.val;
}

// Direct 2-step (singleton S={u} in U) + A5-pruned (singleton S={u} in U)
vector<uint32_t> get_d2_plus_a5(int n, const vector<uint32_t>& adj, uint32_t u_mask) {
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> res;
    for (int u = 0; u < n; ++u) {
        if (!((u_mask >> u) & 1)) continue;
        uint32_t rem1 = full & ~out_closed(adj, 1u << u);
        for (uint32_t Qp : enumerate_qks_capped(n, adj, rem1, 200))
            res.push_back(cl_lift(adj, 1u << u, Qp));
        uint32_t rem2 = full & ~out_two_closed(adj, 1u << u);
        for (uint32_t Qp : enumerate_qks_capped(n, adj, rem2, 200)) {
            bool blk = false;
            uint32_t m = Qp;
            while (m) {
                int x = __builtin_ctz(m);
                if ((adj[x] >> u) & 1) { blk = true; break; }
                m &= m - 1;
            }
            if (!blk) res.push_back(Qp | (1u << u));
        }
    }
    sort(res.begin(), res.end());
    res.erase(unique(res.begin(), res.end()), res.end());
    return res;
}

// Also test pure Direct-2Step-U (WITHOUT A5-pruned) and A5-pruned(singleton) alone!
vector<uint32_t> get_d2_only(int n, const vector<uint32_t>& adj, uint32_t u_mask) {
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> res;
    for (int u = 0; u < n; ++u) {
        if (!((u_mask >> u) & 1)) continue;
        uint32_t rem2 = full & ~out_two_closed(adj, 1u << u);
        for (uint32_t Qp : enumerate_qks_capped(n, adj, rem2, 200)) {
            bool blk = false;
            uint32_t m = Qp;
            while (m) {
                int x = __builtin_ctz(m);
                if ((adj[x] >> u) & 1) { blk = true; break; }
                m &= m - 1;
            }
            if (!blk) res.push_back(Qp | (1u << u));
        }
    }
    sort(res.begin(), res.end());
    res.erase(unique(res.begin(), res.end()), res.end());
    return res;
}

void print_adj(int n, const vector<uint32_t>& adj) {
    cout << "[";
    for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 < n ? "," : "");
    cout << "]";
}

int main() {
    cout << fixed << setprecision(6);
    mt19937_64 rng(202612043);

    cout << "=== Deep SA on Direct-2Step-U + A5-pruned (oriented & digons, n=6..12) ===\n";
    // Specifically construct (D, Q0) where Q0 is an independent set of size k in {3,4,5},
    // U = V \ Q0 is dense (near-tournament or oriented), and every q in Q0 has in-neighbor in U!
    for (int n : {6, 7, 8, 9, 10, 11, 12}) {
        int k = n / 2;
        int nU = n - k;
        double max_ori_d2a5 = 0.0, max_dig_d2a5 = 0.0;
        double max_ori_d2only = 0.0;
        vector<uint32_t> best_ori_adj(n, 0), best_dig_adj(n, 0);
        uint32_t u_mask = (1u << nU) - 1;
        vector<int> q0v;
        for (int i = nU; i < n; ++i) q0v.push_back(i);

        for (int r = 0; r < 40; ++r) {
            bool digon_mode = (r % 2 == 1);
            vector<uint32_t> adj(n, 0);
            // Make U a random source-free tournament or dense oriented graph
            for (int u = 0; u < nU; ++u) adj[u] |= (1u << ((u + 1) % nU));
            for (int u = 0; u < nU; ++u)
                for (int v = u + 1; v < nU; ++v) {
                    if (((adj[u] >> v) & 1) || ((adj[v] >> u) & 1)) continue;
                    if (digon_mode) {
                        if (rng() % 2 == 0) adj[u] |= (1u << v);
                        if (rng() % 2 == 0) adj[v] |= (1u << u);
                    } else {
                        if (rng() % 2 == 0) adj[u] |= (1u << v);
                        else adj[v] |= (1u << u);
                    }
                }
            // Connect U -> Q0 (each q gets at least 1 in-neighbor in U) and optional back-arcs Q0 -> U
            for (int j = 0; j < k; ++j) {
                int q = nU + j;
                int u = j % nU;
                adj[u] |= (1u << q);
                for (int u2 = 0; u2 < nU; ++u2) {
                    if (u2 == u) {
                        if (digon_mode && rng() % 3 == 0) adj[q] |= (1u << u2);
                    } else {
                        int c = rng() % 5;
                        if (c == 0) adj[u2] |= (1u << q);
                        else if (c == 1) adj[q] |= (1u << u2);
                    }
                }
            }

            auto eval_d2a5 = [&](const vector<uint32_t>& a) -> double {
                if (!is_source_free(n, a)) return -1.0;
                auto fam = get_d2_plus_a5(n, a, u_mask);
                return val_fsqk_on_Q0(q0v, fam);
            };
            double cur = eval_d2a5(adj);
            for (int st = 0; st < 120; ++st) {
                auto nxt = adj;
                int u = rng() % n, v = rng() % n;
                if (u == v || (u >= nU && v >= nU)) continue; // keep Q0 independent
                if (digon_mode) {
                    nxt[u] ^= (1u << v);
                } else {
                    nxt[u] &= ~(1u << v); nxt[v] &= ~(1u << u);
                    int m = rng() % 3;
                    if (m == 1) nxt[u] |= (1u << v);
                    else if (m == 2) nxt[v] |= (1u << u);
                }
                if (!is_source_free(n, nxt)) continue;
                double nv = eval_d2a5(nxt);
                double temp = 0.04 * (1.0 - (double)st / 120.0) + 0.002;
                if (nv >= cur || uniform_real_distribution<>(0,1)(rng) < exp((nv - cur) / temp)) {
                    adj = nxt; cur = nv;
                }
                if (!digon_mode) {
                    if (cur > max_ori_d2a5) { max_ori_d2a5 = cur; best_ori_adj = adj; }
                } else {
                    if (cur > max_dig_d2a5) { max_dig_d2a5 = cur; best_dig_adj = adj; }
                }
            }
            if (!digon_mode) {
                double d2o = val_fsqk_on_Q0(q0v, get_d2_only(n, adj, u_mask));
                if (d2o > max_ori_d2only) max_ori_d2only = d2o;
            }
        }
        cout << "n=" << setw(2) << n << " (|U|=" << nU << ",|Q0|=" << k << ")"
             << " | D2+A5(ori)=" << max_ori_d2a5
             << " | D2+A5(dig)=" << max_dig_d2a5
             << " | D2-only(ori)=" << max_ori_d2only;
        if (max_ori_d2a5 > 0.5001) { cout << " ORI_CE="; print_adj(n, best_ori_adj); }
        if (max_dig_d2a5 > 0.5001) { cout << " DIG_CE="; print_adj(n, best_dig_adj); }
        cout << "\n";
    }
    return 0;
}
