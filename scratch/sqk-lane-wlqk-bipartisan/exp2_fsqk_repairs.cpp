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

vector<uint32_t> enumerate_qks(int n, const vector<uint32_t>& adj, uint32_t sub_mask) {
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

double val_fsqk_from_list(int n, const vector<uint32_t>& qks) {
    if (qks.empty()) return 1.0;
    vector<vector<double>> A(qks.size(), vector<double>(n, 1.0));
    for (size_t i = 0; i < qks.size(); ++i)
        for (int v = 0; v < n; ++v)
            if ((qks[i] >> v) & 1) A[i][v] = 0.0;
    auto res = solve_game_fast(A);
    return 1.0 - res.val;
}

double val_fsqk_on_Q0(const vector<int>& q0_verts, const vector<uint32_t>& qks) {
    if (qks.empty()) return 1.0;
    int k = (int)q0_verts.size();
    vector<vector<double>> A(qks.size(), vector<double>(k, 1.0));
    for (size_t i = 0; i < qks.size(); ++i)
        for (int j = 0; j < k; ++j)
            if ((qks[i] >> q0_verts[j]) & 1) A[i][j] = 0.0;
    auto res = solve_game_fast(A);
    return 1.0 - res.val;
}

vector<uint32_t> get_cl_any_v(int n, const vector<uint32_t>& adj) {
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> res;
    for (int v = 0; v < n; ++v) {
        uint32_t rem = full & ~out_closed(adj, 1u << v);
        auto sub = enumerate_qks(n, adj, rem);
        for (uint32_t Qp : sub) res.push_back(cl_lift(adj, 1u << v, Qp));
    }
    sort(res.begin(), res.end());
    res.erase(unique(res.begin(), res.end()), res.end());
    return res;
}

vector<uint32_t> get_direct2_plus_a5(int n, const vector<uint32_t>& adj, uint32_t u_mask) {
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> res;
    for (int u = 0; u < n; ++u) {
        if (!((u_mask >> u) & 1)) continue;
        uint32_t rem1 = full & ~out_closed(adj, 1u << u);
        for (uint32_t Qp : enumerate_qks(n, adj, rem1)) {
            res.push_back(cl_lift(adj, 1u << u, Qp));
        }
        uint32_t rem2 = full & ~out_two_closed(adj, 1u << u);
        for (uint32_t Qp : enumerate_qks(n, adj, rem2)) {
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
    if ((int)adj.size() != n) { cout << "[]"; return; }
    cout << "[";
    for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 < n ? "," : "");
    cout << "]";
}

int main() {
    cout << fixed << setprecision(6);
    mt19937_64 rng(202612042);

    cout << "=== SA Attack on Target 2 FSQK Repairs: CL-Any-V and Direct-2Step-U + A5-pruned ===\n";
    for (int n : {6, 7, 8, 9, 10, 11}) {
        double max_cl_any = 0.0, max_cl_any_ori = 0.0;
        double max_d2a5 = 0.0, max_d2a5_ori = 0.0;
        vector<uint32_t> best_cl_adj(n, 0), best_cl_ori_adj(n, 0), best_d2_adj(n, 0), best_d2_ori_adj(n, 0);
        uint32_t best_d2_q0 = 0, best_d2_ori_q0 = 0;

        int restarts = (n <= 8) ? 60 : 25;
        int steps = (n <= 8) ? 160 : 70;
        for (int r = 0; r < restarts; ++r) {
            bool digon_mode = (r % 2 == 0);
            bool test_d2 = (r % 4 >= 2);
            vector<uint32_t> adj(n, 0);
            for (int i = 0; i < n; ++i) adj[i] |= (1u << ((i + 1) % n));
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if ((adj[u] >> v) & 1) continue;
                    if ((adj[v] >> u) & 1) continue;
                    if (digon_mode) {
                        if (rng() % 3 == 0) adj[u] |= (1u << v);
                        if (rng() % 3 == 0) adj[v] |= (1u << u);
                    } else {
                        int c = rng() % 3;
                        if (c == 1) adj[u] |= (1u << v);
                        else if (c == 2) adj[v] |= (1u << u);
                    }
                }

            auto eval_state = [&](const vector<uint32_t>& a, uint32_t& best_q0_out) -> double {
                if (!is_source_free(n, a)) return -1.0;
                if (!test_d2) {
                    auto f = get_cl_any_v(n, a);
                    if (f.size() > 160) return 0.0;
                    return val_fsqk_from_list(n, f);
                } else {
                    auto qks = enumerate_qks(n, a, (1u << n) - 1);
                    if (qks.size() > 120) return 0.0;
                    double worst = 0.0;
                    uint32_t full = (1u << n) - 1;
                    int lim = min((int)qks.size(), 6);
                    for (int qi = 0; qi < lim; ++qi) {
                        uint32_t Q0 = qks[(qi * 7) % qks.size()];
                        vector<int> q0v;
                        for (int v = 0; v < n; ++v) if ((Q0 >> v) & 1) q0v.push_back(v);
                        if (q0v.empty()) continue;
                        auto fam = get_direct2_plus_a5(n, a, full & ~Q0);
                        double val = val_fsqk_on_Q0(q0v, fam);
                        if (val > worst) { worst = val; best_q0_out = Q0; }
                    }
                    return worst;
                }
            };

            uint32_t cur_q0 = 0;
            double cur = eval_state(adj, cur_q0);
            auto update_best = [&]() {
                if (!test_d2) {
                    if (cur > max_cl_any) { max_cl_any = cur; best_cl_adj = adj; }
                    if (!digon_mode && cur > max_cl_any_ori) { max_cl_any_ori = cur; best_cl_ori_adj = adj; }
                } else {
                    if (cur > max_d2a5) { max_d2a5 = cur; best_d2_adj = adj; best_d2_q0 = cur_q0; }
                    if (!digon_mode && cur > max_d2a5_ori) { max_d2a5_ori = cur; best_d2_ori_adj = adj; best_d2_ori_q0 = cur_q0; }
                }
            };
            update_best();
            for (int st = 0; st < steps; ++st) {
                auto nxt = adj;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (digon_mode) {
                    nxt[u] ^= (1u << v);
                } else {
                    nxt[u] &= ~(1u << v); nxt[v] &= ~(1u << u);
                    int m = rng() % 3;
                    if (m == 1) nxt[u] |= (1u << v);
                    else if (m == 2) nxt[v] |= (1u << u);
                }
                if (!is_source_free(n, nxt)) continue;
                uint32_t nxt_q0 = 0;
                double nv = eval_state(nxt, nxt_q0);
                double temp = 0.04 * (1.0 - (double)st / steps) + 0.002;
                if (nv >= cur || uniform_real_distribution<>(0,1)(rng) < exp((nv - cur) / temp)) {
                    adj = nxt; cur = nv; cur_q0 = nxt_q0;
                }
                update_best();
            }
        }
        cout << "n=" << setw(2) << n
             << " | CL-Any-V(all)=" << max_cl_any << " "; print_adj(n, best_cl_adj);
        cout << " | CL-Any-V(ori)=" << max_cl_any_ori
             << " | D2+A5(all)=" << max_d2a5 << " "; print_adj(n, best_d2_adj);
        cout << " (Q0=" << best_d2_q0 << ")"
             << " | D2+A5(ori)=" << max_d2a5_ori << "\n";
    }
    return 0;
}
