#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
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

double val_wlqk_from_list(int n, const vector<uint32_t>& adj, const vector<uint32_t>& qks, vector<double>* w_out = nullptr) {
    if (qks.empty()) return 0.0;
    vector<vector<double>> A(qks.size(), vector<double>(n, 0.0));
    for (size_t i = 0; i < qks.size(); ++i) {
        uint32_t dom = out_closed(adj, qks[i]);
        for (int v = 0; v < n; ++v) if ((dom >> v) & 1) A[i][v] = 1.0;
    }
    auto res = solve_game_fast(A);
    if (w_out) *w_out = res.y;
    return res.val;
}

vector<uint32_t> get_cl1_qks(int n, const vector<uint32_t>& adj) {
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

vector<uint32_t> get_2r_qks(int n, const vector<uint32_t>& adj) {
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> res;
    for (int v = 0; v < n; ++v) {
        uint32_t rem = full & ~out_two_closed(adj, 1u << v);
        auto sub = enumerate_qks(n, adj, rem);
        for (uint32_t Qp : sub) {
            bool blk = false;
            uint32_t m = Qp;
            while (m) {
                int u = __builtin_ctz(m);
                if ((adj[u] >> v) & 1) { blk = true; break; }
                m &= m - 1;
            }
            if (!blk) res.push_back(Qp | (1u << v));
        }
    }
    sort(res.begin(), res.end());
    res.erase(unique(res.begin(), res.end()), res.end());
    return res;
}

double eval_strong_cl1(int n, const vector<uint32_t>& adj, const vector<double>& w) {
    uint32_t full = (1u << n) - 1;
    double best_v = -1.0;
    for (int v = 0; v < n; ++v) {
        uint32_t rem = full & ~out_closed(adj, 1u << v);
        double w_rem = 0.0;
        for (int u = 0; u < n; ++u) if ((rem >> u) & 1) w_rem += w[u];
        auto sub = enumerate_qks(n, adj, rem);
        double worst_qp = 2.0;
        bool any_valid = false;
        for (uint32_t Qp : sub) {
            uint32_t dom_h = out_closed(adj, Qp) & rem;
            double w_dom_h = 0.0;
            for (int u = 0; u < n; ++u) if ((dom_h >> u) & 1) w_dom_h += w[u];
            if (w_dom_h + 1e-12 >= 0.5 * w_rem) {
                any_valid = true;
                uint32_t Q = cl_lift(adj, 1u << v, Qp);
                uint32_t dom_d = out_closed(adj, Q);
                double w_dom_d = 0.0;
                for (int u = 0; u < n; ++u) if ((dom_d >> u) & 1) w_dom_d += w[u];
                if (w_dom_d < worst_qp) worst_qp = w_dom_d;
            }
        }
        if (any_valid && worst_qp > best_v) best_v = worst_qp;
    }
    return best_v;
}

void print_adj(int n, const vector<uint32_t>& adj) {
    cout << "[";
    for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 < n ? "," : "");
    cout << "]";
}

int main() {
    cout << fixed << setprecision(6);

    for (int n = 3; n <= 4; ++n) {
        int m_arcs = n * (n - 1);
        double min_wlqk = 2.0, min_cl1 = 2.0, min_2r = 2.0;
        vector<uint32_t> best_w_adj, best_cl1_adj, best_2r_adj;
        int empty_2r = 0;
        for (uint32_t mask = 0; mask < (1u << m_arcs); ++mask) {
            vector<uint32_t> adj(n, 0);
            int bit = 0;
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (u != v) {
                        if ((mask >> bit) & 1) adj[u] |= (1u << v);
                        ++bit;
                    }
            auto qks = enumerate_qks(n, adj, (1u << n) - 1);
            double vw = val_wlqk_from_list(n, adj, qks);
            if (vw < min_wlqk - 1e-9) { min_wlqk = vw; best_w_adj = adj; }
            auto cl1 = get_cl1_qks(n, adj);
            double vc = val_wlqk_from_list(n, adj, cl1);
            if (vc < min_cl1 - 1e-9) { min_cl1 = vc; best_cl1_adj = adj; }
            auto r2 = get_2r_qks(n, adj);
            if (r2.empty()) {
                ++empty_2r;
                if (min_2r > 0.0) { min_2r = 0.0; best_2r_adj = adj; }
            } else {
                double v2 = val_wlqk_from_list(n, adj, r2);
                if (v2 < min_2r - 1e-9) { min_2r = v2; best_2r_adj = adj; }
            }
        }
        cout << "EXHAUSTIVE ALL n=" << n << " (" << (1u << m_arcs) << " digraphs): "
             << "min_WLQK=" << min_wlqk << " "; print_adj(n, best_w_adj);
        cout << " | min_CL1=" << min_cl1 << " "; print_adj(n, best_cl1_adj);
        cout << " | min_2R=" << min_2r << " (empty=" << empty_2r << ")\n";
    }

    {
        int n = 5;
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) pairs.push_back({u, v});
        double min_wlqk = 2.0, min_cl1 = 2.0, min_2r = 2.0;
        vector<uint32_t> best_w_adj, best_cl1_adj, best_2r_adj;
        int total = 1;
        for (int i = 0; i < 10; ++i) total *= 3;
        for (int code = 0; code < total; ++code) {
            vector<uint32_t> adj(n, 0);
            int tmp = code;
            for (int e = 0; e < 10; ++e) {
                int s = tmp % 3; tmp /= 3;
                auto [u, v] = pairs[e];
                if (s == 1) adj[u] |= (1u << v);
                else if (s == 2) adj[v] |= (1u << u);
            }
            auto qks = enumerate_qks(n, adj, (1u << n) - 1);
            double vw = val_wlqk_from_list(n, adj, qks);
            if (vw < min_wlqk - 1e-9) { min_wlqk = vw; best_w_adj = adj; }
            auto cl1 = get_cl1_qks(n, adj);
            double vc = val_wlqk_from_list(n, adj, cl1);
            if (vc < min_cl1 - 1e-9) { min_cl1 = vc; best_cl1_adj = adj; }
            auto r2 = get_2r_qks(n, adj);
            double v2 = r2.empty() ? 0.0 : val_wlqk_from_list(n, adj, r2);
            if (v2 < min_2r - 1e-9) { min_2r = v2; best_2r_adj = adj; }
        }
        cout << "EXHAUSTIVE ORI n=5 (" << total << " digraphs): "
             << "min_WLQK=" << min_wlqk << " "; print_adj(n, best_w_adj);
        cout << " | min_CL1=" << min_cl1 << " "; print_adj(n, best_cl1_adj);
        cout << " | min_2R=" << min_2r << " "; print_adj(n, best_2r_adj); cout << "\n";
    }

    cout << "\n=== Strong 1-Step CL-Inductive WLQK Obstruction Search (n=4..7) ===\n";
    mt19937_64 rng(20261204);
    for (int n = 4; n <= 7; ++n) {
        double best_val = 2.0;
        vector<uint32_t> best_adj;
        vector<double> best_w;
        int trials = (n <= 6) ? 1200 : 800;
        for (int t = 0; t < trials; ++t) {
            vector<uint32_t> adj(n, 0);
            bool allow_digon = (t % 3 == 0);
            double p_edge = 0.35 + 0.55 * (t % 5) / 4.0;
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (allow_digon) {
                        if (uniform_real_distribution<>(0,1)(rng) < p_edge * 0.5) adj[u] |= (1u << v);
                        if (uniform_real_distribution<>(0,1)(rng) < p_edge * 0.5) adj[v] |= (1u << u);
                    } else {
                        if (uniform_real_distribution<>(0,1)(rng) < p_edge) {
                            if (rng() & 1) adj[u] |= (1u << v);
                            else adj[v] |= (1u << u);
                        }
                    }
                }
            }
            for (int wr = 0; wr < 6; ++wr) {
                vector<double> w(n);
                double s = 0;
                for (int i = 0; i < n; ++i) { w[i] = -log(max(1e-9, uniform_real_distribution<>(0,1)(rng))); s += w[i]; }
                for (int i = 0; i < n; ++i) w[i] /= s;
                double cur = eval_strong_cl1(n, adj, w);
                if (cur < 0.55) {
                    for (int step = 0; step < 60; ++step) {
                        vector<double> nw = w;
                        int a = rng() % n, b = rng() % n;
                        if (a == b) continue;
                        double d = uniform_real_distribution<>(0.0, 0.15)(rng) * nw[a];
                        nw[a] -= d; nw[b] += d;
                        double nv = eval_strong_cl1(n, adj, nw);
                        if (nv < cur) { cur = nv; w = nw; }
                    }
                }
                if (cur < best_val) { best_val = cur; best_adj = adj; best_w = w; }
            }
        }
        cout << "n=" << n << ": min Strong-CL1 = " << best_val << " adj=";
        print_adj(n, best_adj);
        cout << " w=[";
        for (int i = 0; i < n; ++i) cout << best_w[i] << (i + 1 < n ? "," : "");
        cout << "]\n";
    }

    cout << "\n=== SA Minimization of val_WLQK(D) and val_CL1(D) (n=6..12) ===\n";
    for (int n : {6, 7, 8, 9, 10, 11, 12}) {
        double min_w = 2.0, min_w_nontourn = 2.0, min_cl1 = 2.0;
        vector<uint32_t> best_w_adj, best_nt_adj, best_cl1_adj;
        int restarts = (n <= 9) ? 40 : 15;
        int steps = (n <= 9) ? 180 : 80;
        for (int r = 0; r < restarts; ++r) {
            bool digon_mode = (r % 3 == 0);
            bool nontourn_mode = (r % 3 == 1);
            vector<uint32_t> adj(n, 0);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (digon_mode) {
                        if (rng() % 3 == 0) adj[u] |= (1u << v);
                        if (rng() % 3 == 0) adj[v] |= (1u << u);
                    } else if (nontourn_mode) {
                        int c = rng() % 5;
                        if (c < 2) adj[u] |= (1u << v);
                        else if (c < 4) adj[v] |= (1u << u);
                    } else {
                        if (rng() & 1) adj[u] |= (1u << v);
                        else adj[v] |= (1u << u);
                    }
                }
            auto eval_fn = [&](const vector<uint32_t>& a, bool target_cl1) -> double {
                auto qks = target_cl1 ? get_cl1_qks(n, a) : enumerate_qks(n, a, (1u << n) - 1);
                if (qks.size() > 160) return 1.5;
                return val_wlqk_from_list(n, a, qks);
            };
            bool target_cl1 = (r % 2 == 1);
            double cur = eval_fn(adj, target_cl1);
            for (int st = 0; st < steps; ++st) {
                auto nxt = adj;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (digon_mode) {
                    nxt[u] ^= (1u << v);
                } else {
                    int mode = rng() % (nontourn_mode ? 3 : 2);
                    nxt[u] &= ~(1u << v); nxt[v] &= ~(1u << u);
                    if (mode == 0) nxt[u] |= (1u << v);
                    else if (mode == 1) nxt[v] |= (1u << u);
                }
                double nv = eval_fn(nxt, target_cl1);
                double temp = 0.04 * (1.0 - (double)st / steps) + 0.002;
                if (nv <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nv) / temp)) {
                    adj = nxt; cur = nv;
                }
                if (cur < 0.7) {
                    if (target_cl1) {
                        if (cur < min_cl1) { min_cl1 = cur; best_cl1_adj = adj; }
                    } else {
                        if (cur < min_w) { min_w = cur; best_w_adj = adj; }
                        bool has_nonedge = false;
                        for (int a = 0; a < n && !has_nonedge; ++a)
                            for (int b = a + 1; b < n; ++b)
                                if (!((adj[a] >> b) & 1) && !((adj[b] >> a) & 1)) has_nonedge = true;
                        if (has_nonedge && cur < min_w_nontourn) { min_w_nontourn = cur; best_nt_adj = adj; }
                    }
                }
            }
        }
        cout << "SA n=" << setw(2) << n << ": min_WLQK=" << min_w << " "; print_adj(n, best_w_adj);
        cout << " | min_WLQK(non-tourn)=" << min_w_nontourn << " "; print_adj(n, best_nt_adj);
        cout << " | min_CL1=" << min_cl1 << " "; print_adj(n, best_cl1_adj); cout << "\n";
    }
    return 0;
}
