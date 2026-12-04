#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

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
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_strongly_connected() const {
        if (n <= 1) return true;
        auto bfs = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u, q = 1u;
            while (q) {
                int u = __builtin_ctz(q);
                q &= q - 1;
                uint32_t nxt = adj[u] & ~vis;
                vis |= nxt;
                q |= nxt;
            }
            return vis == ((1u << n) - 1u);
        };
        return bfs(out) && bfs(in);
    }
    int max_in_deg() const {
        int m = 0;
        for (int i = 0; i < n; ++i) m = max(m, __builtin_popcount(in[i]));
        return m;
    }
    int max_out_deg() const {
        int m = 0;
        for (int i = 0; i < n; ++i) m = max(m, __builtin_popcount(out[i]));
        return m;
    }
};

static uint32_t closed_out(const Digraph& D, uint32_t Q) {
    uint32_t c = Q;
    uint32_t m = Q;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        c |= D.out[u];
    }
    return c;
}

static bool is_qk(const Digraph& D, uint32_t Q, uint32_t req_mask) {
    uint32_t c1 = closed_out(D, Q);
    uint32_t c2 = c1;
    uint32_t m = c1 & ~Q;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        c2 |= D.out[u];
    }
    return (c2 & req_mask) == req_mask;
}

static vector<uint32_t> enumerate_qks(const Digraph& D, uint32_t allowed_mask, uint32_t req_mask, int limit = 8000) {
    int n = D.n;
    vector<uint32_t> confl(n, 0);
    for (int i = 0; i < n; ++i) confl[i] = D.out[i] | D.in[i] | (1u << i);
    vector<uint32_t> res;
    auto dfs = [&](auto&& self, uint32_t cur_q, uint32_t avail) -> void {
        if ((int)res.size() >= limit) return;
        if (avail == 0) {
            if (is_qk(D, cur_q, req_mask)) res.push_back(cur_q);
            return;
        }
        int v = __builtin_ctz(avail);
        uint32_t rest = avail & ~(1u << v);
        self(self, cur_q | (1u << v), rest & ~confl[v]);
        self(self, cur_q, rest);
    };
    dfs(dfs, 0u, allowed_mask);
    return res;
}

struct StrongSimResult {
    double beta;
    vector<double> w, c;
    int num_qks;
};

static StrongSimResult solve_strongsim_lp(const Digraph& D, const vector<uint32_t>& qks) {
    int n = D.n;
    int m = (int)qks.size();
    StrongSimResult res;
    res.num_qks = m;
    res.w.assign(n, 0.0);
    res.c.assign(n, 0.0);
    if (m == 0) {
        res.beta = 0.0;
        return res;
    }
    vector<uint32_t> cov(m);
    for (int j = 0; j < m; ++j) cov[j] = closed_out(D, qks[j]);

    int cols = 2 * n;
    vector<int> active;
    vector<char> in_active(m, 0);
    int init_k = min(m, max(2 * n + 4, 24));
    for (int j = 0; j < init_k; ++j) {
        int idx = (int)((long long)j * m / init_k);
        if (!in_active[idx]) {
            in_active[idx] = 1;
            active.push_back(idx);
        }
    }

    vector<double> u(cols, 0.0);
    double obj = 0.0;

    for (int outer = 0; outer < 200; ++outer) {
        int rows = (int)active.size();
        vector<int> B(rows), N(cols);
        for (int k = 0; k < cols; ++k) N[k] = k;
        for (int r = 0; r < rows; ++r) B[r] = cols + r;

        vector<vector<double>> T(rows + 1, vector<double>(cols + 1, 0.0));
        for (int r = 0; r < rows; ++r) {
            int j = active[r];
            uint32_t qm = qks[j], cm = cov[j];
            for (int v = 0; v < n; ++v) {
                T[r][v] = ((cm >> v) & 1u) ? 1.0 : 0.0;
                T[r][n + v] = ((qm >> v) & 1u) ? 0.0 : 1.0;
            }
            T[r][cols] = 1.0;
        }
        for (int k = 0; k < cols; ++k) T[rows][k] = -1.0;
        T[rows][cols] = 0.0;

        const double EPS = 1e-11;
        for (int iter = 0; iter < 5000; ++iter) {
            int enter = -1;
            if (iter < 1000) {
                double best = -EPS;
                for (int k = 0; k < cols; ++k) {
                    if (T[rows][k] < best) { best = T[rows][k]; enter = k; }
                }
            } else {
                int best_var = 1e9;
                for (int k = 0; k < cols; ++k) {
                    if (T[rows][k] < -EPS && N[k] < best_var) { best_var = N[k]; enter = k; }
                }
            }
            if (enter == -1) break;

            int leave = -1;
            double best_ratio = 1e100;
            for (int r = 0; r < rows; ++r) {
                if (T[r][enter] > EPS) {
                    double ratio = T[r][cols] / T[r][enter];
                    if (ratio < best_ratio - 1e-13 ||
                        (fabs(ratio - best_ratio) <= 1e-13 && (leave == -1 || B[r] < B[leave]))) {
                        best_ratio = ratio;
                        leave = r;
                    }
                }
            }
            if (leave == -1) break;

            double piv = T[leave][enter];
            double inv = 1.0 / piv;
            for (int k = 0; k <= cols; ++k) {
                if (k != enter) T[leave][k] *= inv;
            }
            T[leave][enter] = inv;
            for (int r = 0; r <= rows; ++r) {
                if (r == leave) continue;
                double f = T[r][enter];
                if (fabs(f) < 1e-15) continue;
                for (int k = 0; k <= cols; ++k) {
                    if (k != enter) T[r][k] -= f * T[leave][k];
                }
                T[r][enter] = -f * inv;
            }
            swap(B[leave], N[enter]);
        }

        fill(u.begin(), u.end(), 0.0);
        for (int r = 0; r < rows; ++r) {
            if (B[r] < cols) u[B[r]] = max(0.0, T[r][cols]);
        }
        obj = T[rows][cols];

        int best_j = -1;
        double max_lhs = 1.0 + 1e-7;
        for (int j = 0; j < m; ++j) {
            if (in_active[j]) continue;
            double lhs = 0.0;
            uint32_t qm = qks[j], cm = cov[j];
            for (int v = 0; v < n; ++v) {
                if ((cm >> v) & 1u) lhs += u[v];
                if (!((qm >> v) & 1u)) lhs += u[n + v];
            }
            if (lhs > max_lhs) {
                max_lhs = lhs;
                best_j = j;
            }
        }
        if (best_j == -1) break;
        in_active[best_j] = 1;
        active.push_back(best_j);
    }

    res.beta = (obj > 1e-12) ? (1.0 / obj) : 0.0;
    double sum_u = accumulate(u.begin(), u.end(), 0.0);
    if (sum_u > 1e-12) {
        for (int v = 0; v < n; ++v) {
            res.w[v] = u[v] / sum_u;
            res.c[v] = u[n + v] / sum_u;
        }
    }
    return res;
}

static void gen_cograph_rec(int l, int r, int force_join, vector<uint32_t>& adj, mt19937& rng) {
    int sz = r - l;
    if (sz <= 1) return;
    int split = l + 1 + (int)(rng() % (sz - 1));
    bool is_join = (force_join == 1) ? true : ((force_join == 0) ? false : ((rng() & 1u) != 0));
    if (is_join) {
        for (int u = l; u < split; ++u)
            for (int v = split; v < r; ++v) {
                adj[u] |= (1u << v);
                adj[v] |= (1u << u);
            }
    }
    gen_cograph_rec(l, split, -1, adj, rng);
    gen_cograph_rec(split, r, -1, adj, rng);
}

static Digraph gen_random_sc_cograph(int n, bool allow_digons, mt19937& rng, int& split_out) {
    for (int tries = 0; tries < 200; ++tries) {
        vector<uint32_t> adj(n, 0);
        int split = 1 + (int)(rng() % (n - 1));
        for (int u = 0; u < split; ++u)
            for (int v = split; v < n; ++v) {
                adj[u] |= (1u << v);
                adj[v] |= (1u << u);
            }
        gen_cograph_rec(0, split, -1, adj, rng);
        gen_cograph_rec(split, n, -1, adj, rng);

        Digraph D(n);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if ((adj[u] >> v) & 1u) {
                    int r = rng() % (allow_digons ? 5 : 2);
                    if (r == 0 || r == 2) D.add_arc(u, v);
                    else if (r == 1 || r == 3) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
            }
        }
        if (D.is_strongly_connected()) {
            split_out = split;
            return D;
        }
    }
    split_out = 1;
    return Digraph(0);
}

static Digraph gen_random_sc_delta_in(int n, int max_din, bool allow_digons, mt19937& rng) {
    for (int tries = 0; tries < 500; ++tries) {
        Digraph D(n);
        vector<int> p(n);
        iota(p.begin(), p.end(), 0);
        shuffle(p.begin(), p.end(), rng);
        for (int i = 0; i < n; ++i) D.add_arc(p[i], p[(i + 1) % n]);
        for (int v = 0; v < n; ++v) {
            int target_d = 1 + (int)(rng() % max_din);
            int attempts = 0;
            while (__builtin_popcount(D.in[v]) < target_d && attempts++ < 20) {
                int u = rng() % n;
                if (u == v || D.has_arc(u, v)) continue;
                if (!allow_digons && D.has_arc(v, u)) continue;
                D.add_arc(u, v);
            }
        }
        if (D.is_strongly_connected() && D.max_in_deg() <= max_din) return D;
    }
    return Digraph(0);
}

static Digraph gen_random_sc_general(int n, bool allow_digons, mt19937& rng) {
    for (int tries = 0; tries < 200; ++tries) {
        Digraph D(n);
        int p_pct = 20 + (rng() % 55);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if ((int)(rng() % 100) < p_pct) {
                    int r = rng() % (allow_digons ? 5 : 2);
                    if (r == 0 || r == 2) D.add_arc(u, v);
                    else if (r == 1 || r == 3) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
            }
        }
        if (D.is_strongly_connected()) return D;
    }
    return Digraph(0);
}

int main() {
    mt19937 rng(20261204);

    cout << "=== EXPERIMENT 1: Strongly Connected Cographs (n=4..11) ===\n";
    int cog_tested = 0, cog_fail = 0, cog_restrict_fail = 0;
    double cog_min_beta = 1.0, cog_restrict_min = 1.0;
    for (int n = 4; n <= 11; ++n) {
        for (int t = 0; t < 400; ++t) {
            bool dig = (t % 2 == 1);
            int split = 0;
            Digraph C = gen_random_sc_cograph(n, dig, rng, split);
            if (C.n == 0) continue;
            uint32_t full = (1u << n) - 1u;
            uint32_t m1 = (1u << split) - 1u;
            uint32_t m2 = full ^ m1;
            auto qks = enumerate_qks(C, full, full);
            auto res = solve_strongsim_lp(C, qks);
            cog_tested++;
            if (res.beta < cog_min_beta) cog_min_beta = res.beta;
            if (res.beta < 0.5 - 1e-6) cog_fail++;

            vector<uint32_t> qks_rest;
            Digraph D1(n), D2(n);
            for (int u = 0; u < n; ++u) {
                for (int v = 0; v < n; ++v) {
                    if (C.has_arc(u, v)) {
                        if (u < split && v < split) D1.add_arc(u, v);
                        if (u >= split && v >= split) D2.add_arc(u, v);
                    }
                }
            }
            for (uint32_t q : qks) {
                if ((q & m2) == 0) {
                    if (is_qk(D1, q, m1)) qks_rest.push_back(q);
                } else {
                    if (is_qk(D2, q, m2)) qks_rest.push_back(q);
                }
            }
            auto res_r = solve_strongsim_lp(C, qks_rest);
            if (res_r.beta < cog_restrict_min) cog_restrict_min = res_r.beta;
            if (res_r.beta < 0.5 - 1e-6) cog_restrict_fail++;
        }
    }
    cout << "Tested SC cographs: " << cog_tested
         << " | StrongSim fails: " << cog_fail << " (min beta=" << fixed << setprecision(6) << cog_min_beta << ")"
         << " | Restricted (Q(D1)UQ(D2)) fails: " << cog_restrict_fail << " (min=" << cog_restrict_min << ")\n\n";

    cout << "=== EXPERIMENT 2: Strongly Connected Delta^- <= 3 (n=4..12) ===\n";
    int d3_tested = 0, d3_fail = 0;
    double d3_min_beta = 1.0;
    Digraph d3_best_D;
    StrongSimResult d3_best_res;
    for (int n = 4; n <= 12; ++n) {
        int trials = (n <= 10) ? 500 : 250;
        for (int t = 0; t < trials; ++t) {
            bool dig = (t % 3 == 0);
            Digraph D = gen_random_sc_delta_in(n, 3, dig, rng);
            if (D.n == 0) continue;
            uint32_t full = (1u << n) - 1u;
            auto qks = enumerate_qks(D, full, full);
            if ((int)qks.size() >= 8000) continue;
            auto res = solve_strongsim_lp(D, qks);
            d3_tested++;
            if (res.beta < d3_min_beta) {
                d3_min_beta = res.beta;
                d3_best_D = D;
                d3_best_res = res;
            }
            if (res.beta < 0.5 - 1e-6) d3_fail++;
        }
    }
    cout << "Tested SC Delta^-<=3: " << d3_tested
         << " | StrongSim fails: " << d3_fail
         << " | min beta=" << d3_min_beta << " (n=" << d3_best_D.n << ", |Q|=" << d3_best_res.num_qks << ")\n\n";

    cout << "=== EXPERIMENT 3: (Q*, Q2) Constructive Dual Witness on General SC Cores (n=4..10) ===\n";
    int g_tested = 0, no_disj = 0, maxw_disj_fail = 0, any_disj_fail = 0, qstar_wlqk_fail = 0;
    double worst_maxw_disj = 1e9, worst_any_disj = 1e9;
    Digraph worst_D;
    vector<double> worst_w, worst_c;

    for (int n = 4; n <= 10; ++n) {
        int trials = (n <= 8) ? 400 : 200;
        for (int t = 0; t < trials; ++t) {
            bool dig = (t % 2 == 1);
            Digraph D = gen_random_sc_general(n, dig, rng);
            if (D.n == 0) continue;
            uint32_t full = (1u << n) - 1u;
            auto qks = enumerate_qks(D, full, full);
            if (qks.empty() || (int)qks.size() >= 8000) continue;
            auto res = solve_strongsim_lp(D, qks);
            for (int mode = 0; mode < 4; ++mode) {
                vector<double> w(n), c(n);
                if (mode == 0) {
                    w = res.w; c = res.c;
                } else {
                    double sw = 0, sc = 0;
                    for (int v = 0; v < n; ++v) {
                        w[v] = (rng() % 100) / 100.0;
                        c[v] = (rng() % 100) / 100.0;
                        sw += w[v]; sc += c[v];
                    }
                    double tot = sw + sc;
                    if (tot < 1e-9) continue;
                    for (int v = 0; v < n; ++v) { w[v] /= tot; c[v] /= tot; }
                }
                double W = accumulate(w.begin(), w.end(), 0.0);
                double C = accumulate(c.begin(), c.end(), 0.0);
                auto psi = [&](uint32_t q) {
                    uint32_t cov = closed_out(D, q);
                    double wn = 0, cq = 0;
                    for (int v = 0; v < n; ++v) {
                        if ((cov >> v) & 1u) wn += w[v];
                        if ((q >> v) & 1u) cq += c[v];
                    }
                    return (2.0 * wn - W) + (C - 2.0 * cq);
                };
                auto wcov = [&](uint32_t q) {
                    uint32_t cov = closed_out(D, q);
                    double wn = 0;
                    for (int v = 0; v < n; ++v) if ((cov >> v) & 1u) wn += w[v];
                    return wn;
                };

                uint32_t qstar = qks[0];
                double best_w = -1.0, best_c = 1e9;
                for (uint32_t q : qks) {
                    double wn = wcov(q);
                    double cq = 0;
                    for (int v = 0; v < n; ++v) if ((q >> v) & 1u) cq += c[v];
                    if (wn > best_w + 1e-11 || (fabs(wn - best_w) <= 1e-11 && cq < best_c)) {
                        best_w = wn; best_c = cq; qstar = q;
                    }
                }
                g_tested++;
                if (2.0 * best_w - W < -1e-6) qstar_wlqk_fail++;

                double p_star = psi(qstar);
                bool has_disj = false;
                uint32_t q2_maxw = 0;
                double best_w2 = -1.0;
                double best_psi2 = -1e9;
                for (uint32_t q : qks) {
                    if ((q & qstar) == 0) {
                        has_disj = true;
                        double wn = wcov(q);
                        if (wn > best_w2) { best_w2 = wn; q2_maxw = q; }
                        best_psi2 = max(best_psi2, psi(q));
                    }
                }
                if (!has_disj) {
                    no_disj++;
                    continue;
                }
                double m_maxw = max(p_star, psi(q2_maxw));
                double m_any = max(p_star, best_psi2);
                if (m_maxw < worst_maxw_disj) worst_maxw_disj = m_maxw;
                if (m_any < worst_any_disj) {
                    worst_any_disj = m_any;
                    worst_D = D; worst_w = w; worst_c = c;
                }
                if (m_maxw < -1e-6) maxw_disj_fail++;
                if (m_any < -1e-6) any_disj_fail++;
            }
        }
    }
    cout << "Tested (D, w, c) triples: " << g_tested
         << " | Q* WLQK fails: " << qstar_wlqk_fail
         << " | no disjoint Q2: " << no_disj
         << " | (Q*, Q2_maxw) fails: " << maxw_disj_fail << " (worst=" << worst_maxw_disj << ")"
         << " | (Q*, best_disj_Q2) fails: " << any_disj_fail << " (worst=" << worst_any_disj << ")\n";
    return 0;
}
