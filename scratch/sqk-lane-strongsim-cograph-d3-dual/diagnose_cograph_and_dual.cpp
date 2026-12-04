#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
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
};

static uint32_t closed_out(const Digraph& D, uint32_t Q) {
    uint32_t c = Q, m = Q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; c |= D.out[u]; }
    return c;
}

static bool is_qk(const Digraph& D, uint32_t Q, uint32_t req_mask) {
    uint32_t c1 = closed_out(D, Q);
    uint32_t c2 = c1, m = c1 & ~Q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; c2 |= D.out[u]; }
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
};

static StrongSimResult solve_strongsim_lp(const Digraph& D, const vector<uint32_t>& qks) {
    int n = D.n, m = (int)qks.size();
    StrongSimResult res; res.w.assign(n, 0.0); res.c.assign(n, 0.0);
    if (m == 0) { res.beta = 0.0; return res; }
    vector<uint32_t> cov(m);
    for (int j = 0; j < m; ++j) cov[j] = closed_out(D, qks[j]);
    int cols = 2 * n;
    vector<int> active;
    vector<char> in_active(m, 0);
    int init_k = min(m, max(2 * n + 4, 24));
    for (int j = 0; j < init_k; ++j) {
        int idx = (int)((long long)j * m / init_k);
        if (!in_active[idx]) { in_active[idx] = 1; active.push_back(idx); }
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
        const double EPS = 1e-11;
        for (int iter = 0; iter < 5000; ++iter) {
            int enter = -1;
            if (iter < 1000) {
                double best = -EPS;
                for (int k = 0; k < cols; ++k) if (T[rows][k] < best) { best = T[rows][k]; enter = k; }
            } else {
                int best_var = 1e9;
                for (int k = 0; k < cols; ++k) if (T[rows][k] < -EPS && N[k] < best_var) { best_var = N[k]; enter = k; }
            }
            if (enter == -1) break;
            int leave = -1; double best_ratio = 1e100;
            for (int r = 0; r < rows; ++r) {
                if (T[r][enter] > EPS) {
                    double ratio = T[r][cols] / T[r][enter];
                    if (ratio < best_ratio - 1e-13 || (fabs(ratio - best_ratio) <= 1e-13 && (leave == -1 || B[r] < B[leave]))) {
                        best_ratio = ratio; leave = r;
                    }
                }
            }
            if (leave == -1) break;
            double piv = T[leave][enter], inv = 1.0 / piv;
            for (int k = 0; k <= cols; ++k) if (k != enter) T[leave][k] *= inv;
            T[leave][enter] = inv;
            for (int r = 0; r <= rows; ++r) {
                if (r == leave) continue;
                double f = T[r][enter];
                if (fabs(f) < 1e-15) continue;
                for (int k = 0; k <= cols; ++k) if (k != enter) T[r][k] -= f * T[leave][k];
                T[r][enter] = -f * inv;
            }
            swap(B[leave], N[enter]);
        }
        fill(u.begin(), u.end(), 0.0);
        for (int r = 0; r < rows; ++r) if (B[r] < cols) u[B[r]] = max(0.0, T[r][cols]);
        obj = T[rows][cols];
        int best_j = -1; double max_lhs = 1.0 + 1e-7;
        for (int j = 0; j < m; ++j) {
            if (in_active[j]) continue;
            double lhs = 0.0; uint32_t qm = qks[j], cm = cov[j];
            for (int v = 0; v < n; ++v) {
                if ((cm >> v) & 1u) lhs += u[v];
                if (!((qm >> v) & 1u)) lhs += u[n + v];
            }
            if (lhs > max_lhs) { max_lhs = lhs; best_j = j; }
        }
        if (best_j == -1) break;
        in_active[best_j] = 1; active.push_back(best_j);
    }
    res.beta = (obj > 1e-12) ? (1.0 / obj) : 0.0;
    double su = accumulate(u.begin(), u.end(), 0.0);
    if (su > 1e-12) for (int v = 0; v < n; ++v) { res.w[v] = u[v] / su; res.c[v] = u[n + v] / su; }
    return res;
}

static void gen_cograph_rec(int l, int r, vector<uint32_t>& adj, mt19937& rng) {
    int sz = r - l;
    if (sz <= 1) return;
    int split = l + 1 + (int)(rng() % (sz - 1));
    if (rng() & 1u) {
        for (int u = l; u < split; ++u)
            for (int v = split; v < r; ++v) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
    }
    gen_cograph_rec(l, split, adj, rng);
    gen_cograph_rec(split, r, adj, rng);
}

static Digraph gen_random_sc_cograph(int n, bool allow_digons, mt19937& rng, int& split_out) {
    for (int tries = 0; tries < 200; ++tries) {
        vector<uint32_t> adj(n, 0);
        int split = 1 + (int)(rng() % (n - 1));
        for (int u = 0; u < split; ++u)
            for (int v = split; v < n; ++v) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
        gen_cograph_rec(0, split, adj, rng);
        gen_cograph_rec(split, n, adj, rng);
        Digraph D(n);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((adj[u] >> v) & 1u) {
                    int r = rng() % (allow_digons ? 5 : 2);
                    if (r == 0 || r == 2) D.add_arc(u, v);
                    else if (r == 1 || r == 3) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
        if (D.is_strongly_connected()) { split_out = split; return D; }
    }
    return Digraph(0);
}

int main() {
    mt19937 rng(424242);

    cout << "=== TEST 1: Minimal SC Cograph where Q(C) cap (Q(D1) U Q(D2)) fails ===\n";
    int printed = 0;
    for (int n = 4; n <= 8 && printed < 3; ++n) {
        for (int t = 0; t < 2000 && printed < 3; ++t) {
            int split = 0;
            Digraph C = gen_random_sc_cograph(n, false, rng, split);
            if (C.n == 0) continue;
            uint32_t full = (1u << n) - 1u, m1 = (1u << split) - 1u, m2 = full ^ m1;
            auto qks = enumerate_qks(C, full, full);
            Digraph D1(n), D2(n);
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (C.has_arc(u, v)) {
                        if (u < split && v < split) D1.add_arc(u, v);
                        if (u >= split && v >= split) D2.add_arc(u, v);
                    }
            vector<uint32_t> qr;
            for (uint32_t q : qks) {
                if ((q & m2) == 0) { if (is_qk(D1, q, m1)) qr.push_back(q); }
                else { if (is_qk(D2, q, m2)) qr.push_back(q); }
            }
            auto res_r = solve_strongsim_lp(C, qr);
            if (res_r.beta < 0.5 - 1e-6) {
                auto res = solve_strongsim_lp(C, qks);
                cout << "Found n=" << n << " split=" << split << " |Q(C)|=" << qks.size()
                     << " |Q_rest|=" << qr.size() << " beta(C)=" << res.beta << " beta_rest=" << res_r.beta << "\n";
                cout << "  V1={0.." << split - 1 << "} V2={" << split << ".." << n - 1 << "}\n";
                cout << "  Arcs: ";
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v) if (C.has_arc(u, v)) cout << u << "->" << v << " ";
                cout << "\n  Q(C): ";
                for (uint32_t q : qks) {
                    cout << "{";
                    for (int v = 0; v < n; ++v) if ((q >> v) & 1u) cout << v << ",";
                    cout << "} ";
                }
                cout << "\n  Q_rest: ";
                for (uint32_t q : qr) {
                    cout << "{";
                    for (int v = 0; v < n; ++v) if ((q >> v) & 1u) cout << v << ",";
                    cout << "} ";
                }
                cout << "\n";
                printed++;
            }
        }
    }

    cout << "\n=== TEST 2: Disjoint QK pair & (Q*, Q2) on SC Cographs (n=4..10) ===\n";
    int cog_n = 0, cog_no_disj = 0, cog_q2_fail = 0, cog_2disj_cover_fail = 0;
    for (int n = 4; n <= 10; ++n) {
        for (int t = 0; t < 400; ++t) {
            int split = 0;
            Digraph C = gen_random_sc_cograph(n, t % 2 == 1, rng, split);
            if (C.n == 0) continue;
            uint32_t full = (1u << n) - 1u;
            auto qks = enumerate_qks(C, full, full);
            auto res = solve_strongsim_lp(C, qks);
            cog_n++;
            bool has_2cover = false;
            vector<uint32_t> cov(qks.size());
            for (size_t i = 0; i < qks.size(); ++i) cov[i] = closed_out(C, qks[i]);
            for (size_t i = 0; i < qks.size() && !has_2cover; ++i)
                for (size_t j = i + 1; j < qks.size(); ++j)
                    if ((qks[i] & qks[j]) == 0 && (cov[i] | cov[j]) == full) { has_2cover = true; break; }
            if (!has_2cover) cog_2disj_cover_fail++;

            const auto& w = res.w; const auto& c = res.c;
            double W = accumulate(w.begin(), w.end(), 0.0);
            double CC = accumulate(c.begin(), c.end(), 0.0);
            auto wcov = [&](size_t idx) {
                double s = 0; for (int v = 0; v < n; ++v) if ((cov[idx] >> v) & 1u) s += w[v]; return s;
            };
            auto psi = [&](size_t idx) {
                double wn = 0, cq = 0;
                for (int v = 0; v < n; ++v) {
                    if ((cov[idx] >> v) & 1u) wn += w[v];
                    if ((qks[idx] >> v) & 1u) cq += c[v];
                }
                return (2.0 * wn - W) + (CC - 2.0 * cq);
            };
            size_t best_i = 0; double bw = -1;
            for (size_t i = 0; i < qks.size(); ++i) {
                double wn = wcov(i);
                if (wn > bw) { bw = wn; best_i = i; }
            }
            int best_j = -1; double bw2 = -1;
            for (size_t j = 0; j < qks.size(); ++j) {
                if ((qks[j] & qks[best_i]) == 0) {
                    double wn = wcov(j);
                    if (wn > bw2) { bw2 = wn; best_j = (int)j; }
                }
            }
            if (best_j == -1) cog_no_disj++;
            else if (max(psi(best_i), psi(best_j)) < -1e-6) cog_q2_fail++;
        }
    }
    cout << "Tested SC cographs: " << cog_n
         << " | no 2-Disj-QK N+-Cover: " << cog_2disj_cover_fail
         << " | no disjoint Q2 from Q*: " << cog_no_disj
         << " | (Q*, Q2_maxw) fails: " << cog_q2_fail << "\n";

    cout << "\n=== TEST 3: Deep SA on SC Delta^-<=3 (n=5..11, ori & digons) ===\n";
    int sa_evals = 0, sa_fails = 0;
    double sa_min_beta = 1.0;
    Digraph sa_best_D;
    StrongSimResult sa_best_res;
    for (int n = 5; n <= 11; ++n) {
        for (int restart = 0; restart < 12; ++restart) {
            bool dig = (restart % 3 == 0);
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            for (int v = 0; v < n; ++v) {
                for (int k = 0; k < 2; ++k) {
                    int u = rng() % n;
                    if (u != v && !D.has_arc(u, v) && (dig || !D.has_arc(v, u))) D.add_arc(u, v);
                }
            }
            uint32_t full = (1u << n) - 1u;
            auto qks = enumerate_qks(D, full, full, 4000);
            double cur_beta = solve_strongsim_lp(D, qks).beta;
            sa_evals++;
            for (int step = 0; step < 120; ++step) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (D2.has_arc(u, v)) {
                    D2.del_arc(u, v);
                } else {
                    if (__builtin_popcount(D2.in[v]) >= 3) continue;
                    if (!dig && D2.has_arc(v, u)) {
                        D2.del_arc(v, u);
                        D2.add_arc(u, v);
                    } else {
                        D2.add_arc(u, v);
                    }
                }
                if (!D2.is_strongly_connected()) continue;
                auto q2 = enumerate_qks(D2, full, full, 4000);
                if ((int)q2.size() >= 4000) continue;
                auto r2 = solve_strongsim_lp(D2, q2);
                sa_evals++;
                if (r2.beta < sa_min_beta) {
                    sa_min_beta = r2.beta;
                    sa_best_D = D2;
                    sa_best_res = r2;
                }
                if (r2.beta < 0.5 - 1e-6) sa_fails++;
                double temp = 0.02 * (1.0 - (double)step / 120.0) + 0.001;
                if (r2.beta <= cur_beta || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_beta - r2.beta) / temp)) {
                    D = D2; cur_beta = r2.beta;
                }
            }
        }
    }
    cout << "SA SC Delta^-<=3 evals: " << sa_evals << " | fails: " << sa_fails
         << " | min beta=" << fixed << setprecision(6) << sa_min_beta << " (n=" << sa_best_D.n << ")\n";
    return 0;
}
