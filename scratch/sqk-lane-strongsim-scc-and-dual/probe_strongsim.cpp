#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out;
    vector<uint32_t> in;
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
        for (int i = 0; i < n; ++i)
            if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; ++i)
            if (out[i] == 0) return false;
        return true;
    }
    bool is_strongly_connected() const {
        if (n <= 1) return true;
        auto bfs = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u;
            uint32_t q = 1u;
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

static vector<uint32_t> enumerate_qks(const Digraph& D, uint32_t allowed_mask, uint32_t req_mask, int limit = 6000) {
    int n = D.n;
    vector<uint32_t> res;
    vector<uint32_t> confl(n, 0);
    for (int i = 0; i < n; ++i) confl[i] = D.out[i] | D.in[i] | (1u << i);
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t avail) -> void {
        if ((int)res.size() >= limit) return;
        if (avail == 0) {
            uint32_t n1 = cur;
            uint32_t tmp = cur;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n1 |= D.out[u]; }
            uint32_t n2 = n1;
            tmp = n1 & allowed_mask;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= (D.out[u] & allowed_mask); }
            if ((n2 & req_mask) == req_mask) res.push_back(cur);
            return;
        }
        int u = __builtin_ctz(avail);
        uint32_t rest = avail & ~(1u << u);
        self(self, u + 1, cur | (1u << u), rest & ~confl[u]);
        self(self, u + 1, cur, rest);
    };
    dfs(dfs, 0, 0u, allowed_mask);
    return res;
}

struct LPResult {
    double beta;
    vector<double> dual_y;
    vector<pair<int, double>> primal_x;
    bool ok;
};

static LPResult solve_game_lp(const vector<vector<double>>& rows) {
    int m = (int)rows.size();
    int k = m > 0 ? (int)rows[0].size() : 0;
    LPResult res;
    res.ok = false;
    res.beta = -1e9;
    if (m == 0 || k == 0) return res;

    int ncols = k + m;
    vector<vector<double>> T(m + 1, vector<double>(ncols + 1, 0.0));
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < k; ++j) T[i][j] = -(rows[i][j] + 1.0);
        T[i][k + i] = 1.0;
        T[i][ncols] = -1.0;
        basis[i] = k + i;
    }
    for (int j = 0; j < k; ++j) T[m][j] = 1.0;

    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; ++iter) {
        int leave = -1;
        double min_rhs = -1e-9;
        for (int i = 0; i < m; ++i) {
            if (T[i][ncols] < min_rhs) {
                min_rhs = T[i][ncols];
                leave = i;
            }
        }
        if (leave == -1) {
            res.ok = true;
            break;
        }
        int enter = -1;
        double best_ratio = 1e300;
        for (int j = 0; j < ncols; ++j) {
            if (T[leave][j] < -EPS) {
                double ratio = -T[m][j] / T[leave][j];
                if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && j < enter)) {
                    best_ratio = ratio;
                    enter = j;
                }
            }
        }
        if (enter == -1) return res;
        double piv = T[leave][enter];
        double inv_piv = 1.0 / piv;
        for (int j = 0; j <= ncols; ++j) T[leave][j] *= inv_piv;
        T[leave][enter] = 1.0;
        for (int i = 0; i <= m; ++i) {
            if (i == leave) continue;
            double factor = T[i][enter];
            if (fabs(factor) < 1e-15) continue;
            for (int j = 0; j <= ncols; ++j) T[i][j] -= factor * T[leave][j];
            T[i][enter] = 0.0;
        }
        basis[leave] = enter;
    }
    if (!res.ok) return res;

    double obj = -T[m][ncols];
    if (obj <= 1e-12) { res.ok = false; return res; }
    res.beta = 1.0 / obj - 1.0;
    res.dual_y.assign(m, 0.0);
    double sum_z = 0.0;
    for (int i = 0; i < m; ++i) {
        double zi = max(0.0, T[m][k + i]);
        res.dual_y[i] = zi;
        sum_z += zi;
    }
    if (sum_z > 1e-12) {
        for (int i = 0; i < m; ++i) res.dual_y[i] /= sum_z;
    }
    for (int i = 0; i < m; ++i) {
        if (basis[i] < k && T[i][ncols] > 1e-10) {
            res.primal_x.push_back({basis[i], T[i][ncols] / obj});
        }
    }
    return res;
}

static LPResult eval_strongsim(const Digraph& D, uint32_t allowed_mask, uint32_t req_mask) {
    vector<uint32_t> qks = enumerate_qks(D, allowed_mask, req_mask);
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((allowed_mask >> i) & 1u) verts.push_back(i);
    int nv = (int)verts.size();
    int k = (int)qks.size();
    if (k == 0 || nv == 0) return LPResult{-1e9, {}, {}, false};
    vector<vector<double>> A(2 * nv, vector<double>(k, 0.0));
    for (int j = 0; j < k; ++j) {
        uint32_t Q = qks[j];
        uint32_t np = Q;
        uint32_t tmp = Q;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; np |= (D.out[u] & allowed_mask); }
        for (int idx = 0; idx < nv; ++idx) {
            int v = verts[idx];
            A[idx][j] = ((np >> v) & 1u) ? 1.0 : 0.0;
            A[nv + idx][j] = ((Q >> v) & 1u) ? 0.0 : 1.0;
        }
    }
    return solve_game_lp(A);
}

static LPResult eval_halfself_semicomplete(const Digraph& D) {
    int n = D.n;
    vector<int> kings;
    uint32_t all = (1u << n) - 1u;
    for (int u = 0; u < n; ++u) {
        uint32_t n1 = (1u << u) | D.out[u];
        uint32_t n2 = n1;
        uint32_t tmp = n1;
        while (tmp) { int x = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= D.out[x]; }
        if (n2 == all) kings.push_back(u);
    }
    int k = (int)kings.size();
    vector<vector<double>> A(2 * n, vector<double>(k, 0.0));
    for (int j = 0; j < k; ++j) {
        int u = kings[j];
        for (int v = 0; v < n; ++v) {
            if (v == u) {
                A[v][j] = 0.5;
                A[n + v][j] = 0.0;
            } else {
                A[v][j] = D.has_arc(u, v) ? 1.0 : 0.0;
                A[n + v][j] = 1.0;
            }
        }
    }
    return solve_game_lp(A);
}

static Digraph gen_3acyclic_sc(int n, bool allow_digons, mt19937& rng) {
    for (int attempt = 0; attempt < 200; ++attempt) {
        Digraph D(n);
        vector<int> part(n);
        for (int i = 0; i < n; ++i) part[i] = i % 3;
        uniform_real_distribution<double> U(0.0, 1.0);
        double p = 0.25 + 0.45 * U(rng);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (part[i] == part[j]) {
                    if (U(rng) < p) D.add_arc(i, j);
                } else {
                    if (allow_digons) {
                        if (U(rng) < p) D.add_arc(i, j);
                        if (U(rng) < p) D.add_arc(j, i);
                    } else {
                        if (U(rng) < p) {
                            if (U(rng) < 0.5) D.add_arc(i, j);
                            else D.add_arc(j, i);
                        }
                    }
                }
            }
        }
        if (D.is_strongly_connected()) return D;
    }
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    return D;
}

static Digraph gen_cograph_sc(int n, bool allow_digons, mt19937& rng) {
    for (int attempt = 0; attempt < 200; ++attempt) {
        vector<vector<int>> adj(n, vector<int>(n, 0));
        auto build = [&](auto&& self, const vector<int>& verts, int force_op) -> void {
            if ((int)verts.size() <= 1) return;
            int op = (force_op >= 0) ? force_op : (rng() % 2);
            int split = 1 + (rng() % ((int)verts.size() - 1));
            vector<int> L(verts.begin(), verts.begin() + split);
            vector<int> R(verts.begin() + split, verts.end());
            if (op == 1) {
                for (int u : L) for (int v : R) adj[u][v] = adj[v][u] = 1;
            }
            self(self, L, -1);
            self(self, R, -1);
        };
        vector<int> all(n);
        iota(all.begin(), all.end(), 0);
        build(build, all, 1);
        Digraph D(n);
        uniform_real_distribution<double> U(0.0, 1.0);
        double pd = allow_digons ? 0.25 : 0.0;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (!adj[i][j]) continue;
                if (U(rng) < pd) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (rng() % 2) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
        if (D.is_strongly_connected()) return D;
    }
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    return D;
}

static Digraph gen_delta3_sc(int n, bool cap_in, bool allow_digons, mt19937& rng) {
    for (int attempt = 0; attempt < 300; ++attempt) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        int extra = rng() % (2 * n + 1);
        for (int e = 0; e < extra; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.has_arc(u, v)) continue;
            if (!allow_digons && D.has_arc(v, u)) continue;
            if (cap_in && __builtin_popcount(D.in[v]) >= 3) continue;
            if (!cap_in && __builtin_popcount(D.out[u]) >= 3) continue;
            D.add_arc(u, v);
        }
        if (D.is_strongly_connected()) return D;
    }
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    return D;
}

int main() {
    mt19937 rng(20261204);

    // 1. Half-Self Semicomplete Theorem
    {
        int cnt = 0, fails = 0;
        double min_b = 1e9;
        for (int n = 2; n <= 10; ++n) {
            for (int t = 0; t < 250; ++t) {
                Digraph D(n);
                bool dig = (t % 2 == 1);
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        if (dig && (rng() % 4 == 0)) { D.add_arc(i, j); D.add_arc(j, i); }
                        else if (rng() % 2) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
                }
                if (!D.is_source_free()) continue;
                auto r = eval_halfself_semicomplete(D);
                assert(r.ok);
                cnt++;
                min_b = min(min_b, r.beta);
                if (r.beta < 0.5 - 1e-7) fails++;
            }
        }
        printf("[1. Half-Self Semicomplete] tested=%d fails=%d min_beta=%.6f\n", cnt, fails, min_b);
    }

    // 2. Forced-Seed StrongSim(C, A_1)
    {
        int cnt = 0, fails = 0;
        double min_b = 1e9;
        for (int n = 4; n <= 10; ++n) {
            for (int t = 0; t < 300; ++t) {
                Digraph C = gen_3acyclic_sc(n, t % 2 == 1, rng);
                uint32_t all = (1u << n) - 1u;
                uint32_t A1 = 0;
                while (A1 == 0 || A1 == all) A1 = rng() & all;
                uint32_t Hmask = all & ~A1;
                uint32_t npA1 = 0;
                uint32_t tmp = A1;
                while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; npA1 |= C.out[u]; }
                uint32_t req = Hmask & ~npA1;
                auto r = eval_strongsim(C, Hmask, req);
                if (!r.ok) continue;
                cnt++;
                min_b = min(min_b, r.beta);
                if (r.beta < 0.5 - 1e-7) fails++;
            }
        }
        printf("[2. Forced-Seed StrongSim(C,A1)] tested=%d fails=%d min_beta=%.6f\n", cnt, fails, min_b);
    }

    // 3. 3-Acyclic StrongSim(D) + SA
    {
        int cnt = 0, fails = 0;
        double min_b = 1e9;
        Digraph worst;
        for (int n = 5; n <= 11; ++n) {
            int trials = (n <= 9) ? 400 : 120;
            for (int t = 0; t < trials; ++t) {
                Digraph D = gen_3acyclic_sc(n, t % 2 == 1, rng);
                uint32_t all = (1u << n) - 1u;
                auto r = eval_strongsim(D, all, all);
                if (!r.ok) continue;
                cnt++;
                if (r.beta < min_b) { min_b = r.beta; worst = D; }
                if (r.beta < 0.5 - 1e-7) fails++;
            }
        }
        for (int n = 7; n <= 10; ++n) {
            for (int restart = 0; restart < 15; ++restart) {
                bool allow_dig = (restart % 2 == 1);
                Digraph D = gen_3acyclic_sc(n, allow_dig, rng);
                uint32_t all = (1u << n) - 1u;
                double cur_b = eval_strongsim(D, all, all).beta;
                for (int step = 0; step < 150; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if ((u % 3) == (v % 3) && u > v) swap(u, v);
                    Digraph D2 = D;
                    if (D2.has_arc(u, v)) D2.del_arc(u, v);
                    else {
                        if (!allow_dig && D2.has_arc(v, u)) D2.del_arc(v, u);
                        D2.add_arc(u, v);
                    }
                    if (!D2.is_strongly_connected()) continue;
                    auto r2 = eval_strongsim(D2, all, all);
                    if (!r2.ok) continue;
                    cnt++;
                    if (r2.beta < min_b) { min_b = r2.beta; worst = D2; }
                    if (r2.beta < 0.5 - 1e-7) fails++;
                    double T = 0.03 * (1.0 - (double)step / 150.0) + 1e-4;
                    if (r2.beta <= cur_b || exp((cur_b - r2.beta) / T) > (double)rng() / rng.max()) {
                        D = D2;
                        cur_b = r2.beta;
                    }
                }
            }
        }
        printf("[3. 3-Acyclic StrongSim] evals=%d fails=%d min_beta=%.6f (worst n=%d)\n", cnt, fails, min_b, worst.n);
    }

    // 4. Delta^- <= 3 and Delta^+ <= 3 strongly connected cores
    {
        int cnt_in = 0, fails_in = 0, cnt_out = 0, fails_out = 0;
        double min_in = 1e9, min_out = 1e9;
        for (int n = 5; n <= 11; ++n) {
            int trials = (n <= 9) ? 300 : 100;
            for (int t = 0; t < trials; ++t) {
                uint32_t all = (1u << n) - 1u;
                Digraph D1 = gen_delta3_sc(n, true, t % 2 == 1, rng);
                auto r1 = eval_strongsim(D1, all, all);
                if (r1.ok) {
                    cnt_in++;
                    min_in = min(min_in, r1.beta);
                    if (r1.beta < 0.5 - 1e-7) fails_in++;
                }
                Digraph D2 = gen_delta3_sc(n, false, t % 2 == 1, rng);
                auto r2 = eval_strongsim(D2, all, all);
                if (r2.ok) {
                    cnt_out++;
                    min_out = min(min_out, r2.beta);
                    if (r2.beta < 0.5 - 1e-7) fails_out++;
                }
            }
        }
        printf("[4a. Delta^-<=3 SC StrongSim] evals=%d fails=%d min_beta=%.6f\n", cnt_in, fails_in, min_in);
        printf("[4b. Delta^+<=3 SC StrongSim] evals=%d fails=%d min_beta=%.6f\n", cnt_out, fails_out, min_out);
    }

    // 5. Oriented Cographs SC
    {
        int cnt = 0, fails = 0;
        double min_b = 1e9;
        for (int n = 4; n <= 10; ++n) {
            int trials = (n <= 8) ? 400 : 150;
            for (int t = 0; t < trials; ++t) {
                Digraph D = gen_cograph_sc(n, t % 2 == 1, rng);
                uint32_t all = (1u << n) - 1u;
                auto r = eval_strongsim(D, all, all);
                if (!r.ok) continue;
                cnt++;
                min_b = min(min_b, r.beta);
                if (r.beta < 0.5 - 1e-7) fails++;
            }
        }
        printf("[5. Oriented Cograph SC StrongSim] evals=%d fails=%d min_beta=%.6f\n", cnt, fails, min_b);
    }

    return 0;
}
