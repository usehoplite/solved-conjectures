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

static vector<uint32_t> enumerate_qks(const Digraph& D, uint32_t allowed_mask, uint32_t req_mask, int limit = 6000) {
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

static Digraph gen_random_sc_3acyclic(int n, bool allow_digons, mt19937& rng) {
    for (int tries = 0; tries < 300; ++tries) {
        Digraph D(n);
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = i % 3;
        int p_pct = 25 + (rng() % 55);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if ((int)(rng() % 100) >= p_pct) continue;
                if (col[u] == col[v]) {
                    D.add_arc(u, v);
                } else {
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
    mt19937 rng(99887766);

    cout << "=== TEST 1: Complete Multipartite Quotient S (Case 1 vs Case 2) ===\n";
    int mp_total = 0, mp_case1 = 0, mp_case2 = 0, mp_s_not_semi = 0, mp_outkernel_fail = 0;
    for (int t = 0; t < 3000; ++t) {
        int k = 2 + (rng() % 7);
        vector<int> part_of;
        vector<uint32_t> part_mask(k, 0);
        int n = 0;
        for (int i = 0; i < k; ++i) {
            int sz = 1 + (rng() % 3);
            if (n + sz > 18) sz = max(1, 18 - n);
            if (n >= 18) { k = i; break; }
            for (int j = 0; j < sz; ++j) {
                part_mask[i] |= (1u << n);
                part_of.push_back(i);
                n++;
            }
        }
        if (k < 2) continue;
        Digraph C(n);
        bool dig = (t % 2 == 1);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (part_of[u] != part_of[v]) {
                    int r = rng() % (dig ? 5 : 2);
                    if (r == 0 || r == 2) C.add_arc(u, v);
                    else if (r == 1 || r == 3) C.add_arc(v, u);
                    else { C.add_arc(u, v); C.add_arc(v, u); }
                }
        if (!C.is_source_free()) continue;
        mp_total++;
        Digraph S(k);
        for (int i = 0; i < k; ++i) {
            uint32_t out_i = 0;
            uint32_t m = part_mask[i];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; out_i |= C.out[u]; }
            for (int j = 0; j < k; ++j) {
                if (i != j && (out_i & part_mask[j]) == part_mask[j]) S.add_arc(i, j);
            }
        }
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j)
                if (!S.has_arc(i, j) && !S.has_arc(j, i)) mp_s_not_semi++;
        if (S.is_source_free()) {
            mp_case1++;
        } else {
            mp_case2++;
            int srcs = 0, s_idx = -1;
            for (int i = 0; i < k; ++i) if (S.in[i] == 0) { srcs++; s_idx = i; }
            uint32_t full = (1u << n) - 1u;
            if (srcs != 1 || closed_out(C, part_mask[s_idx]) != full) mp_outkernel_fail++;
        }
    }
    cout << "Tested source-free complete k-partite: " << mp_total
         << " | Case 1 (S sf): " << mp_case1 << " | Case 2 (unique source out-kernel): " << mp_case2
         << " | S not semi: " << mp_s_not_semi << " | out-kernel check fails: " << mp_outkernel_fail << "\n\n";

    cout << "=== TEST 2: 3-Acyclic SC Digraphs (n=5..11, ori & digons) ===\n";
    int a3_tested = 0, a3_fail = 0;
    double a3_min = 1.0;
    for (int n = 5; n <= 11; ++n) {
        int trials = (n <= 9) ? 400 : 150;
        for (int t = 0; t < trials; ++t) {
            Digraph D = gen_random_sc_3acyclic(n, t % 3 == 0, rng);
            if (D.n == 0) continue;
            uint32_t full = (1u << n) - 1u;
            auto qks = enumerate_qks(D, full, full, 5000);
            if ((int)qks.size() >= 5000) continue;
            auto r = solve_strongsim_lp(D, qks);
            a3_tested++;
            if (r.beta < a3_min) a3_min = r.beta;
            if (r.beta < 0.5 - 1e-6) a3_fail++;
        }
    }
    cout << "Tested SC 3-acyclic: " << a3_tested << " | fails: " << a3_fail
         << " | min beta=" << fixed << setprecision(6) << a3_min << "\n\n";

    cout << "=== TEST 3: P7 (Delta^- = Delta^+ = 3) & Local Variants ===\n";
    Digraph P7(7);
    for (int i = 0; i < 7; ++i) {
        P7.add_arc(i, (i + 1) % 7);
        P7.add_arc(i, (i + 2) % 7);
        P7.add_arc(i, (i + 4) % 7);
    }
    auto qp7 = enumerate_qks(P7, (1u << 7) - 1u, (1u << 7) - 1u);
    auto rp7 = solve_strongsim_lp(P7, qp7);
    cout << "P7: |Q|=" << qp7.size() << " beta_strong=" << rp7.beta << " (4/7=" << 4.0 / 7.0 << ")\n";

    double min_p7_del = 1.0;
    for (int u = 0; u < 7; ++u) {
        for (int v = 0; v < 7; ++v) {
            if (P7.has_arc(u, v)) {
                Digraph D = P7;
                D.del_arc(u, v);
                if (D.is_strongly_connected()) {
                    auto q = enumerate_qks(D, (1u << 7) - 1u, (1u << 7) - 1u);
                    auto r = solve_strongsim_lp(D, q);
                    min_p7_del = min(min_p7_del, r.beta);
                }
            }
        }
    }
    cout << "P7 minus 1 arc (all SC): min beta_strong=" << min_p7_del << "\n\n";

    cout << "=== TEST 4: Strongly Connected Delta^+ <= 3 (n=4..12) ===\n";
    int dp3_tested = 0, dp3_fail = 0;
    double dp3_min = 1.0;
    for (int n = 4; n <= 12; ++n) {
        int trials = (n <= 10) ? 400 : 200;
        for (int t = 0; t < trials; ++t) {
            bool dig = (t % 3 == 0);
            Digraph D(n);
            vector<int> p(n); iota(p.begin(), p.end(), 0); shuffle(p.begin(), p.end(), rng);
            for (int i = 0; i < n; ++i) D.add_arc(p[i], p[(i + 1) % n]);
            for (int u = 0; u < n; ++u) {
                int td = 1 + (rng() % 3);
                int att = 0;
                while (__builtin_popcount(D.out[u]) < td && att++ < 20) {
                    int v = rng() % n;
                    if (u == v || D.has_arc(u, v)) continue;
                    if (!dig && D.has_arc(v, u)) continue;
                    D.add_arc(u, v);
                }
            }
            if (!D.is_strongly_connected()) continue;
            uint32_t full = (1u << n) - 1u;
            auto q = enumerate_qks(D, full, full, 5000);
            if ((int)q.size() >= 5000) continue;
            auto r = solve_strongsim_lp(D, q);
            dp3_tested++;
            if (r.beta < dp3_min) dp3_min = r.beta;
            if (r.beta < 0.5 - 1e-6) dp3_fail++;
        }
    }
    cout << "Tested SC Delta^+<=3: " << dp3_tested << " | fails: " << dp3_fail
         << " | min beta=" << dp3_min << "\n";
    return 0;
}
