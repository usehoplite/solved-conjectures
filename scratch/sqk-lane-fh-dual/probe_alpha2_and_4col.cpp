#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    uint32_t out_closed(int u) const { return out[u] | (1u << u); }
    uint32_t out2_closed(int u) const {
        uint32_t s = out_closed(u);
        uint32_t m = out[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            s |= out[v];
        }
        return s;
    }
    uint32_t blockers(int u) const { return in[u] & ~out2_closed(u); }
};

void enum_qks_rec(const Digraph &D, int idx, uint32_t cur, uint32_t forbid, vector<uint32_t> &qks) {
    uint32_t full = (1u << D.n) - 1;
    if (idx == D.n) {
        if (cur == 0) return;
        uint32_t cov1 = cur;
        uint32_t m = cur;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            cov1 |= D.out[u];
        }
        uint32_t cov2 = cov1;
        m = cov1;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            cov2 |= D.out[u];
        }
        if (cov2 == full) qks.push_back(cur);
        return;
    }
    enum_qks_rec(D, idx + 1, cur, forbid, qks);
    if (!(forbid & (1u << idx))) {
        uint32_t nf = forbid | (1u << idx) | D.out[idx] | D.in[idx];
        enum_qks_rec(D, idx + 1, cur | (1u << idx), nf, qks);
    }
}

uint32_t qk_cov1(const Digraph &D, uint32_t q) {
    uint32_t c = q;
    uint32_t m = q;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        c |= D.out[u];
    }
    return c;
}

double solve_fh_ub(int n, const vector<vector<uint32_t>> &covs_per_v, int iters = 350) {
    for (int x = 0; x < n; x++) if (covs_per_v[x].empty()) return 0.0;
    int P = n * (n - 1) / 2;
    vector<pair<int,int>> pairs;
    pairs.reserve(P);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    vector<double> w(P, 1.0 / P);
    double best_dual = 1e9;
    double eta = 0.25;
    for (int it = 0; it < iters; it++) {
        double sw = 0;
        for (double v : w) sw += v;
        for (double &v : w) v /= sw;
        double W[20][20];
        memset(W, 0, sizeof(W));
        for (int p = 0; p < P; p++) W[pairs[p].first][pairs[p].second] = W[pairs[p].second][pairs[p].first] = w[p];
        uint32_t best_cov[20];
        double dual_val = 0.0;
        for (int x = 0; x < n; x++) {
            double best_s = -1.0;
            uint32_t bc = 0;
            for (uint32_t c : covs_per_v[x]) {
                double s = 0.0;
                uint32_t m = c & ~(1u << x);
                while (m) {
                    int y = __builtin_ctz(m);
                    m &= m - 1;
                    s += W[x][y];
                }
                if (s > best_s) { best_s = s; bc = c; }
            }
            best_cov[x] = bc;
            dual_val += best_s;
        }
        if (dual_val < best_dual) best_dual = dual_val;
        for (int p = 0; p < P; p++) {
            int i = pairs[p].first, j = pairs[p].second;
            double c = ((best_cov[i] >> j) & 1) + ((best_cov[j] >> i) & 1);
            w[p] *= exp(-eta * c);
        }
        if (it % 80 == 79) eta *= 0.85;
    }
    return best_dual;
}

Digraph rand_c5_blowup(int sz, double p_nonadj_arc, double p_digon, mt19937 &rng) {
    int n = 5 * sz;
    Digraph D(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            int pi = i / sz, pj = j / sz;
            int d = (pj - pi + 5) % 5;
            bool must_adj = (d == 0 || d == 1 || d == 4);
            if (must_adj || U(rng) < p_nonadj_arc) {
                if (U(rng) < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (U(rng) < 0.5) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
    }
    return D;
}

bool is_in_f1m(const Digraph &D, uint32_t q) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t m = q;
    while (m) {
        int v = __builtin_ctz(m);
        m &= m - 1;
        uint32_t mv = full & ~(D.out[v] | D.in[v] | (1u << v));
        uint32_t q_rest = q & ~(1u << v);
        if ((q_rest & ~mv) != 0) continue;
        if (mv == 0 && q_rest == 0) return true;
        if (mv != 0 && q_rest == 0) continue;
        uint32_t c1 = q_rest;
        uint32_t t = q_rest;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            c1 |= (D.out[u] & mv);
        }
        uint32_t c2 = c1;
        t = c1;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            c2 |= (D.out[u] & mv);
        }
        if (c2 == mv) return true;
    }
    return false;
}

int main() {
    mt19937 rng(2026);

    cout << "=== 1. Non-Co-Bipartite alpha(D)<=2 (C5-blowups n=10): Q1 vs C_x vs Bx_only vs F1M ===\n";
    int trials = 400;
    int q1_fail=0, cx_fail=0, bx_fail=0, bx_empty=0, f1m_fail=0, f1m_empty=0, blocked_cnt=0;
    double min_q1=10, min_cx=10, min_bx=10, min_f1m=10;
    for (int t = 0; t < trials; t++) {
        double p_na = 0.0 + 0.5 * (t % 6) / 5.0;
        double pd = (t % 3 == 0 ? 0.0 : 0.15);
        Digraph D = rand_c5_blowup(2, p_na, pd, rng);
        bool has_b = false;
        for (int x = 0; x < D.n; x++) if (D.blockers(x)) has_b = true;
        if (has_b) blocked_cnt++;

        vector<uint32_t> qks;
        enum_qks_rec(D, 0, 0, 0, qks);
        vector<uint32_t> covs(qks.size());
        vector<bool> f1m_flag(qks.size());
        for (size_t i = 0; i < qks.size(); i++) {
            covs[i] = qk_cov1(D, qks[i]);
            f1m_flag[i] = is_in_f1m(D, qks[i]);
        }
        vector<vector<uint32_t>> q1(D.n), cx(D.n), bx_only(D.n), f1m(D.n);
        for (int x = 0; x < D.n; x++) {
            uint32_t bx = D.blockers(x);
            for (size_t i = 0; i < qks.size(); i++) {
                if ((covs[i] >> x) & 1) {
                    q1[x].push_back(covs[i]);
                    if (((qks[i] >> x) & 1) || (qks[i] & bx)) cx[x].push_back(covs[i]);
                    if (bx == 0) {
                        if ((qks[i] >> x) & 1) bx_only[x].push_back(covs[i]);
                    } else {
                        if (qks[i] & bx) bx_only[x].push_back(covs[i]);
                    }
                    if (f1m_flag[i]) f1m[x].push_back(covs[i]);
                }
            }
            for (auto *vec : {&q1[x], &cx[x], &bx_only[x], &f1m[x]}) {
                sort(vec->begin(), vec->end());
                vec->erase(unique(vec->begin(), vec->end()), vec->end());
            }
        }
        double vq1 = solve_fh_ub(D.n, q1, 300);
        double vcx = solve_fh_ub(D.n, cx, 300);
        double vbx = solve_fh_ub(D.n, bx_only, 300);
        double vf1m = solve_fh_ub(D.n, f1m, 300);
        min_q1 = min(min_q1, vq1); if (vq1 < 0.999) q1_fail++;
        min_cx = min(min_cx, vcx); if (vcx < 0.999) cx_fail++;
        if (vbx == 0.0) bx_empty++; else { min_bx = min(min_bx, vbx); if (vbx < 0.999) bx_fail++; }
        if (vf1m == 0.0) f1m_empty++; else { min_f1m = min(min_f1m, vf1m); if (vf1m < 0.999) f1m_fail++; }
    }
    cout << "C5-blowup(n=10) trials=" << trials << " blocked=" << blocked_cnt << "\n"
         << "  Q1:      fail=" << q1_fail << " min_ub=" << fixed << setprecision(4) << min_q1 << "\n"
         << "  C_x:     fail=" << cx_fail << " min_ub=" << min_cx << "\n"
         << "  Bx_only: empty=" << bx_empty << " fail=" << bx_fail << " min_ub=" << min_bx << "\n"
         << "  F1M:     empty=" << f1m_empty << " fail=" << f1m_fail << " min_ub=" << min_f1m << "\n";

    cout << "\n=== 2. General Digraphs (n=8): Q1 vs C_x vs Bx_only vs F1M ===\n";
    q1_fail=cx_fail=bx_fail=bx_empty=f1m_fail=f1m_empty=0;
    min_q1=min_cx=min_bx=min_f1m=10;
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int t = 0; t < 400; t++) {
        int n = 8;
        double p = 0.25 + 0.65 * (t % 10) / 9.0;
        double pd = (t % 3 == 0 ? 0.0 : 0.15);
        Digraph D(n);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (U(rng) < p) {
                    if (U(rng) < pd) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (U(rng) < 0.5) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
        vector<uint32_t> qks;
        enum_qks_rec(D, 0, 0, 0, qks);
        vector<uint32_t> covs(qks.size());
        vector<bool> f1m_flag(qks.size());
        for (size_t i = 0; i < qks.size(); i++) {
            covs[i] = qk_cov1(D, qks[i]);
            f1m_flag[i] = is_in_f1m(D, qks[i]);
        }
        vector<vector<uint32_t>> q1(n), cx(n), bx_only(n), f1m(n);
        for (int x = 0; x < n; x++) {
            uint32_t bx = D.blockers(x);
            for (size_t i = 0; i < qks.size(); i++) {
                if ((covs[i] >> x) & 1) {
                    q1[x].push_back(covs[i]);
                    if (((qks[i] >> x) & 1) || (qks[i] & bx)) cx[x].push_back(covs[i]);
                    if (bx == 0) {
                        if ((qks[i] >> x) & 1) bx_only[x].push_back(covs[i]);
                    } else {
                        if (qks[i] & bx) bx_only[x].push_back(covs[i]);
                    }
                    if (f1m_flag[i]) f1m[x].push_back(covs[i]);
                }
            }
            for (auto *vec : {&q1[x], &cx[x], &bx_only[x], &f1m[x]}) {
                sort(vec->begin(), vec->end());
                vec->erase(unique(vec->begin(), vec->end()), vec->end());
            }
        }
        double vq1 = solve_fh_ub(n, q1, 300);
        double vcx = solve_fh_ub(n, cx, 300);
        double vbx = solve_fh_ub(n, bx_only, 300);
        double vf1m = solve_fh_ub(n, f1m, 300);
        min_q1 = min(min_q1, vq1); if (vq1 < 0.999) q1_fail++;
        min_cx = min(min_cx, vcx); if (vcx < 0.999) cx_fail++;
        if (vbx == 0.0) bx_empty++; else { min_bx = min(min_bx, vbx); if (vbx < 0.999) bx_fail++; }
        if (vf1m == 0.0) f1m_empty++; else { min_f1m = min(min_f1m, vf1m); if (vf1m < 0.999) f1m_fail++; }
    }
    cout << "General(n=8) trials=400\n"
         << "  Q1:      fail=" << q1_fail << " min_ub=" << min_q1 << "\n"
         << "  C_x:     fail=" << cx_fail << " min_ub=" << min_cx << "\n"
         << "  Bx_only: empty=" << bx_empty << " fail=" << bx_fail << " min_ub=" << min_bx << "\n"
         << "  F1M:     empty=" << f1m_empty << " fail=" << f1m_fail << " min_ub=" << min_f1m << "\n";
    return 0;
}
