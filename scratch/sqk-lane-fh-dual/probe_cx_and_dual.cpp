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
    uint32_t blockers(int u) const {
        return in[u] & ~out2_closed(u);
    }
    uint32_t nonadj(int u) const {
        uint32_t full = (1u << n) - 1;
        return full & ~(out[u] | in[u] | (1u << u));
    }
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

vector<uint32_t> get_qks(const Digraph &D) {
    vector<uint32_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);
    return qks;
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

struct FHResult {
    double primal_lb;
    double dual_ub;
    bool empty_family;
};

FHResult solve_fh_mwu(int n, const vector<vector<uint32_t>> &covs_per_v, int iters = 600) {
    for (int x = 0; x < n; x++) {
        if (covs_per_v[x].empty()) return {0.0, 0.0, true};
    }
    int P = n * (n - 1) / 2;
    vector<pair<int,int>> pairs;
    pairs.reserve(P);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});

    vector<double> w(P, 1.0 / P);
    vector<double> avg_cov(P, 0.0);
    double best_dual = 1e9;
    double eta = 0.25;

    for (int it = 0; it < iters; it++) {
        double sw = 0;
        for (double v : w) sw += v;
        for (double &v : w) v /= sw;

        double W[20][20];
        memset(W, 0, sizeof(W));
        for (int p = 0; p < P; p++) {
            int i = pairs[p].first, j = pairs[p].second;
            W[i][j] = W[j][i] = w[p];
        }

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
                if (s > best_s) {
                    best_s = s;
                    bc = c;
                }
            }
            best_cov[x] = bc;
            dual_val += best_s;
        }
        if (dual_val < best_dual) best_dual = dual_val;

        double step = 1.0 / (it + 1);
        for (int p = 0; p < P; p++) {
            int i = pairs[p].first, j = pairs[p].second;
            double c = ((best_cov[i] >> j) & 1) + ((best_cov[j] >> i) & 1);
            avg_cov[p] += (c - avg_cov[p]) * step;
            w[p] *= exp(-eta * c);
        }
        if (it % 100 == 99) eta *= 0.85;
    }
    double primal_lb = *min_element(avg_cov.begin(), avg_cov.end());
    return {primal_lb, best_dual, false};
}

pair<FHResult, FHResult> eval_digraph(const Digraph &D, int iters = 400) {
    auto qks = get_qks(D);
    vector<uint32_t> covs(qks.size());
    for (size_t i = 0; i < qks.size(); i++) covs[i] = qk_cov1(D, qks[i]);

    vector<vector<uint32_t>> q1(D.n), cx(D.n);
    for (int x = 0; x < D.n; x++) {
        uint32_t bx = D.blockers(x);
        for (size_t i = 0; i < qks.size(); i++) {
            if ((covs[i] >> x) & 1) {
                q1[x].push_back(covs[i]);
                if (((qks[i] >> x) & 1) || (qks[i] & bx)) {
                    cx[x].push_back(covs[i]);
                }
            }
        }
        sort(q1[x].begin(), q1[x].end());
        q1[x].erase(unique(q1[x].begin(), q1[x].end()), q1[x].end());
        sort(cx[x].begin(), cx[x].end());
        cx[x].erase(unique(cx[x].begin(), cx[x].end()), cx[x].end());
    }
    return {solve_fh_mwu(D.n, q1, iters), solve_fh_mwu(D.n, cx, iters)};
}

Digraph rand_general(int n, double p_arc, double p_digon, mt19937 &rng) {
    Digraph D(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            double r = U(rng);
            if (r < p_arc) {
                if (U(rng) < p_digon) {
                    D.add_arc(i, j); D.add_arc(j, i);
                } else if (U(rng) < 0.5) {
                    D.add_arc(i, j);
                } else {
                    D.add_arc(j, i);
                }
            }
        }
    }
    return D;
}

Digraph rand_cobip(int n1, int n2, double p_cross, double p_digon, mt19937 &rng) {
    int n = n1 + n2;
    Digraph D(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    auto add_semi = [&](int a, int b) {
        for (int i = a; i < b; i++)
            for (int j = i + 1; j < b; j++) {
                if (U(rng) < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (U(rng) < 0.5) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
    };
    add_semi(0, n1);
    add_semi(n1, n);
    for (int i = 0; i < n1; i++)
        for (int j = n1; j < n; j++) {
            if (U(rng) < p_cross) {
                if (U(rng) < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (U(rng) < 0.5) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
    return D;
}

Digraph rand_4col(int n, double p_arc, double p_digon, mt19937 &rng) {
    Digraph D(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if ((i % 4) == (j % 4)) continue;
            if (U(rng) < p_arc) {
                if (U(rng) < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (U(rng) < 0.5) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
    }
    return D;
}

void print_digraph(const Digraph &D) {
    cout << "n=" << D.n << " arcs=[";
    bool first = true;
    for (int i = 0; i < D.n; i++)
        for (int j = 0; j < D.n; j++)
            if ((D.out[i] >> j) & 1) {
                if (!first) cout << ",";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
    cout << "]\n";
}

int main() {
    mt19937 rng(42);

    cout << "=== 1. General Digraphs: Full Q1 vs C_x ===\n";
    for (int n : {6, 7, 8, 9, 10}) {
        int trials = (n <= 8 ? 500 : 250);
        int cx_empty = 0, cx_fail = 0, q1_fail = 0;
        double min_cx_ub = 10.0, min_q1_ub = 10.0;
        Digraph worst_cx(n);
        bool has_worst = false;
        for (int t = 0; t < trials; t++) {
            double p = 0.25 + 0.65 * (t % 10) / 9.0;
            double pd = (t % 3 == 0 ? 0.0 : 0.15);
            Digraph D = rand_general(n, p, pd, rng);
            auto [rq1, rcx] = eval_digraph(D, 300);
            if (rq1.dual_ub < min_q1_ub) min_q1_ub = rq1.dual_ub;
            if (rq1.dual_ub < 0.999) q1_fail++;
            if (rcx.empty_family) {
                cx_empty++;
                if (!has_worst) { worst_cx = D; has_worst = true; }
            } else {
                if (rcx.dual_ub < min_cx_ub) {
                    min_cx_ub = rcx.dual_ub;
                    worst_cx = D; has_worst = true;
                }
                if (rcx.dual_ub < 0.999) cx_fail++;
            }
        }
        cout << "n=" << n << " trials=" << trials
             << " q1_fail=" << q1_fail << " min_q1_ub=" << fixed << setprecision(4) << min_q1_ub
             << " | cx_empty=" << cx_empty << " cx_fail=" << cx_fail
             << " min_cx_ub=" << min_cx_ub << "\n";
        if (cx_empty > 0 || cx_fail > 0) {
            cout << "  Sample C_x failure/empty: ";
            print_digraph(worst_cx);
        }
    }

    cout << "\n=== 2. Co-Bipartite Digraphs: Full Q1 vs C_x ===\n";
    for (int k : {4, 5, 6}) {
        int trials = (k <= 5 ? 500 : 250);
        int cx_empty = 0, cx_fail = 0, q1_fail = 0, blocked_cnt = 0;
        double min_cx_ub = 10.0, min_q1_ub = 10.0;
        Digraph worst_cx(2*k);
        bool has_worst = false;
        for (int t = 0; t < trials; t++) {
            double pc = 0.25 + 0.65 * (t % 10) / 9.0;
            double pd = (t % 3 == 0 ? 0.0 : 0.15);
            Digraph D = rand_cobip(k, k, pc, pd, rng);
            bool has_b = false;
            for (int x = 0; x < D.n; x++) if (D.blockers(x)) has_b = true;
            if (has_b) blocked_cnt++;
            auto [rq1, rcx] = eval_digraph(D, 350);
            if (rq1.dual_ub < min_q1_ub) min_q1_ub = rq1.dual_ub;
            if (rq1.dual_ub < 0.999) q1_fail++;
            if (rcx.empty_family) {
                cx_empty++;
                if (!has_worst) { worst_cx = D; has_worst = true; }
            } else {
                if (rcx.dual_ub < min_cx_ub) { min_cx_ub = rcx.dual_ub; worst_cx = D; has_worst = true; }
                if (rcx.dual_ub < 0.999) cx_fail++;
            }
        }
        cout << "cobip(" << k << "," << k << ") trials=" << trials << " blocked=" << blocked_cnt
             << " q1_fail=" << q1_fail << " min_q1_ub=" << min_q1_ub
             << " | cx_empty=" << cx_empty << " cx_fail=" << cx_fail
             << " min_cx_ub=" << min_cx_ub << "\n";
        if (cx_empty > 0 || cx_fail > 0) {
            cout << "  Sample C_x failure/empty: ";
            print_digraph(worst_cx);
        }
    }

    cout << "\n=== 3. 4-Colorable Digraphs: Full Q1 vs C_x ===\n";
    for (int n : {8, 10, 12}) {
        int trials = (n <= 10 ? 400 : 150);
        int cx_empty = 0, cx_fail = 0, q1_fail = 0, blocked_cnt = 0;
        double min_cx_ub = 10.0, min_q1_ub = 10.0;
        Digraph worst_cx(n);
        bool has_worst = false;
        for (int t = 0; t < trials; t++) {
            double p = 0.30 + 0.60 * (t % 10) / 9.0;
            double pd = (t % 3 == 0 ? 0.0 : 0.15);
            Digraph D = rand_4col(n, p, pd, rng);
            bool has_b = false;
            for (int x = 0; x < D.n; x++) if (D.blockers(x)) has_b = true;
            if (has_b) blocked_cnt++;
            auto [rq1, rcx] = eval_digraph(D, 300);
            if (rq1.dual_ub < min_q1_ub) min_q1_ub = rq1.dual_ub;
            if (rq1.dual_ub < 0.999) q1_fail++;
            if (rcx.empty_family) {
                cx_empty++;
                if (!has_worst) { worst_cx = D; has_worst = true; }
            } else {
                if (rcx.dual_ub < min_cx_ub) { min_cx_ub = rcx.dual_ub; worst_cx = D; has_worst = true; }
                if (rcx.dual_ub < 0.999) cx_fail++;
            }
        }
        cout << "4col n=" << n << " trials=" << trials << " blocked=" << blocked_cnt
             << " q1_fail=" << q1_fail << " min_q1_ub=" << min_q1_ub
             << " | cx_empty=" << cx_empty << " cx_fail=" << cx_fail
             << " min_cx_ub=" << min_cx_ub << "\n";
        if (cx_empty > 0 || cx_fail > 0) {
            cout << "  Sample C_x failure/empty: ";
            print_digraph(worst_cx);
        }
    }
    return 0;
}
