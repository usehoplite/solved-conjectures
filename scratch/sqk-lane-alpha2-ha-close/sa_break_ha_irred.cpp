#include <bits/stdc++.h>
using namespace std;

static mt19937_64 rng(20261204999ULL);

struct Digraph {
    int n;
    uint32_t out[32], in[32], nonadj[32];
    void init(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) out[i] = in[i] = nonadj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void finalize() {
        uint32_t all = (1u << n) - 1;
        for (int i = 0; i < n; ++i) nonadj[i] = all & ~(out[i] | in[i] | (1u << i));
    }
    bool alpha_le_2() const {
        for (int u = 0; u < n; ++u) {
            uint32_t m = nonadj[u];
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if (v > u && (nonadj[u] & nonadj[v])) return false;
            }
        }
        return true;
    }
    bool is_sc() const {
        uint32_t all = (1u << n) - 1;
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == all;
    }
};

struct LPRes {
    double val;
    vector<double> w;
};

LPRes solve_minmax(const vector<vector<double>>& A, int n) {
    int R = (int)A.size();
    if (R == 0) { vector<double> w(n, 0.0); w[0] = 1.0; return {0.0, w}; }
    for (int c = 0; c < n; ++c) {
        double mx = 0;
        for (int r = 0; r < R; ++r) mx = max(mx, A[r][c]);
        if (mx <= 1e-12) { vector<double> w(n, 0.0); w[c] = 1.0; return {0.0, w}; }
    }
    int m = R, cols = n;
    vector<vector<double>> T(m + 1, vector<double>(cols + 1, 0.0));
    vector<int> B(m), N(cols);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < cols; ++j) T[i][j] = A[i][j];
        T[i][cols] = 1.0; B[i] = cols + i;
    }
    for (int j = 0; j < cols; ++j) { T[m][j] = -1.0; N[j] = j; }

    auto pivot = [&](int r, int c) {
        double inv = 1.0 / T[r][c];
        for (int i = 0; i <= m; ++i) {
            if (i == r) continue;
            double factor = T[i][c] * inv;
            if (fabs(factor) < 1e-15) continue;
            for (int j = 0; j <= cols; ++j) if (j != c) T[i][j] -= factor * T[r][j];
            T[i][c] = -factor;
        }
        for (int j = 0; j <= cols; ++j) if (j != c) T[r][j] *= inv;
        T[r][c] = inv;
        swap(B[r], N[c]);
    };

    for (int iter = 0; iter < 5000; ++iter) {
        int c = -1; double best = -1e-11;
        for (int j = 0; j < cols; ++j) if (T[m][j] < best) { best = T[m][j]; c = j; }
        if (c == -1) break;
        int r = -1; double min_ratio = 1e100;
        for (int i = 0; i < m; ++i) {
            if (T[i][c] > 1e-11) {
                double ratio = T[i][cols] / T[i][c];
                if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && (r == -1 || B[i] < B[r]))) {
                    min_ratio = ratio; r = i;
                }
            }
        }
        if (r == -1) break;
        pivot(r, c);
    }
    vector<double> y(n, 0.0);
    for (int i = 0; i < m; ++i) if (B[i] < n) y[B[i]] = max(0.0, T[i][cols]);
    double sumy = 0; for (double v : y) sumy += v;
    if (sumy <= 1e-12) return {1.0, vector<double>(n, 1.0 / n)};
    vector<double> w(n);
    for (int i = 0; i < n; ++i) w[i] = y[i] / sumy;
    double exact_val = 0;
    for (int r = 0; r < R; ++r) {
        double s = 0; for (int c = 0; c < n; ++c) s += A[r][c] * w[c];
        exact_val = max(exact_val, s);
    }
    return {exact_val, w};
}

struct QKInfo {
    uint32_t B[32], Mqk[32];
    bool is_king[32], in_any_qk[32];
    vector<pair<int,int>> qks;
    vector<uint32_t> qk_cov;
    uint32_t S0;
    int bcov_cnt;
};

QKInfo analyze(const Digraph& D) {
    QKInfo info;
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    info.S0 = 0;
    info.bcov_cnt = 0;
    for (int u = 0; u < n; ++u) {
        uint32_t np = D.out[u] | (1u << u);
        uint32_t npp = np;
        uint32_t x = D.out[u];
        while (x) { int v = __builtin_ctz(x); x &= x - 1; npp |= D.out[v]; }
        info.B[u] = all & ~npp;
        info.is_king[u] = (info.B[u] == 0);
        info.Mqk[u] = 0;
        info.in_any_qk[u] = info.is_king[u];
        if (info.is_king[u]) { info.qks.push_back({u, -1}); info.qk_cov.push_back(np); }
        // Check if u is B-covered: exists b in B[u] with in[b] cap M[u] == empty
        uint32_t bmask = info.B[u];
        bool is_bcov = false;
        while (bmask) {
            int b = __builtin_ctz(bmask); bmask &= bmask - 1;
            if ((D.in[b] & D.nonadj[u]) == 0) { is_bcov = true; break; }
        }
        if (is_bcov) info.bcov_cnt++;
    }
    for (int u = 0; u < n; ++u) {
        uint32_t m = D.nonadj[u];
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if (v > u && (info.B[u] & info.B[v]) == 0) {
                info.Mqk[u] |= (1u << v); info.Mqk[v] |= (1u << u);
                info.in_any_qk[u] = info.in_any_qk[v] = true;
                info.qks.push_back({u, v});
                info.qk_cov.push_back(D.out[u] | (1u << u) | D.out[v] | (1u << v));
            }
        }
    }
    for (int u = 0; u < n; ++u) if (!info.in_any_qk[u]) info.S0 |= (1u << u);
    return info;
}

LPRes eval_lambda_T(const Digraph& D, const QKInfo& info, uint32_t T_mask) {
    int n = D.n;
    vector<vector<double>> A;
    for (int u = 0; u < n; ++u) {
        if (!(T_mask & (1u << u))) {
            vector<double> row(n, 0.0);
            uint32_t np = D.out[u] | (1u << u);
            for (int v = 0; v < n; ++v) {
                if (np & (1u << v)) row[v] = 1.0;
                else if (D.nonadj[u] & (1u << v)) row[v] = 0.5;
            }
            A.push_back(move(row));
        }
    }
    for (size_t i = 0; i < info.qks.size(); ++i) {
        int u = info.qks[i].first, v = info.qks[i].second;
        if ((T_mask & (1u << u)) || (v != -1 && (T_mask & (1u << v)))) {
            vector<double> row(n, 0.0);
            uint32_t cov = info.qk_cov[i];
            for (int x = 0; x < n; ++x) if (cov & (1u << x)) row[x] = 1.0;
            A.push_back(move(row));
        }
    }
    return solve_minmax(A, n);
}

// Build a seed digraph with vertex 0 having M(0) = C_3 = {1,2,3} and B(0) = {4,5,6} (like W_7^sharp)
// plus extra vertices n-7
Digraph seed_w7_ext(int n) {
    Digraph D; D.init(n);
    // Clique K0 = {0, 4, 5, 6, ...}, Clique K1 = {1, 2, 3, ...}
    // Make 0 non-adjacent to 1,2,3; 1->2->3->1 (C_3)
    D.add_arc(1, 2); D.add_arc(2, 3); D.add_arc(3, 1);
    // 4,5,6 in B(0): 4->0, 5->0, 6->0; and 1->4, 2->5, 3->6 so none of 4,5,6 B-cover 0!
    // And 4->2, 4->3; 5->3, 5->1; 6->1, 6->2? Wait: if 4->2 and 4->3, then 1->4->2... wait we want B(0)={4,5,6}
    // and M_QK(0) = empty: each of 1,2,3 must fail to 2-reach some b in {4,5,6}!
    // Specifically: 4 in B(1), 5 in B(2), 6 in B(3):
    // To put 4 in B(1): 4->1, and no 1->x->4. Wait if 4->1 then 1 not->4.
    // To prevent B-cover of 0 by 4: need some v in {1,2,3} with v->4! Say 2->4!
    // Wait if 1->2->4 then 4 in N++(1)! So put 3->4 (not 2->4), 1->5, 2->6!
    // Check: 1->2->3->1; 3->4, 1->5, 2->6.
    // 4->1, 4->2; 5->2, 5->3; 6->3, 6->1.
    // Then N+(1)={2,5}, N++(1)={1,2,3,5,6} -> 4 in B(1)!
    // N+(2)={3,6}, N++(2)={1,2,3,4,6} -> 5 in B(2)!
    // N+(3)={1,4}, N++(3)={1,2,3,4,5} -> 6 in B(3)!
    // And for 4,5,6: 4->0, 5->0, 6->0, and random tournament on {4,5,6}.
    D.add_arc(3, 4); D.add_arc(1, 5); D.add_arc(2, 6);
    D.add_arc(4, 1); D.add_arc(4, 2);
    D.add_arc(5, 2); D.add_arc(5, 3);
    D.add_arc(6, 3); D.add_arc(6, 1);
    D.add_arc(4, 0); D.add_arc(5, 0); D.add_arc(6, 0);
    D.add_arc(4, 5); D.add_arc(5, 6); D.add_arc(6, 4);
    // Extra vertices 7..n-1: put in K0 or K1 randomly
    for (int v = 7; v < n; ++v) {
        for (int u = 0; u < v; ++u) {
            if (u == 0 && (rng() % 3 == 0)) continue;
            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
        }
    }
    D.finalize();
    if (!D.alpha_le_2()) {
        // Fallback: make extra vertices adjacent to everything
        D.init(n);
        D.add_arc(1, 2); D.add_arc(2, 3); D.add_arc(3, 1);
        D.add_arc(3, 4); D.add_arc(1, 5); D.add_arc(2, 6);
        D.add_arc(4, 1); D.add_arc(4, 2);
        D.add_arc(5, 2); D.add_arc(5, 3);
        D.add_arc(6, 3); D.add_arc(6, 1);
        D.add_arc(4, 0); D.add_arc(5, 0); D.add_arc(6, 0);
        D.add_arc(4, 5); D.add_arc(5, 6); D.add_arc(6, 4);
        for (int v = 7; v < n; ++v)
            for (int u = 0; u < v; ++u)
                if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
        D.finalize();
    }
    return D;
}

int main() {
    for (int n : {7, 8, 9, 10, 11, 12, 13, 14, 15, 16}) {
        double best_irred_HA = 1.0;
        Digraph best_D;
        uint32_t best_T = 0;
        vector<double> best_w;
        long long evals = 0, irred_cnt = 0;

        int restarts = (n <= 12 ? 50 : 35);
        int steps = (n <= 12 ? 2500 : 2000);

        for (int r = 0; r < restarts; ++r) {
            Digraph D = seed_w7_ext(n);
            QKInfo info = analyze(D);
            uint32_t cT = (info.S0 ? info.S0 : 1u);
            auto cres = eval_lambda_T(D, info, cT);
            double cval = cres.val;
            double cscore = cval + 0.08 * info.bcov_cnt;
            vector<double> cw = cres.w;
            evals++;
            if (info.bcov_cnt == 0) {
                irred_cnt++;
                if (cval < best_irred_HA) { best_irred_HA = cval; best_D = D; best_T = cT; best_w = cw; }
            }

            double temp = 0.04;
            for (int st = 0; st < steps; ++st) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                int state = rng() % 3; // oriented
                D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                if (state == 0) D2.add_arc(u, v);
                else if (state == 1) D2.add_arc(v, u);
                D2.finalize();
                if (!D2.alpha_le_2()) continue;

                QKInfo info2 = analyze(D2);
                uint32_t T2 = (info2.S0 ? info2.S0 : 1u);
                auto res2 = eval_lambda_T(D2, info2, T2);
                double val2 = res2.val;
                if (info2.S0 && info2.S0 != 1u) {
                    auto r1 = eval_lambda_T(D2, info2, 1u);
                    if (r1.val < val2) { val2 = r1.val; T2 = 1u; res2 = r1; }
                }
                double score2 = val2 + 0.08 * info2.bcov_cnt;
                evals++;

                if (info2.bcov_cnt == 0) {
                    irred_cnt++;
                    if (val2 < best_irred_HA) {
                        best_irred_HA = val2; best_D = D2; best_T = T2; best_w = res2.w;
                        if (best_irred_HA < 0.5 - 1e-6) break;
                    }
                }

                if (score2 < cscore || uniform_real_distribution<double>(0, 1)(rng) < exp((cscore - score2) / temp)) {
                    D = D2; cval = val2; cscore = score2; cw = res2.w; cT = T2;
                }
                temp *= 0.9985;
            }
            if (best_irred_HA < 0.5 - 1e-6) break;
        }
        cout << "n=" << n << " evals=" << evals << " irred=" << irred_cnt
             << " best_irred_HA=" << fixed << setprecision(6) << best_irred_HA
             << " T=" << best_T << " sc=" << best_D.is_sc() << "\n" << flush;
        if (best_irred_HA < 0.5 - 1e-6) {
            cout << "!!! B-COVERED-IRREDUCIBLE HA COUNTEREXAMPLE AT n=" << n << " val=" << best_irred_HA << " !!!\n";
            cout << "adj = [\n";
            for (int u = 0; u < n; ++u) {
                cout << "  [";
                bool first = true;
                for (int v = 0; v < n; ++v) if (best_D.out[u] & (1u << v)) { if (!first) cout << ","; cout << v; first = false; }
                cout << "], # u=" << u << " w=" << best_w[u] << "\n";
            }
            cout << "]\n" << flush;
            break;
        }
    }
    return 0;
}
