#include <bits/stdc++.h>
using namespace std;

static mt19937_64 rng(777777121ULL);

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

struct LPRes { double val; vector<double> w; };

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
    uint32_t S0, not_Sok;
    int bcov_cnt;
};

bool check_sok(const Digraph& D, int u, uint32_t B_u, uint32_t Mqk_u) {
    if (B_u == 0) return true;
    uint32_t M_u = D.nonadj[u];
    if (M_u == 0 || Mqk_u == 0) return false;
    // u in S_ok iff min_{w on M_u} max_{v in Mqk_u} w(N+[v] cap M_u) >= 1/2
    vector<int> mverts, qverts;
    for (int x = 0; x < D.n; ++x) {
        if (M_u & (1u << x)) mverts.push_back(x);
        if (Mqk_u & (1u << x)) qverts.push_back(x);
    }
    int k = mverts.size();
    vector<vector<double>> A;
    for (int v : qverts) {
        vector<double> row(k, 0.0);
        uint32_t np = D.out[v] | (1u << v);
        for (int j = 0; j < k; ++j) if (np & (1u << mverts[j])) row[j] = 1.0;
        A.push_back(move(row));
    }
    return solve_minmax(A, k).val >= 0.5 - 1e-7;
}

QKInfo analyze(const Digraph& D) {
    QKInfo info;
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    info.S0 = 0; info.not_Sok = 0; info.bcov_cnt = 0;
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
    for (int u = 0; u < n; ++u) {
        if (!info.in_any_qk[u]) info.S0 |= (1u << u);
        if (!check_sok(D, u, info.B[u], info.Mqk[u])) info.not_Sok |= (1u << u);
    }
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

// Build a 2-gadget seed where vertices 0 and 1 are BOTH in S0 and NOT B-covered!
// K0 = {0, 1, 4, 5, 6, ...}, K1 = {2, 3, 7, 8, ...}
// Better: start from two W7^sharp copies joined as a co-bipartite graph on n vertices!
Digraph seed_two_w7(int n) {
    Digraph D; D.init(n);
    // Vertex 0: M(0) contains {2,3,4} (C_3), B(0) contains {5,6,7}
    // Vertex 1: M(1) contains {2,3,4} (same C_3!) or {8,9,10}
    // Let's put K0 = {0, 1, 5, 6, 7, ...}, K1 = {2, 3, 4, 8, 9, ...}
    int k0_sz = (n + 1) / 2;
    vector<int> K0, K1;
    for (int i = 0; i < n; ++i) {
        if (i == 0 || i == 1 || (i >= 5 && i < 5 + (k0_sz - 2))) K0.push_back(i);
        else K1.push_back(i);
    }
    // Make K0 and K1 tournaments
    auto set_arc = [&](int u, int v) {
        D.out[u] &= ~(1u << v); D.in[v] &= ~(1u << u);
        D.out[v] &= ~(1u << u); D.in[u] &= ~(1u << v);
        D.add_arc(u, v);
    };
    for (size_t i = 0; i < K0.size(); ++i)
        for (size_t j = i + 1; j < K0.size(); ++j)
            if (rng() & 1) set_arc(K0[i], K0[j]); else set_arc(K0[j], K0[i]);
    for (size_t i = 0; i < K1.size(); ++i)
        for (size_t j = i + 1; j < K1.size(); ++j)
            if (rng() & 1) set_arc(K1[i], K1[j]); else set_arc(K1[j], K1[i]);
    for (int u : K0) for (int v : K1) {
        if (rng() % 3 == 0) continue; // non-edge
        if (rng() & 1) set_arc(u, v); else set_arc(v, u);
    }
    // Force W7^sharp on 0 with M={2,3,4} and B={5,6,7} if n >= 8
    if (n >= 8) {
        set_arc(2, 3); set_arc(3, 4); set_arc(4, 2);
        // 0 non-adj to 2,3,4
        for (int x : {2,3,4}) { D.out[0] &= ~(1u<<x); D.in[x] &= ~(1u<<0); D.out[x] &= ~(1u<<0); D.in[0] &= ~(1u<<x); }
        for (int b : {5,6,7}) set_arc(b, 0);
        set_arc(4, 5); set_arc(2, 6); set_arc(3, 7);
        set_arc(5, 2); set_arc(5, 3);
        set_arc(6, 3); set_arc(6, 4);
        set_arc(7, 4); set_arc(7, 2);
        // Also for vertex 1: non-adj to 2,3,4 and blocked by 5,6,7
        for (int x : {2,3,4}) { D.out[1] &= ~(1u<<x); D.in[x] &= ~(1u<<1); D.out[x] &= ~(1u<<1); D.in[1] &= ~(1u<<x); }
        for (int b : {5,6,7}) set_arc(b, 1);
    }
    D.finalize();
    return D;
}

int main() {
    for (int n : {10, 12, 13, 14, 15, 16}) {
        double best_irred = 1.0;
        Digraph best_D; uint32_t best_T = 0; vector<double> best_w;
        long long evals = 0, irred = 0;

        int restarts = 30, steps = 2000;
        for (int r = 0; r < restarts; ++r) {
            Digraph D = seed_two_w7(n);
            if (!D.alpha_le_2()) continue;
            QKInfo info = analyze(D);
            uint32_t cT = (info.not_Sok ? info.not_Sok : 1u);
            auto cres = eval_lambda_T(D, info, cT);
            double cval = cres.val;
            if (info.S0 && info.S0 != cT) {
                auto rs = eval_lambda_T(D, info, info.S0);
                if (rs.val < cval) { cval = rs.val; cT = info.S0; cres = rs; }
            }
            double cscore = cval + 0.06 * info.bcov_cnt;
            evals++;
            if (info.bcov_cnt == 0) {
                irred++;
                if (cval < best_irred) { best_irred = cval; best_D = D; best_T = cT; best_w = cres.w; }
            }
            double temp = 0.04;
            for (int st = 0; st < steps; ++st) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                int state = rng() % 3;
                D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                if (state == 0) D2.add_arc(u, v);
                else if (state == 1) D2.add_arc(v, u);
                D2.finalize();
                if (!D2.alpha_le_2()) continue;

                QKInfo info2 = analyze(D2);
                uint32_t T2 = (info2.not_Sok ? info2.not_Sok : 1u);
                auto res2 = eval_lambda_T(D2, info2, T2);
                double val2 = res2.val;
                if (info2.S0 && info2.S0 != T2) {
                    auto rs = eval_lambda_T(D2, info2, info2.S0);
                    if (rs.val < val2) { val2 = rs.val; T2 = info2.S0; res2 = rs; }
                }
                double score2 = val2 + 0.06 * info2.bcov_cnt;
                evals++;
                if (info2.bcov_cnt == 0) {
                    irred++;
                    if (val2 < best_irred) {
                        best_irred = val2; best_D = D2; best_T = T2; best_w = res2.w;
                        if (best_irred < 0.5 - 1e-6) break;
                    }
                }
                if (score2 < cscore || uniform_real_distribution<double>(0, 1)(rng) < exp((cscore - score2) / temp)) {
                    D = D2; cval = val2; cscore = score2; cT = T2;
                }
                temp *= 0.9985;
            }
            if (best_irred < 0.5 - 1e-6) break;
        }
        cout << "n=" << n << " evals=" << evals << " irred=" << irred
             << " best_irred=" << fixed << setprecision(6) << best_irred
             << " T=" << best_T << " sc=" << best_D.is_sc() << "\n" << flush;
        if (best_irred < 0.5 - 1e-6) {
            cout << "!!! IRRED HA COUNTEREXAMPLE AT n=" << n << " val=" << best_irred << " !!!\n";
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
