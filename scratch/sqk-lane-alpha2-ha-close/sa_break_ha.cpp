#include <bits/stdc++.h>
using namespace std;

static mt19937_64 rng(998244353121ULL);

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
                int v = __builtin_ctz(m);
                m &= m - 1;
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
    if (R == 0) {
        vector<double> w(n, 0.0); w[0] = 1.0;
        return {0.0, w};
    }
    for (int c = 0; c < n; ++c) {
        double mx = 0;
        for (int r = 0; r < R; ++r) mx = max(mx, A[r][c]);
        if (mx <= 1e-12) {
            vector<double> w(n, 0.0); w[c] = 1.0;
            return {0.0, w};
        }
    }
    int m = R, cols = n;
    vector<vector<double>> T(m + 1, vector<double>(cols + 1, 0.0));
    vector<int> B(m), N(cols);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < cols; ++j) T[i][j] = A[i][j];
        T[i][cols] = 1.0;
        B[i] = cols + i;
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
};

QKInfo analyze(const Digraph& D) {
    QKInfo info;
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    info.S0 = 0;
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

// Fast evaluation: specifically target T = {0} (forcing 0 to have few/no QKs) OR T = S0
double eval_focus_0(const Digraph& D, const QKInfo& info, vector<double>& out_w, uint32_t& out_T) {
    auto r0 = eval_lambda_T(D, info, 1u);
    double best = r0.val; out_w = r0.w; out_T = 1u;
    if (info.S0 && info.S0 != 1u) {
        auto rs = eval_lambda_T(D, info, info.S0);
        if (rs.val < best) { best = rs.val; out_w = rs.w; out_T = info.S0; }
    }
    if (info.S0 && (info.S0 | 1u) != info.S0 && (info.S0 | 1u) != 1u) {
        auto rboth = eval_lambda_T(D, info, info.S0 | 1u);
        if (rboth.val < best) { best = rboth.val; out_w = rboth.w; out_T = info.S0 | 1u; }
    }
    return best;
}

Digraph rand_cobip(int n1, int n2, double p_non, bool allow_digon) {
    Digraph D; D.init(n1 + n2);
    auto add = [&](int u, int v, bool non) {
        if (non && uniform_real_distribution<double>(0, 1)(rng) < p_non) return;
        if (allow_digon && (rng() % 10 == 0)) { D.add_arc(u, v); D.add_arc(v, u); }
        else if (rng() & 1) D.add_arc(u, v);
        else D.add_arc(v, u);
    };
    for (int i = 0; i < n1; ++i) for (int j = i + 1; j < n1; ++j) add(i, j, false);
    for (int i = n1; i < n1 + n2; ++i) for (int j = i + 1; j < n1 + n2; ++j) add(i, j, false);
    for (int i = 0; i < n1; ++i) for (int j = n1; j < n1 + n2; ++j) add(i, j, true);
    D.finalize();
    return D;
}

int main() {
    for (int n : {7, 8, 9, 10, 11, 12, 13, 14, 15, 16}) {
        double best_val = 1.0;
        Digraph best_D;
        uint32_t best_T = 0;
        vector<double> best_w;
        long long evals = 0;

        int restarts = (n <= 12 ? 60 : 35);
        int steps = (n <= 12 ? 2500 : 1800);

        for (int r = 0; r < restarts; ++r) {
            int n1 = max(2, n / 2 - 1 + (int)(r % 3));
            Digraph D = rand_cobip(n1, n - n1, 0.35 + 0.1 * (r % 4), (r % 5 == 0));
            QKInfo info = analyze(D);
            vector<double> cw; uint32_t cT;
            double cval = eval_focus_0(D, info, cw, cT);
            evals++;
            if (cval < best_val) { best_val = cval; best_D = D; best_T = cT; best_w = cw; }

            double temp = 0.04;
            for (int st = 0; st < steps; ++st) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                int state = (r % 5 == 0) ? (rng() % 4) : (rng() % 3); // 0: u->v, 1: v->u, 2: non, 3: digon
                D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                if (state == 0) D2.add_arc(u, v);
                else if (state == 1) D2.add_arc(v, u);
                else if (state == 3) { D2.add_arc(u, v); D2.add_arc(v, u); }
                D2.finalize();
                if (!D2.alpha_le_2()) continue;

                QKInfo info2 = analyze(D2);
                vector<double> w2; uint32_t T2;
                double val2 = eval_focus_0(D2, info2, w2, T2);
                evals++;

                if (val2 < cval || uniform_real_distribution<double>(0, 1)(rng) < exp((cval - val2) / temp)) {
                    D = D2; cval = val2; cw = w2; cT = T2;
                    if (cval < best_val) {
                        best_val = cval; best_D = D; best_T = cT; best_w = cw;
                        if (best_val < 0.5 - 1e-6) break;
                    }
                }
                temp *= 0.9985;
            }
            if (best_val < 0.5 - 1e-6) break;
        }
        cout << "n=" << n << " evals=" << evals << " best_HA=" << fixed << setprecision(6) << best_val
             << " T=" << best_T << " sc=" << best_D.is_sc() << "\n" << flush;
        if (best_val < 0.5 - 1e-6) {
            cout << "!!! COUNTEREXAMPLE TO HA FOUND AT n=" << n << " val=" << best_val << " !!!\n";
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
