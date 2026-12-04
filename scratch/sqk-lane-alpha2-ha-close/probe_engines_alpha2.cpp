#include <bits/stdc++.h>
using namespace std;

static mt19937_64 rng(20261204555ULL);

struct Digraph {
    int n;
    uint32_t out[32], in[32], nonadj[32];
    void init(int n_) { n = n_; for (int i = 0; i < n; ++i) out[i] = in[i] = nonadj[i] = 0; }
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    void finalize() {
        uint32_t all = (1u << n) - 1;
        for (int i = 0; i < n; ++i) nonadj[i] = all & ~(out[i] | in[i] | (1u << i));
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

vector<uint32_t> get_qks_induced(const Digraph& D, uint32_t S) {
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if (S & (1u << i)) verts.push_back(i);
    uint32_t B[32];
    vector<uint32_t> qks;
    for (int u : verts) {
        uint32_t np = (D.out[u] & S) | (1u << u), npp = np;
        uint32_t x = D.out[u] & S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; npp |= (D.out[v] & S); }
        B[u] = S & ~npp;
        if (B[u] == 0) qks.push_back(1u << u);
    }
    for (size_t i = 0; i < verts.size(); ++i) {
        int u = verts[i];
        for (size_t j = i + 1; j < verts.size(); ++j) {
            int v = verts[j];
            if ((D.nonadj[u] & (1u << v)) && (B[u] & B[v]) == 0) {
                qks.push_back((1u << u) | (1u << v));
            }
        }
    }
    return qks;
}

uint32_t cov_of(const Digraph& D, uint32_t Q, uint32_t S) {
    uint32_t c = 0;
    uint32_t m = Q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; c |= (D.out[u] | (1u << u)); }
    return c & S;
}

// Test Engine 1 (Adversarial Chvatal-Lovasz Pivot):
// Given (D, w), for each pivot v in V:
//   Let H = V \ N+[v].
//   Consider ALL Q' in Q(H) with w(N+_H[Q']) >= (1/2) * w(H).
//   For each such Q', let Q = (Q' hits N-(v)) ? Q' : (Q' | {v}).
//   Pivot v is "SAFE" if EVERY such Q' lifts to w(N+_D[Q]) >= 1/2!
//   Pivot v is "WEAK-SAFE" if SOME such Q' lifts to w(N+_D[Q]) >= 1/2!
// Check if EVERY (D, w) has at least one SAFE pivot v!

Digraph rand_cobip(int n1, int n2, double p_non, bool digon) {
    Digraph D; D.init(n1 + n2);
    auto add = [&](int u, int v, bool non) {
        if (non && uniform_real_distribution<double>(0, 1)(rng) < p_non) return;
        if (digon && (rng() % 8 == 0)) { D.add_arc(u, v); D.add_arc(v, u); }
        else if (rng() & 1) D.add_arc(u, v);
        else D.add_arc(v, u);
    };
    for (int i = 0; i < n1; ++i) for (int j = i + 1; j < n1; ++j) add(i, j, false);
    for (int i = n1; i < n1 + n2; ++i) for (int j = i + 1; j < n1 + n2; ++j) add(i, j, false);
    for (int i = 0; i < n1; ++i) for (int j = n1; j < n1 + n2; ++j) add(i, j, true);
    D.finalize();
    return D;
}

Digraph rand_alpha2(int n, double p_del, bool digon) {
    Digraph D; D.init(n);
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    uint32_t nonadj[32] = {0};
    for (auto [u, v] : pairs) {
        if ((nonadj[u] & nonadj[v]) == 0 && uniform_real_distribution<double>(0, 1)(rng) < p_del) {
            nonadj[u] |= (1u << v); nonadj[v] |= (1u << u);
        } else {
            if (digon && (rng() % 8 == 0)) { D.add_arc(u, v); D.add_arc(v, u); }
            else if (rng() & 1) D.add_arc(u, v);
            else D.add_arc(v, u);
        }
    }
    D.finalize();
    return D;
}

int main() {
    long long tested = 0, fail_safe_pivot = 0, fail_weak_pivot = 0;
    long long fail_min_out_pivot = 0; // pivot v = argmin_v (w(N+(v)) - w(v))
    double min_best_safe = 1.0;

    for (int trial = 0; trial < 8000; ++trial) {
        int n = 7 + (trial % 6); // 7..12
        bool cb = (trial % 2 == 0);
        Digraph D = cb ? rand_cobip(n/2, n - n/2, 0.35, (trial % 6 == 0))
                       : rand_alpha2(n, 0.35, (trial % 6 == 0));
        uint32_t all = (1u << n) - 1;
        auto qks = get_qks_induced(D, all);
        vector<vector<double>> A;
        for (uint32_t q : qks) {
            uint32_t c = cov_of(D, q, all);
            vector<double> row(n, 0.0);
            for (int x = 0; x < n; ++x) if (c & (1u << x)) row[x] = 1.0;
            A.push_back(move(row));
        }
        auto wlqk = solve_minmax(A, n);

        for (int wmode = 0; wmode < 2; ++wmode) {
            vector<double> w(n);
            if (wmode == 0) w = wlqk.w;
            else {
                double s = 0;
                for (int i = 0; i < n; ++i) { w[i] = -log(uniform_real_distribution<double>(1e-9, 1.0)(rng)); s += w[i]; }
                for (int i = 0; i < n; ++i) w[i] /= s;
            }
            tested++;

            double best_safe_val = 0.0;
            bool has_weak = false;
            int best_v_diff = 0;
            double min_diff = 1e9;

            for (int v = 0; v < n; ++v) {
                uint32_t npv = D.out[v] | (1u << v);
                double w_out = 0;
                for (int x = 0; x < n; ++x) if (D.out[v] & (1u << x)) w_out += w[x];
                if (w_out - w[v] < min_diff) { min_diff = w_out - w[v]; best_v_diff = v; }

                uint32_t H = all & ~npv;
                if (H == 0) {
                    // v is a dominating vertex! {v} covers all!
                    best_safe_val = 1.0;
                    has_weak = true;
                    continue;
                }
                double wH = 0;
                for (int x = 0; x < n; ++x) if (H & (1u << x)) wH += w[x];
                auto hqks = get_qks_induced(D, H);
                double worst_lift = 1.0;
                double best_lift = 0.0;
                bool any_good = false;
                for (uint32_t qp : hqks) {
                    uint32_t ch = cov_of(D, qp, H);
                    double wch = 0;
                    for (int x = 0; x < n; ++x) if (ch & (1u << x)) wch += w[x];
                    if (wch >= 0.5 * wH - 1e-9) {
                        any_good = true;
                        uint32_t Q = (qp & D.in[v]) ? qp : (qp | (1u << v));
                        uint32_t cD = cov_of(D, Q, all);
                        double wcD = 0;
                        for (int x = 0; x < n; ++x) if (cD & (1u << x)) wcD += w[x];
                        worst_lift = min(worst_lift, wcD);
                        best_lift = max(best_lift, wcD);
                    }
                }
                if (any_good) {
                    best_safe_val = max(best_safe_val, worst_lift);
                    if (best_lift >= 0.5 - 1e-7) has_weak = true;
                }
            }
            min_best_safe = min(min_best_safe, best_safe_val);
            if (best_safe_val < 0.5 - 1e-6) fail_safe_pivot++;
            if (!has_weak) fail_weak_pivot++;

            // Check best_v_diff specifically
            int v = best_v_diff;
            uint32_t H = all & ~(D.out[v] | (1u << v));
            if (H != 0) {
                double wH = 0;
                for (int x = 0; x < n; ++x) if (H & (1u << x)) wH += w[x];
                auto hqks = get_qks_induced(D, H);
                double worst_lift = 1.0;
                for (uint32_t qp : hqks) {
                    uint32_t ch = cov_of(D, qp, H);
                    double wch = 0;
                    for (int x = 0; x < n; ++x) if (ch & (1u << x)) wch += w[x];
                    if (wch >= 0.5 * wH - 1e-9) {
                        uint32_t Q = (qp & D.in[v]) ? qp : (qp | (1u << v));
                        uint32_t cD = cov_of(D, Q, all);
                        double wcD = 0;
                        for (int x = 0; x < n; ++x) if (cD & (1u << x)) wcD += w[x];
                        worst_lift = min(worst_lift, wcD);
                    }
                }
                if (worst_lift < 0.5 - 1e-6) fail_min_out_pivot++;
            }
        }
    }
    cout << "tested=" << tested << "\n";
    cout << "CL safe pivot (exists v where EVERY >=1/2 QK of D-N+[v] lifts to >=1/2): fails=" << fail_safe_pivot
         << " min=" << fixed << setprecision(6) << min_best_safe << "\n";
    cout << "CL weak pivot (exists v where SOME >=1/2 QK of D-N+[v] lifts to >=1/2):  fails=" << fail_weak_pivot << "\n";
    cout << "CL min(w(N+(v))-w(v)) pivot safe: fails=" << fail_min_out_pivot << "\n";
    return 0;
}
