#include <bits/stdc++.h>
using namespace std;

static mt19937_64 rng(12120261204ULL);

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
    uint32_t Npp[32], B[32], Mqk[32];
    bool is_king[32];
    vector<pair<int,int>> qks;
    vector<uint32_t> qk_cov;
};

QKInfo analyze(const Digraph& D) {
    QKInfo info;
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int u = 0; u < n; ++u) {
        uint32_t np = D.out[u] | (1u << u);
        uint32_t npp = np;
        uint32_t x = D.out[u];
        while (x) { int v = __builtin_ctz(x); x &= x - 1; npp |= D.out[v]; }
        info.Npp[u] = npp;
        info.B[u] = all & ~npp;
        info.is_king[u] = (info.B[u] == 0);
        info.Mqk[u] = 0;
        if (info.is_king[u]) { info.qks.push_back({u, -1}); info.qk_cov.push_back(np); }
    }
    for (int u = 0; u < n; ++u) {
        uint32_t m = D.nonadj[u];
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if (v > u && (info.B[u] & info.B[v]) == 0) {
                info.Mqk[u] |= (1u << v); info.Mqk[v] |= (1u << u);
                info.qks.push_back({u, v});
                info.qk_cov.push_back(D.out[u] | (1u << u) | D.out[v] | (1u << v));
            }
        }
    }
    return info;
}

// Compute kings of induced subdigraph D[S]
uint32_t kings_of(const Digraph& D, uint32_t S) {
    uint32_t K = 0;
    uint32_t m = S;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        uint32_t np = (D.out[u] & S) | (1u << u);
        uint32_t npp = np;
        uint32_t x = D.out[u] & S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; npp |= (D.out[v] & S); }
        if ((S & ~npp) == 0) K |= (1u << u);
    }
    return K;
}

// For a given (D, w), find I* maximizing (w(N+[I]), |N+[I]|).
// Test:
// M1: Is I* already a QK, OR exists k in K(B(I*)) with Phi_w(k) >= 1/2?
// M2: Is I* already a QK, OR exists k in B(I*) with Phi_w(k) >= 1/2?
// M3: Does EVERY king k of D[B(I*)] lie in S_ok(D)?
// M4: Does there exist a vertex u with w(N+[u]) + w(M(u)) >= 1/2 AND Phi_w(u) >= 1/2?
// M5: Co-bipartite: for V = K1 u K2, let p1 = bipartisan of K1, p2 = bipartisan of K2.
//     Check if exists Q in Q(D) containing a king of D[K1] or a king of D[K2] with w(N+[Q]) >= 1/2!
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
    long long tested = 0, not_qk_Istar = 0;
    long long fail_M1 = 0, fail_M2 = 0, fail_M5_cobip = 0, fail_M6_anyking = 0;
    double min_M1 = 1.0, min_M2 = 1.0, min_M5 = 1.0;
    // Also test M7: on co-bipartite V = K1 u K2, does Plain WLQK >= 1/2 hold using ONLY
    // QKs that intersect (Kings(K1) u Kings(K2))?
    long long cobip_tested = 0, fail_M7_cobip_LP = 0;
    double min_M7 = 1.0;

    for (int trial = 0; trial < 12000; ++trial) {
        int n = 7 + (trial % 7); // 7..13
        bool is_cb = (trial % 2 == 0);
        int n1 = n / 2;
        Digraph D = is_cb ? rand_cobip(n1, n - n1, 0.35 + 0.3 * ((trial / 2) % 3) / 2.0, (trial % 6 == 0))
                          : rand_alpha2(n, 0.35, (trial % 6 == 0));
        QKInfo info = analyze(D);

        // Solve full Plain WLQK LP to get adversarial w*!
        vector<vector<double>> A;
        for (size_t i = 0; i < info.qks.size(); ++i) {
            vector<double> row(n, 0.0);
            for (int x = 0; x < n; ++x) if (info.qk_cov[i] & (1u << x)) row[x] = 1.0;
            A.push_back(move(row));
        }
        auto wlqk = solve_minmax(A, n);

        // Test M7 on co-bipartite (exact LP restricted to QKs intersecting Kings(K1) u Kings(K2))
        if (is_cb) {
            cobip_tested++;
            uint32_t K1 = (1u << n1) - 1;
            uint32_t K2 = ((1u << n) - 1) ^ K1;
            uint32_t kk = kings_of(D, K1) | kings_of(D, K2);
            vector<vector<double>> A7;
            for (size_t i = 0; i < info.qks.size(); ++i) {
                int u = info.qks[i].first, v = info.qks[i].second;
                if ((kk & (1u << u)) || (v != -1 && (kk & (1u << v)))) {
                    vector<double> row(n, 0.0);
                    for (int x = 0; x < n; ++x) if (info.qk_cov[i] & (1u << x)) row[x] = 1.0;
                    A7.push_back(move(row));
                }
            }
            auto r7 = solve_minmax(A7, n);
            min_M7 = min(min_M7, r7.val);
            if (r7.val < 0.5 - 1e-6) fail_M7_cobip_LP++;
        }

        // Test M1, M2 on BOTH w* (adversarial) and a random Dirichlet-like weight
        for (int wmode = 0; wmode < 2; ++wmode) {
            vector<double> w(n);
            if (wmode == 0) w = wlqk.w;
            else {
                double s = 0;
                for (int i = 0; i < n; ++i) { w[i] = -log(uniform_real_distribution<double>(1e-9, 1.0)(rng)); s += w[i]; }
                for (int i = 0; i < n; ++i) w[i] /= s;
            }
            tested++;

            // Find I* maximizing (w(N+[I]), |N+[I]|)
            double best_w = -1; int best_cnt = -1;
            uint32_t best_B = 0;
            auto consider = [&](uint32_t cov, uint32_t Bmask) {
                double sw = 0; int cnt = __builtin_popcount(cov);
                for (int x = 0; x < n; ++x) if (cov & (1u << x)) sw += w[x];
                if (sw > best_w + 1e-12 || (fabs(sw - best_w) <= 1e-12 && cnt > best_cnt)) {
                    best_w = sw; best_cnt = cnt; best_B = Bmask;
                }
            };
            for (int u = 0; u < n; ++u) consider(D.out[u] | (1u << u), info.B[u]);
            for (int u = 0; u < n; ++u) {
                uint32_t m = D.nonadj[u];
                while (m) {
                    int v = __builtin_ctz(m); m &= m - 1;
                    if (v > u) consider(D.out[u] | (1u << u) | D.out[v] | (1u << v), info.B[u] & info.B[v]);
                }
            }
            if (best_B == 0) continue; // I* is already a QK!
            not_qk_Istar++;

            // Compute Phi_w(u) for all u
            vector<double> phi(n, 0.0);
            for (size_t i = 0; i < info.qks.size(); ++i) {
                double sw = 0;
                for (int x = 0; x < n; ++x) if (info.qk_cov[i] & (1u << x)) sw += w[x];
                int u = info.qks[i].first, v = info.qks[i].second;
                phi[u] = max(phi[u], sw);
                if (v != -1) phi[v] = max(phi[v], sw);
            }
            uint32_t KB = kings_of(D, best_B);
            double m1 = 0, m2 = 0;
            for (int x = 0; x < n; ++x) {
                if (KB & (1u << x)) m1 = max(m1, phi[x]);
                if (best_B & (1u << x)) m2 = max(m2, phi[x]);
            }
            min_M1 = min(min_M1, m1);
            min_M2 = min(min_M2, m2);
            if (m1 < 0.5 - 1e-6) fail_M1++;
            if (m2 < 0.5 - 1e-6) fail_M2++;
        }
    }
    cout << "tested=" << tested << " not_qk_Istar=" << not_qk_Istar << "\n";
    cout << "M1 (exists k in Kings(B(I*)) with Phi_w(k)>=1/2): fails=" << fail_M1 << " min=" << fixed << setprecision(6) << min_M1 << "\n";
    cout << "M2 (exists k in B(I*) with Phi_w(k)>=1/2):        fails=" << fail_M2 << " min=" << min_M2 << "\n";
    cout << "M7 (cobip LP restricted to QKs hitting Kings(K1) u Kings(K2)): tested=" << cobip_tested
         << " fails=" << fail_M7_cobip_LP << " min=" << min_M7 << "\n";
    return 0;
}
