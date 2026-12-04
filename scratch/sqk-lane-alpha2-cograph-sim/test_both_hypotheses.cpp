#include <bits/stdc++.h>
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
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t mask_all() const { return (n == 32) ? ~0u : ((1u << n) - 1u); }
    uint32_t Nplus_closed(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    uint32_t Npp(uint32_t S) const { return Nplus_closed(Nplus_closed(S)); }
    uint32_t M(int u) const { return mask_all() & ~(out[u] | in[u] | (1u << u)); }
    uint32_t B(uint32_t S) const { return mask_all() & ~Npp(S); }
    vector<uint32_t> all_qks() const {
        vector<uint32_t> qks;
        uint32_t all = mask_all();
        auto dfs = [&](auto&& self, uint32_t cur, uint32_t allowed) -> void {
            if (!allowed) {
                if (cur && Npp(cur) == all) qks.push_back(cur);
                return;
            }
            int u = __builtin_ctz(allowed);
            uint32_t rest = allowed & ~(1u << u);
            self(self, cur, rest);
            self(self, cur | (1u << u), rest & ~(out[u] | in[u]));
        };
        dfs(dfs, 0, all);
        return qks;
    }
};

struct LPRes { double val; vector<double> x, w; };

LPRes solve_matrix_game(const vector<vector<double>>& A) {
    int m = A.size(), k = A[0].size();
    double shift = 1.0;
    int rows = k + 1, cols = m + k + 1;
    vector<vector<double>> T(rows, vector<double>(cols, 0.0));
    vector<int> basis(k);
    for (int j = 0; j < k; j++) {
        for (int i = 0; i < m; i++) T[j][i] = A[i][j] + shift;
        T[j][m + j] = 1.0;
        T[j][cols - 1] = 1.0;
        basis[j] = m + j;
    }
    for (int i = 0; i < m; i++) T[k][i] = -1.0;
    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; iter++) {
        int enter = -1; double best_neg = -EPS;
        for (int c = 0; c < cols - 1; c++) if (T[k][c] < best_neg) { best_neg = T[k][c]; enter = c; }
        if (enter == -1) break;
        int leave = -1; double best_ratio = 1e18;
        for (int r = 0; r < k; r++) {
            if (T[r][enter] > EPS) {
                double ratio = T[r][cols - 1] / T[r][enter];
                if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && basis[r] < basis[leave])) {
                    best_ratio = ratio; leave = r;
                }
            }
        }
        if (leave == -1) break;
        double piv = T[leave][enter];
        for (int c = 0; c < cols; c++) T[leave][c] /= piv;
        for (int r = 0; r < rows; r++) {
            if (r == leave) continue;
            double f = T[r][enter];
            if (fabs(f) > 1e-15) for (int c = 0; c < cols; c++) T[r][c] -= f * T[leave][c];
        }
        basis[leave] = enter;
    }
    double opt = T[k][cols - 1];
    vector<double> z(m, 0.0), y(k, 0.0);
    for (int r = 0; r < k; r++) if (basis[r] < m) z[basis[r]] = max(0.0, T[r][cols - 1]);
    for (int j = 0; j < k; j++) y[j] = max(0.0, T[k][m + j]);
    LPRes res;
    res.val = (opt > 1e-12) ? (1.0 / opt - shift) : -1e9;
    res.x.resize(k); res.w.resize(m);
    double sy = accumulate(y.begin(), y.end(), 0.0);
    double sz = accumulate(z.begin(), z.end(), 0.0);
    for (int j = 0; j < k; j++) res.x[j] = (sy > 0) ? y[j] / sy : 0.0;
    for (int i = 0; i < m; i++) res.w[i] = (sz > 0) ? z[i] / sz : 0.0;
    return res;
}

void test_corrected_flift() {
    mt19937 rng(777);
    int tested = 0, fail = 0;
    double min_val = 1e9;
    for (int n = 4; n <= 11; n++) {
        int trials = (n <= 8) ? 1500 : 500;
        for (int t = 0; t < trials; t++) {
            bool dig = (t % 2 == 1);
            vector<vector<bool>> adj(n, vector<bool>(n, false));
            auto build = [&](auto&& self, int l, int r) -> void {
                int len = r - l;
                if (len <= 1) return;
                int mid = l + uniform_int_distribution<int>(1, len - 1)(rng);
                int op = uniform_int_distribution<int>(0, 1)(rng);
                self(self, l, mid); self(self, mid, r);
                if (op == 1) for (int i = l; i < mid; i++) for (int j = mid; j < r; j++) adj[i][j] = adj[j][i] = true;
            };
            int n1 = uniform_int_distribution<int>(1, n - 1)(rng);
            build(build, 0, n1); build(build, n1, n);
            for (int i = 0; i < n1; i++) for (int j = n1; j < n; j++) adj[i][j] = adj[j][i] = true;
            Digraph H(n);
            double p_digon = dig ? uniform_real_distribution<double>(0.0, 0.25)(rng) : 0.0;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (!adj[i][j]) continue;
                double r = uniform_real_distribution<double>(0.0, 1.0)(rng);
                if (r < p_digon) { H.add_arc(i, j); H.add_arc(j, i); }
                else if (uniform_int_distribution<int>(0, 1)(rng)) H.add_arc(i, j);
                else H.add_arc(j, i);
            }
            tested++;
            uint32_t mask1 = (1u << n1) - 1u, mask2 = H.mask_all() & ~mask1;
            auto get_induced_qks = [&](uint32_t submask) -> vector<uint32_t> {
                vector<int> verts;
                for (int i = 0; i < n; i++) if ((submask >> i) & 1u) verts.push_back(i);
                int m = verts.size();
                Digraph S(m);
                for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) if (H.has_arc(verts[i], verts[j])) S.add_arc(i, j);
                vector<uint32_t> res;
                for (uint32_t q : S.all_qks()) {
                    uint32_t mq = 0;
                    for (int i = 0; i < m; i++) if ((q >> i) & 1u) mq |= (1u << verts[i]);
                    res.push_back(mq);
                }
                return res;
            };
            set<uint32_t> flift;
            for (int side = 0; side < 2; side++) {
                uint32_t mine = (side == 0) ? mask1 : mask2;
                uint32_t other = (side == 0) ? mask2 : mask1;
                for (uint32_t q : get_induced_qks(mine)) {
                    if (H.B(q) == 0) {
                        flift.insert(q);
                    } else {
                        uint32_t wstar = other & ~H.Nplus_closed(H.Nplus_closed(q) & mine);
                        // Note: wstar is always nonempty when H.B(q) != 0 since B(q) <= wstar!
                        for (uint32_t qs : get_induced_qks(wstar)) flift.insert(qs);
                    }
                }
            }
            vector<uint32_t> qlist(flift.begin(), flift.end());
            int k = qlist.size();
            vector<vector<double>> A(n, vector<double>(k, 0.0));
            for (int j = 0; j < k; j++) {
                uint32_t cov = H.Nplus_closed(qlist[j]);
                for (int v = 0; v < n; v++) if ((cov >> v) & 1u) A[v][j] = 1.0;
            }
            double val = solve_matrix_game(A).val;
            min_val = min(min_val, val);
            if (val < 0.5 - 1e-7) fail++;
        }
    }
    cout << "=== Corrected F_lift on Cographs ===\n";
    cout << "tested=" << tested << " fail=" << fail << " min_val=" << fixed << setprecision(6) << min_val << "\n";
}

int main() {
    test_corrected_flift();
    return 0;
}
