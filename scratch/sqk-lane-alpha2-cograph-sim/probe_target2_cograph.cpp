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
    vector<uint32_t> all_qks() const {
        vector<uint32_t> qks;
        uint32_t all = mask_all();
        auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t allowed) -> void {
            if (!allowed) {
                if (cur && Npp(cur) == all) qks.push_back(cur);
                return;
            }
            int u = __builtin_ctz(allowed);
            uint32_t rest = allowed & ~(1u << u);
            self(self, u + 1, cur, rest);
            self(self, u + 1, cur | (1u << u), rest & ~(out[u] | in[u]));
        };
        dfs(dfs, 0, 0, all);
        return qks;
    }
};

pair<Digraph, int> gen_cograph_join(int n, mt19937& rng, bool allow_digons) {
    vector<vector<bool>> adj(n, vector<bool>(n, false));
    auto build = [&](auto&& self, int l, int r, int force_op) -> void {
        int len = r - l;
        if (len <= 1) return;
        int mid = l + uniform_int_distribution<int>(1, len - 1)(rng);
        int op = (force_op >= 0) ? force_op : uniform_int_distribution<int>(0, 1)(rng);
        self(self, l, mid, -1);
        self(self, mid, r, -1);
        if (op == 1) {
            for (int i = l; i < mid; i++)
                for (int j = mid; j < r; j++)
                    adj[i][j] = adj[j][i] = true;
        }
    };
    int n1 = uniform_int_distribution<int>(1, n - 1)(rng);
    build(build, 0, n1, -1);
    build(build, n1, n, -1);
    for (int i = 0; i < n1; i++)
        for (int j = n1; j < n; j++)
            adj[i][j] = adj[j][i] = true;

    Digraph H(n);
    double p_digon = allow_digons ? uniform_real_distribution<double>(0.0, 0.25)(rng) : 0.0;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (!adj[i][j]) continue;
            double r = uniform_real_distribution<double>(0.0, 1.0)(rng);
            if (r < p_digon) { H.add_arc(i, j); H.add_arc(j, i); }
            else if (uniform_int_distribution<int>(0, 1)(rng)) H.add_arc(i, j);
            else H.add_arc(j, i);
        }
    }
    return {H, n1};
}

double solve_game_val(const vector<vector<double>>& A) {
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
    return (opt > 1e-12) ? (1.0 / opt - shift) : -1e9;
}

int main() {
    mt19937 rng(777);
    int tested = 0;
    int fail_lift_wlqk = 0;
    double min_lift_wlqk = 1e9;

    for (int n = 4; n <= 11; n++) {
        int trials = (n <= 8) ? 1500 : 500;
        for (int t = 0; t < trials; t++) {
            bool dig = (t % 2 == 1);
            auto [H, n1] = gen_cograph_join(n, rng, dig);
            tested++;
            uint32_t mask1 = (1u << n1) - 1u;
            uint32_t mask2 = H.mask_all() & ~mask1;

            auto get_induced_qks = [&](uint32_t submask) -> vector<uint32_t> {
                vector<int> verts;
                for (int i = 0; i < n; i++) if ((submask >> i) & 1u) verts.push_back(i);
                int m = verts.size();
                Digraph S(m);
                for (int i = 0; i < m; i++)
                    for (int j = 0; j < m; j++)
                        if (H.has_arc(verts[i], verts[j])) S.add_arc(i, j);
                auto sqks = S.all_qks();
                vector<uint32_t> res;
                for (uint32_t q : sqks) {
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
                auto qks_mine = get_induced_qks(mine);
                for (uint32_t q : qks_mine) {
                    uint32_t n1_mine = H.Nplus_closed(q) & mine;
                    uint32_t wstar = other & ~H.Nplus_closed(n1_mine);
                    if (wstar == 0) {
                        flift.insert(q);
                    } else {
                        auto qstars = get_induced_qks(wstar);
                        for (uint32_t qs : qstars) flift.insert(qs);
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
            double val = solve_game_val(A);
            min_lift_wlqk = min(min_lift_wlqk, val);
            if (val < 0.5 - 1e-7) fail_lift_wlqk++;
        }
    }
    cout << "=== Target 2 Diagnostics (Cograph Join-Complement Lift) ===\n";
    cout << "tested=" << tested << " fail_lift_wlqk=" << fail_lift_wlqk
         << " min_lift_wlqk=" << fixed << setprecision(6) << min_lift_wlqk << "\n";
    return 0;
}
