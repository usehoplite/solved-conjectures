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
        uint32_t res = S;
        uint32_t tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    uint32_t Npp(uint32_t S) const {
        return Nplus_closed(Nplus_closed(S));
    }
    bool is_indep(uint32_t S) const {
        uint32_t tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if (out[u] & S) return false;
        }
        return true;
    }
    bool is_qk(uint32_t S) const {
        return is_indep(S) && (Npp(S) == mask_all());
    }
    uint32_t M(int u) const {
        return mask_all() & ~(out[u] | in[u] | (1u << u));
    }
    uint32_t B(int u) const {
        return mask_all() & ~Npp(1u << u);
    }
};

struct LPRes {
    double val;
    vector<double> x;
    vector<double> w;
};

LPRes solve_matrix_game(const vector<vector<double>>& A) {
    int m = (int)A.size();
    int k = (int)A[0].size();
    double min_a = 1e18;
    for (int i = 0; i < m; i++)
        for (int j = 0; j < k; j++)
            min_a = min(min_a, A[i][j]);
    double shift = (min_a <= 0.0) ? (-min_a + 1.0) : 0.0;

    int rows = k + 1;
    int cols = m + k + 1;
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
        int enter = -1;
        double best_neg = -EPS;
        for (int c = 0; c < cols - 1; c++) {
            if (T[k][c] < best_neg) {
                best_neg = T[k][c];
                enter = c;
            }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_ratio = 1e18;
        for (int r = 0; r < k; r++) {
            if (T[r][enter] > EPS) {
                double ratio = T[r][cols - 1] / T[r][enter];
                if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && basis[r] < basis[leave])) {
                    best_ratio = ratio;
                    leave = r;
                }
            }
        }
        if (leave == -1) break;
        double piv = T[leave][enter];
        for (int c = 0; c < cols; c++) T[leave][c] /= piv;
        for (int r = 0; r < rows; r++) {
            if (r == leave) continue;
            double f = T[r][enter];
            if (fabs(f) > 1e-15) {
                for (int c = 0; c < cols; c++) T[r][c] -= f * T[leave][c];
            }
        }
        basis[leave] = enter;
    }
    double opt = T[k][cols - 1];
    vector<double> z(m, 0.0);
    for (int r = 0; r < k; r++) {
        if (basis[r] < m) z[basis[r]] = max(0.0, T[r][cols - 1]);
    }
    vector<double> y(k, 0.0);
    for (int j = 0; j < k; j++) {
        y[j] = max(0.0, T[k][m + j]);
    }
    LPRes res;
    res.val = (opt > 1e-12) ? (1.0 / opt - shift) : -1e9;
    res.x.resize(k);
    res.w.resize(m);
    double sy = accumulate(y.begin(), y.end(), 0.0);
    double sz = accumulate(z.begin(), z.end(), 0.0);
    for (int j = 0; j < k; j++) res.x[j] = (sy > 0) ? y[j] / sy : 0.0;
    for (int i = 0; i < m; i++) res.w[i] = (sz > 0) ? z[i] / sz : 0.0;
    return res;
}

vector<int> compute_Sok(const Digraph& D) {
    vector<int> sok;
    for (int u = 0; u < D.n; u++) {
        uint32_t Mu = D.M(u);
        uint32_t Bu = D.B(u);
        if (Bu == 0) {
            sok.push_back(u);
            continue;
        }
        if (Mu == 0) continue;
        vector<int> m_list, mqk_list;
        for (int x = 0; x < D.n; x++) {
            if ((Mu >> x) & 1u) {
                m_list.push_back(x);
                if ((Bu & ~D.Npp(1u << x)) == 0) {
                    mqk_list.push_back(x);
                }
            }
        }
        if (mqk_list.empty()) continue;
        int rm = m_list.size(), cm = mqk_list.size();
        vector<vector<double>> A(rm, vector<double>(cm, 0.0));
        for (int i = 0; i < rm; i++) {
            int y = m_list[i];
            for (int j = 0; j < cm; j++) {
                int x = mqk_list[j];
                if (x == y || D.has_arc(x, y)) A[i][j] = 1.0;
            }
        }
        auto res = solve_matrix_game(A);
        if (res.val >= 0.5 - 1e-9) sok.push_back(u);
    }
    return sok;
}

Digraph gen_alpha2(int n, mt19937& rng, bool allow_digons) {
    vector<uint32_t> non_adj(n, 0);
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    double p_non = uniform_real_distribution<double>(0.15, 0.85)(rng);
    for (auto [u, v] : pairs) {
        if (uniform_real_distribution<double>(0.0, 1.0)(rng) < p_non) {
            if ((non_adj[u] & non_adj[v]) == 0) {
                non_adj[u] |= (1u << v);
                non_adj[v] |= (1u << u);
            }
        }
    }
    Digraph D(n);
    double p_digon = allow_digons ? uniform_real_distribution<double>(0.0, 0.4)(rng) : 0.0;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if ((non_adj[i] >> j) & 1u) continue;
            double r = uniform_real_distribution<double>(0.0, 1.0)(rng);
            if (r < p_digon) {
                D.add_arc(i, j);
                D.add_arc(j, i);
            } else if (uniform_int_distribution<int>(0, 1)(rng)) {
                D.add_arc(i, j);
            } else {
                D.add_arc(j, i);
            }
        }
    }
    return D;
}

int main() {
    mt19937 rng(42);
    int tested = 0;
    int has_not_sok = 0;
    int ustar_not_sok = 0;
    int ustar_not_sok_and_max_b_lt_half = 0;
    int ustar_not_sok_and_max_b_lt_ustar = 0;
    int not_sok_has_no_b_in_sok = 0;
    int not_sok_cycle_in_B = 0;
    int sok_empty = 0;
    int delete_u_breaks_sok_subset = 0;
    double min_rect_val = 1e9;
    int tight_cnt = 0;

    for (int n = 5; n <= 12; n++) {
        int trials = (n <= 9) ? 3000 : 1500;
        for (int t = 0; t < trials; t++) {
            bool dig = (t % 2 == 1);
            Digraph D = gen_alpha2(n, rng, dig);
            auto sok = compute_Sok(D);
            tested++;
            if (sok.empty()) { sok_empty++; continue; }
            vector<bool> in_sok(n, false);
            for (int u : sok) in_sok[u] = true;
            if ((int)sok.size() == n) continue;
            has_not_sok++;

            vector<int> not_sok;
            for (int u = 0; u < n; u++) if (!in_sok[u]) not_sok.push_back(u);
            for (int u : not_sok) {
                uint32_t Bu = D.B(u);
                bool found_sok_b = false;
                for (int b = 0; b < n; b++) {
                    if (((Bu >> b) & 1u) && in_sok[b]) found_sok_b = true;
                }
                if (!found_sok_b) not_sok_has_no_b_in_sok++;
            }
            bool has_cyc = false;
            vector<int> color(n, 0);
            auto dfs_cyc = [&](auto&& self, int u) -> void {
                color[u] = 1;
                uint32_t Bu = D.B(u);
                for (int b = 0; b < n; b++) {
                    if (!in_sok[b] && ((Bu >> b) & 1u)) {
                        if (color[b] == 1) has_cyc = true;
                        else if (color[b] == 0) self(self, b);
                    }
                }
                color[u] = 2;
            };
            for (int u : not_sok) if (color[u] == 0) dfs_cyc(dfs_cyc, u);
            if (has_cyc) not_sok_cycle_in_B++;

            int k = sok.size();
            vector<vector<double>> A(n, vector<double>(k, 0.0));
            for (int v = 0; v < n; v++) {
                for (int j = 0; j < k; j++) {
                    int u = sok[j];
                    if (v == u || D.has_arc(u, v)) A[v][j] = 1.0;
                    else if (!D.has_arc(v, u)) A[v][j] = 0.5;
                }
            }
            auto res = solve_matrix_game(A);
            if (res.val < min_rect_val) min_rect_val = res.val;
            if (res.val < 0.505) tight_cnt++;

            auto Phi = [&](int u) {
                double s = 0.0;
                for (int v = 0; v < n; v++) {
                    if (v == u || D.has_arc(u, v)) s += res.w[v];
                    else if (!D.has_arc(v, u)) s += 0.5 * res.w[v];
                }
                return s;
            };
            int ustar = 0;
            double best_phi = -1.0;
            for (int u = 0; u < n; u++) {
                double p = Phi(u);
                if (p > best_phi) { best_phi = p; ustar = u; }
            }
            if (!in_sok[ustar]) {
                ustar_not_sok++;
                double max_b = -1.0;
                uint32_t Bu = D.B(ustar);
                for (int b = 0; b < n; b++) {
                    if ((Bu >> b) & 1u) max_b = max(max_b, Phi(b));
                }
                if (max_b < 0.5 - 1e-7) ustar_not_sok_and_max_b_lt_half++;
                if (max_b < best_phi - 1e-7) ustar_not_sok_and_max_b_lt_ustar++;
            }

            if (t < 300) {
                int u = not_sok[0];
                Digraph D2(n - 1);
                vector<int> mp(n, -1), inv(n - 1);
                int idx = 0;
                for (int i = 0; i < n; i++) if (i != u) { mp[i] = idx; inv[idx] = i; idx++; }
                for (int i = 0; i < n; i++) if (i != u)
                    for (int j = 0; j < n; j++) if (j != u && D.has_arc(i, j))
                        D2.add_arc(mp[i], mp[j]);
                auto sok2 = compute_Sok(D2);
                for (int x : sok2) {
                    if (!in_sok[inv[x]]) {
                        delete_u_breaks_sok_subset++;
                        break;
                    }
                }
            }
        }
    }

    cout << "=== Target 1 Diagnostics (alpha <= 2) ===\n";
    cout << "tested=" << tested << " has_not_sok=" << has_not_sok << " sok_empty=" << sok_empty << "\n";
    cout << "min_rect_val=" << fixed << setprecision(6) << min_rect_val << " tight(<0.505)=" << tight_cnt << "\n";
    cout << "not_sok_has_no_b_in_sok=" << not_sok_has_no_b_in_sok << "\n";
    cout << "not_sok_cycle_in_B=" << not_sok_cycle_in_B << "\n";
    cout << "ustar_not_sok=" << ustar_not_sok << "\n";
    cout << "  of which max_{b in B(u*)} Phi(b) < 0.5: " << ustar_not_sok_and_max_b_lt_half << "\n";
    cout << "  of which max_{b in B(u*)} Phi(b) < Phi(u*): " << ustar_not_sok_and_max_b_lt_ustar << "\n";
    cout << "delete_u_breaks_sok_subset=" << delete_u_breaks_sok_subset << "\n";
    return 0;
}
