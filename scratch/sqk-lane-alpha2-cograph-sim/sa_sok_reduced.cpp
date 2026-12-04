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
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t mask_all() const { return (n == 32) ? ~0u : ((1u << n) - 1u); }
    uint32_t Nplus_closed(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    uint32_t Npp(uint32_t S) const { return Nplus_closed(Nplus_closed(S)); }
    uint32_t M(int u) const { return mask_all() & ~(out[u] | in[u] | (1u << u)); }
    uint32_t B(int u) const { return mask_all() & ~Npp(1u << u); }
    bool is_alpha_le_2() const {
        for (int u = 0; u < n; u++) {
            uint32_t Mu = M(u), tmp = Mu;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                if (M(v) & Mu) return false;
            }
        }
        return true;
    }
    bool has_bcovered_deletion() const {
        for (int u = 0; u < n; u++) {
            uint32_t Bu = B(u), Mu = M(u);
            uint32_t tmp = Bu;
            while (tmp) {
                int b = __builtin_ctz(tmp); tmp &= tmp - 1;
                uint32_t nb_closed = in[b] | (1u << b);
                if ((nb_closed & Mu) == 0) return true;
            }
        }
        return false;
    }
};

double solve_game_val(const vector<vector<double>>& A) {
    if (A.empty() || A[0].empty()) return -1.0;
    int m = A.size(), k = A[0].size();
    double min_a = 1e18;
    for (int i = 0; i < m; i++)
        for (int j = 0; j < k; j++)
            min_a = min(min_a, A[i][j]);
    double shift = (min_a <= 0.0) ? (-min_a + 1.0) : 0.0;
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
    for (int iter = 0; iter < 4000; iter++) {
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

vector<int> compute_Sok(const Digraph& D) {
    vector<int> sok;
    for (int u = 0; u < D.n; u++) {
        uint32_t Mu = D.M(u), Bu = D.B(u);
        if (Bu == 0) { sok.push_back(u); continue; }
        if (Mu == 0) continue;
        vector<int> m_list, mqk_list;
        for (int x = 0; x < D.n; x++) {
            if ((Mu >> x) & 1u) {
                m_list.push_back(x);
                if ((Bu & ~D.Npp(1u << x)) == 0) mqk_list.push_back(x);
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
        if (solve_game_val(A) >= 0.5 - 1e-9) sok.push_back(u);
    }
    return sok;
}

double eval_rect_lp(const Digraph& D) {
    auto sok = compute_Sok(D);
    if (sok.empty()) return -1.0;
    int n = D.n, k = sok.size();
    vector<vector<double>> A(n, vector<double>(k, 0.0));
    for (int v = 0; v < n; v++)
        for (int j = 0; j < k; j++) {
            int u = sok[j];
            if (v == u || D.has_arc(u, v)) A[v][j] = 1.0;
            else if (!D.has_arc(v, u)) A[v][j] = 0.5;
        }
    return solve_game_val(A);
}

Digraph gen_alpha2(int n, mt19937& rng, bool allow_digons) {
    vector<uint32_t> non_adj(n, 0);
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    double p_non = uniform_real_distribution<double>(0.2, 0.9)(rng);
    for (auto [u, v] : pairs) {
        if (uniform_real_distribution<double>(0, 1)(rng) < p_non && (non_adj[u] & non_adj[v]) == 0) {
            non_adj[u] |= (1u << v); non_adj[v] |= (1u << u);
        }
    }
    Digraph D(n);
    double p_digon = allow_digons ? uniform_real_distribution<double>(0, 0.25)(rng) : 0.0;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        if ((non_adj[i] >> j) & 1u) continue;
        double r = uniform_real_distribution<double>(0, 1)(rng);
        if (r < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
        else if (uniform_int_distribution<int>(0, 1)(rng)) D.add_arc(i, j);
        else D.add_arc(j, i);
    }
    return D;
}

int main() {
    mt19937 rng(7777);
    double best_irred = 1e9;
    int evals = 0, irred_evals = 0, ce_irred = 0;
    for (int n : {7, 8, 9, 10, 11, 12}) {
        for (int restart = 0; restart < 30; restart++) {
            bool dig = (restart % 3 == 0);
            Digraph cur = gen_alpha2(n, rng, dig);
            double cv = eval_rect_lp(cur) + (cur.has_bcovered_deletion() ? 0.08 : 0.0);
            double T = 0.05;
            for (int step = 0; step < 1000; step++) {
                T *= 0.996;
                int u = uniform_int_distribution<int>(0, n - 1)(rng);
                int v = uniform_int_distribution<int>(0, n - 2)(rng);
                if (v >= u) v++;
                Digraph nxt = cur;
                bool uv = cur.has_arc(u, v), vu = cur.has_arc(v, u);
                int c = uniform_int_distribution<int>(0, dig ? 3 : 2)(rng);
                nxt.rem_arc(u, v); nxt.rem_arc(v, u);
                if (c == 1) nxt.add_arc(u, v);
                else if (c == 2) nxt.add_arc(v, u);
                else if (c == 3) { nxt.add_arc(u, v); nxt.add_arc(v, u); }
                if (c == 0 && (uv || vu) && !nxt.is_alpha_le_2()) continue;
                double raw = eval_rect_lp(nxt);
                bool has_del = nxt.has_bcovered_deletion();
                evals++;
                if (!has_del) {
                    irred_evals++;
                    if (raw < best_irred) best_irred = raw;
                    if (raw < 0.5 - 1e-7) {
                        ce_irred++;
                        cout << "!!! IRREDUCIBLE S_ok CE at n=" << n << " val=" << fixed << setprecision(6) << raw << " !!!\n";
                        auto sok = compute_Sok(nxt);
                        cout << "Sok:"; for (int x : sok) cout << " " << x; cout << "\n";
                        for (int i = 0; i < n; i++) {
                            cout << "  " << i << " ->";
                            for (int j = 0; j < n; j++) if (nxt.has_arc(i, j)) cout << " " << j;
                            cout << "\n";
                        }
                        return 0;
                    }
                }
                double nv = raw + (has_del ? 0.08 : 0.0);
                if (nv <= cv || uniform_real_distribution<double>(0, 1)(rng) < exp(-(nv - cv) / max(T, 1e-6))) {
                    cur = nxt; cv = nv;
                }
            }
        }
    }
    cout << "Done: evals=" << evals << " irred_evals=" << irred_evals
         << " ce_irred=" << ce_irred << " best_irred=" << fixed << setprecision(6) << best_irred << "\n";
    return 0;
}
