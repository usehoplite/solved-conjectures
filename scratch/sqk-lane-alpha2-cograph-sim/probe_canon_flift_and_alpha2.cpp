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
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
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

double solve_game_val(const vector<vector<double>>& A) {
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

// Canonical join components = connected components of complement graph
vector<uint32_t> canon_join_parts(const Digraph& H) {
    int n = H.n;
    vector<bool> vis(n, false);
    vector<uint32_t> parts;
    for (int i = 0; i < n; i++) {
        if (vis[i]) continue;
        uint32_t mask = 0;
        queue<int> q;
        q.push(i); vis[i] = true;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            mask |= (1u << u);
            for (int v = 0; v < n; v++) {
                if (!vis[v] && !H.has_arc(u, v) && !H.has_arc(v, u)) {
                    vis[v] = true; q.push(v);
                }
            }
        }
        parts.push_back(mask);
    }
    return parts;
}

void test_canon_flift() {
    mt19937 rng(888);
    int tested = 0, fail = 0;
    double min_val = 1e9;
    for (int n = 4; n <= 11; n++) {
        int trials = (n <= 8) ? 2000 : 800;
        for (int t = 0; t < trials; t++) {
            bool dig = (t % 2 == 1);
            vector<vector<bool>> adj(n, vector<bool>(n, false));
            auto build = [&](auto&& self, int l, int r, int fop) -> void {
                int len = r - l;
                if (len <= 1) return;
                int mid = l + uniform_int_distribution<int>(1, len - 1)(rng);
                int op = (fop >= 0) ? fop : uniform_int_distribution<int>(0, 1)(rng);
                self(self, l, mid, -1); self(self, mid, r, -1);
                if (op == 1) for (int i = l; i < mid; i++) for (int j = mid; j < r; j++) adj[i][j] = adj[j][i] = true;
            };
            build(build, 0, n, 1);
            Digraph H(n);
            double p_digon = dig ? uniform_real_distribution<double>(0.0, 0.25)(rng) : 0.0;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (!adj[i][j]) continue;
                double r = uniform_real_distribution<double>(0.0, 1.0)(rng);
                if (r < p_digon) { H.add_arc(i, j); H.add_arc(j, i); }
                else if (uniform_int_distribution<int>(0, 1)(rng)) H.add_arc(i, j);
                else H.add_arc(j, i);
            }
            auto parts = canon_join_parts(H);
            if (parts.size() < 2) continue;
            tested++;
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
            for (uint32_t pmask : parts) {
                uint32_t other = H.mask_all() & ~pmask;
                for (uint32_t q : get_induced_qks(pmask)) {
                    if (H.Npp(q) == H.mask_all()) {
                        flift.insert(q);
                    } else {
                        uint32_t wstar = other & ~H.Nplus_closed(H.Nplus_closed(q) & pmask);
                        if (wstar) for (uint32_t qs : get_induced_qks(wstar)) flift.insert(qs);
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
            min_val = min(min_val, val);
            if (val < 0.5 - 1e-7) {
                fail++;
                if (fail == 1) {
                    cout << "First canon F_lift fail at n=" << n << " parts=" << parts.size() << " val=" << val << "\n";
                }
            }
        }
    }
    cout << "=== Canonical F_lift on Cographs ===\n";
    cout << "tested=" << tested << " fail=" << fail << " min_val=" << fixed << setprecision(6) << min_val << "\n";
}

// Check n=6,7 for S_ok counterexamples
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

void search_small_sok_ce() {
    mt19937 rng(2028);
    for (int n : {6, 7}) {
        double best = 1e9;
        Digraph bestD(n);
        for (int restart = 0; restart < 40; restart++) {
            bool dig = (restart % 3 == 0);
            vector<uint32_t> non_adj(n, 0);
            Digraph cur(n);
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if ((non_adj[i] & non_adj[j]) == 0 && uniform_real_distribution<double>(0,1)(rng) < 0.4) {
                    non_adj[i] |= (1u << j); non_adj[j] |= (1u << i);
                } else {
                    if (uniform_int_distribution<int>(0,1)(rng)) cur.add_arc(i, j);
                    else cur.add_arc(j, i);
                }
            }
            double cv = eval_rect_lp(cur);
            if (cv < best) { best = cv; bestD = cur; }
            double T = 0.05;
            for (int step = 0; step < 1200; step++) {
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
                double nv = eval_rect_lp(nxt);
                if (nv < best) { best = nv; bestD = nxt; }
                if (nv <= cv || uniform_real_distribution<double>(0,1)(rng) < exp(-(nv - cv) / max(T, 1e-6))) {
                    cur = nxt; cv = nv;
                }
            }
        }
        cout << "S_ok SA at n=" << n << ": best=" << fixed << setprecision(6) << best << "\n";
        if (best < 0.5 - 1e-7) {
            for (int i = 0; i < n; i++) {
                cout << "  " << i << " ->";
                for (int j = 0; j < n; j++) if (bestD.has_arc(i, j)) cout << " " << j;
                cout << "\n";
            }
        }
    }
}

int main() {
    test_canon_flift();
    search_small_sok_ce();
    return 0;
}
