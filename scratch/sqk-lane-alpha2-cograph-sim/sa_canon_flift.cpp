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
    if (A.empty() || A[0].empty()) return -1.0;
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

vector<uint32_t> canon_join_parts(const Digraph& H) {
    int n = H.n;
    vector<bool> vis(n, false);
    vector<uint32_t> parts;
    for (int i = 0; i < n; i++) {
        if (vis[i]) continue;
        uint32_t mask = 0;
        queue<int> q; q.push(i); vis[i] = true;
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

pair<double, double> eval_pure_and_lift(const Digraph& H, const vector<uint32_t>& parts) {
    int n = H.n;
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
    set<uint32_t> fpure, flift;
    for (uint32_t pmask : parts) {
        uint32_t other = H.mask_all() & ~pmask;
        for (uint32_t q : get_induced_qks(pmask)) {
            if (H.Npp(q) == H.mask_all()) {
                fpure.insert(q);
                flift.insert(q);
            } else {
                uint32_t wstar = other & ~H.Nplus_closed(H.Nplus_closed(q) & pmask);
                if (wstar) for (uint32_t qs : get_induced_qks(wstar)) flift.insert(qs);
            }
        }
    }
    auto eval_set = [&](const set<uint32_t>& S) {
        if (S.empty()) return -1.0;
        vector<uint32_t> qlist(S.begin(), S.end());
        int k = qlist.size();
        vector<vector<double>> A(n, vector<double>(k, 0.0));
        for (int j = 0; j < k; j++) {
            uint32_t cov = H.Nplus_closed(qlist[j]);
            for (int v = 0; v < n; v++) if ((cov >> v) & 1u) A[v][j] = 1.0;
        }
        return solve_game_val(A);
    };
    return {eval_set(fpure), eval_set(flift)};
}

int main() {
    mt19937 rng(9999);
    int pure_fail = 0, lift_fail = 0, evals = 0;
    double min_pure = 1e9, min_lift = 1e9;
    bool printed_pure = false, printed_lift = false;

    for (int n : {5, 6, 7, 8, 9, 10}) {
        for (int restart = 0; restart < 20; restart++) {
            bool dig = (restart % 3 == 0);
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
            Digraph cur(n);
            vector<pair<int,int>> edges;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (!adj[i][j]) continue;
                edges.push_back({i, j});
                if (uniform_int_distribution<int>(0, 1)(rng)) cur.add_arc(i, j);
                else cur.add_arc(j, i);
            }
            auto parts = canon_join_parts(cur);
            if (parts.size() < 2) continue;
            auto [vp, vl] = eval_pure_and_lift(cur, parts);
            evals++;
            min_pure = min(min_pure, vp); min_lift = min(min_lift, vl);
            double cur_v = vl;
            double T = 0.04;
            for (int step = 0; step < 300; step++) {
                T *= 0.99;
                auto [u, v] = edges[uniform_int_distribution<int>(0, (int)edges.size() - 1)(rng)];
                Digraph nxt = cur;
                nxt.rem_arc(u, v); nxt.rem_arc(v, u);
                int c = uniform_int_distribution<int>(0, dig ? 2 : 1)(rng);
                if (c == 0) nxt.add_arc(u, v);
                else if (c == 1) nxt.add_arc(v, u);
                else { nxt.add_arc(u, v); nxt.add_arc(v, u); }
                auto [nvp, nvl] = eval_pure_and_lift(nxt, parts);
                evals++;
                min_pure = min(min_pure, nvp); min_lift = min(min_lift, nvl);
                if (nvp < 0.5 - 1e-7) {
                    pure_fail++;
                    if (!printed_pure) {
                        printed_pure = true;
                        cout << "FIRST F_pure_canon FAIL at n=" << n << " val=" << nvp << " (lift=" << nvl << ")\n";
                    }
                }
                if (nvl < 0.5 - 1e-7) {
                    lift_fail++;
                    if (!printed_lift) {
                        printed_lift = true;
                        cout << "FIRST F_canon_lift FAIL at n=" << n << " val=" << nvl << "\n";
                        for (int i = 0; i < n; i++) {
                            cout << "  " << i << " ->";
                            for (int j = 0; j < n; j++) if (nxt.has_arc(i, j)) cout << " " << j;
                            cout << "\n";
                        }
                    }
                }
                if (nvl <= cur_v || uniform_real_distribution<double>(0, 1)(rng) < exp(-(nvl - cur_v) / max(T, 1e-6))) {
                    cur = nxt; cur_v = nvl;
                }
            }
        }
    }
    cout << "SA done: evals=" << evals << " pure_fail=" << pure_fail << " (min=" << min_pure
         << ") lift_fail=" << lift_fail << " (min=" << min_lift << ")\n";
    return 0;
}
