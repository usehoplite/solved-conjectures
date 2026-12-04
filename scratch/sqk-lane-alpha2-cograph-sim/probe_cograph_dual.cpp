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
    int num_sources() const {
        int s = 0;
        for (int i = 0; i < n; i++) if (in[i] == 0) s++;
        return s;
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

// Solve Sim*(H) feasibility / max t:
// max t s.t. sum_j A[v][j] x_j >= t (for v=0..n-1), sum_j |Q_j| x_j <= (n + s)/2, sum_j x_j = 1, x_j >= 0.
// Equivalently, check max t via binary search or direct LP.
// Actually, let's check Plain WLQK >= 1/2 AND Sim*(H) using a simple 2-phase simplex for general LP,
// or even simpler: for Sim*(H), let c_j = (n + s)/2 - |Q_j|. We want x in Delta_k with A x >= 1/2 and c^T x >= 0.
// That's a feasibility LP: max t s.t. A x >= t * 1 AND (0.5 + c^T x / n) >= t?
// Better: max t s.t. (2 * A[v][j]) x_j >= t (want t >= 1) AND (1 + c_j / n) x_j >= t? Wait: if c^T x >= 0 then 1 + c^T x / n >= 1!
// YES!! Put row n as: M[n][j] = 0.5 + ((n + s)/2.0 - |Q_j|) / (2.0 * n).
// Then M x >= 0.5 * 1  <==>  A x >= 0.5 * 1  AND  sum |Q_j| x_j <= (n + s)/2 !!
// BRILLIANT! That reduces Sim*(H) to a single matrix game!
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
    for (int iter = 0; iter < 6000; iter++) {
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

// Check if a cograph H = D1 bowtie D2 has a Stronger Sim*(H) where we ONLY use QKs of size <= (n+s)/2? No, check full Sim*(H).
// Also check: what if H = D1 bowtie D2 with |D1| > n/2 and EVERY b in D2 has an in-neighbor in D1?
// In Lane 105 Thm 1.1 (depth-2, D1 = I_a), we got a QK Q0 <= D1 of size <= |D2| by picking one in-neighbor in D1 per b in D2!
// WAIT A SECOND!! In a general cograph join H = D1 bowtie D2, does D1 ALWAYS contain a QK of H of size <= (|D1|+s(D1))/2 OR <= |D2|?
// Let's test if Plain WLQK >= 1/2 ALWAYS holds on cographs AND if Sim*(H) ALWAYS holds on cographs!
pair<Digraph, vector<vector<bool>>> gen_cograph(int n, mt19937& rng, bool allow_digons) {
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
    build(build, 0, n, 1); // root is join
    Digraph H(n);
    double p_digon = allow_digons ? uniform_real_distribution<double>(0.0, 0.2)(rng) : 0.0;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (!adj[i][j]) continue;
            double r = uniform_real_distribution<double>(0.0, 1.0)(rng);
            if (r < p_digon) { H.add_arc(i, j); H.add_arc(j, i); }
            else if (uniform_int_distribution<int>(0, 1)(rng)) H.add_arc(i, j);
            else H.add_arc(j, i);
        }
    }
    return {H, adj};
}

double eval_simstar(const Digraph& H) {
    auto qks = H.all_qks();
    if (qks.empty()) return -1.0;
    int n = H.n, k = qks.size(), s = H.num_sources();
    vector<vector<double>> A(n + 1, vector<double>(k, 0.0));
    for (int j = 0; j < k; j++) {
        uint32_t cov = H.Nplus_closed(qks[j]);
        for (int v = 0; v < n; v++) if ((cov >> v) & 1u) A[v][j] = 1.0;
        int qsz = __builtin_popcount(qks[j]);
        A[n][j] = 0.5 + ((n + s) / 2.0 - qsz) / (2.0 * n);
    }
    return solve_game_val(A);
}

// Also check: for a source-free cograph join H = D1 bowtie D2 where |D1| > n/2,
// does there ALWAYS exist a distribution lambda in Delta(Q(H)) with E[|Q|] <= n/2?
// Even better: test if EVERY cograph (even with sources!) satisfies Sim*(H) under SA!
int main() {
    mt19937 rng(2027);
    double best_simstar = 1e9;
    int ce = 0, evals = 0;
    for (int n : {5, 6, 7, 8, 9, 10}) {
        for (int restart = 0; restart < 20; restart++) {
            bool dig = (restart % 3 == 0);
            auto [cur, adj] = gen_cograph(n, rng, dig);
            vector<pair<int,int>> edges;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (adj[i][j]) edges.push_back({i, j});
            if (edges.empty()) continue;
            double cur_val = eval_simstar(cur);
            evals++;
            best_simstar = min(best_simstar, cur_val);
            double T = 0.03;
            for (int step = 0; step < 300; step++) {
                T *= 0.99;
                auto [u, v] = edges[uniform_int_distribution<int>(0, (int)edges.size() - 1)(rng)];
                Digraph nxt = cur;
                nxt.rem_arc(u, v); nxt.rem_arc(v, u);
                int c = uniform_int_distribution<int>(0, dig ? 2 : 1)(rng);
                if (c == 0) nxt.add_arc(u, v);
                else if (c == 1) nxt.add_arc(v, u);
                else { nxt.add_arc(u, v); nxt.add_arc(v, u); }
                double nxt_val = eval_simstar(nxt);
                evals++;
                if (nxt_val < 0.5 - 1e-7) {
                    ce++;
                    cout << "!!! Sim*(H) CE at n=" << n << " val=" << nxt_val << " !!!\n";
                    return 0;
                }
                best_simstar = min(best_simstar, nxt_val);
                if (nxt_val <= cur_val || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-(nxt_val - cur_val) / max(T, 1e-6))) {
                    cur = nxt; cur_val = nxt_val;
                }
            }
        }
    }
    cout << "=== Target 2 Sim*(H) SA ===\n";
    cout << "evals=" << evals << " ce=" << ce << " best_simstar=" << fixed << setprecision(6) << best_simstar << "\n";
    return 0;
}
