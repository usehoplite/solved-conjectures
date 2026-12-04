#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t closed_out(uint32_t mask) const {
        uint32_t s = mask, tmp = mask;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; s |= out[u]; }
        return s;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        auto reach = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u;
            queue<int> q; q.push(0);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                uint32_t nb = adj[u] & ~vis;
                while (nb) {
                    int v = __builtin_ctz(nb); nb &= nb - 1;
                    vis |= (1u << v); q.push(v);
                }
            }
            return vis == ((1u << n) - 1);
        };
        return reach(out) && reach(in);
    }
};

static vector<uint32_t> enumerate_qks(const Digraph& D) {
    int n = D.n;
    if (n == 0) return {0};
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> qks;
    vector<uint32_t> sym(n, 0);
    for (int i = 0; i < n; ++i) sym[i] = D.out[i] | D.in[i] | (1u << i);
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t avail) {
        uint32_t n1 = D.closed_out(cur);
        uint32_t n2 = D.closed_out(n1);
        if (n2 == full) qks.push_back(cur);
        uint32_t rem = avail;
        while (rem) {
            int u = __builtin_ctz(rem); rem &= rem - 1;
            if (u < idx) continue;
            dfs(u + 1, cur | (1u << u), rem & ~sym[u]);
        }
    };
    dfs(0, 0, full);
    return qks;
}

pair<double, vector<double>> solve_lp_with_dual(const vector<vector<double>>& A) {
    int m = A.size(); if (m == 0) return {1.0, {}};
    int k = A[0].size(); if (k == 0) return {-1e9, {}};
    int rows = k, cols = m;
    vector<vector<double>> T(rows + 1, vector<double>(cols + 1, 0.0));
    for (int j = 0; j < k; ++j) {
        for (int i = 0; i < m; ++i) T[j][i] = A[i][j] + 2.0;
        T[j][cols] = 1.0;
    }
    for (int i = 0; i < m; ++i) T[rows][i] = -1.0;
    vector<int> basis(rows, -1);
    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; ++iter) {
        int col = -1; double best = -EPS;
        for (int i = 0; i < cols; ++i) if (T[rows][i] < best) { best = T[rows][i]; col = i; }
        if (col == -1) break;
        int row = -1; double min_ratio = 1e100;
        for (int j = 0; j < rows; ++j) if (T[j][col] > EPS) {
            double ratio = T[j][cols] / T[j][col];
            if (ratio < min_ratio - EPS) { min_ratio = ratio; row = j; }
        }
        if (row == -1) return {-1e9, {}};
        basis[row] = col;
        double piv = T[row][col];
        for (int i = 0; i <= cols; ++i) T[row][i] /= piv;
        for (int j = 0; j <= rows; ++j) if (j != row) {
            double f = T[j][col]; if (fabs(f) < 1e-14) continue;
            for (int i = 0; i <= cols; ++i) T[j][i] -= f * T[row][i];
        }
    }
    double val = T[rows][cols];
    if (val <= 1e-12) return {-1e9, {}};
    vector<double> x(m, 0.0);
    for (int j = 0; j < rows; ++j) if (basis[j] >= 0 && basis[j] < m) x[basis[j]] = T[j][cols] / val;
    return {1.0 / val - 2.0, x};
}

mt19937 rng(314159);

int main() {
    cout << "=== TEST 1: Tight Depth-3 SC Cographs (NO Out-Kernel, beta_strong = 0.5) ===\n";
    int found = 0;
    for (int t = 0; t < 5000 && found < 5; ++t) {
        int n = (t % 2 == 0) ? 6 : 7;
        Digraph D(n);
        vector<pair<int,int>> edges;
        if (n == 6) {
            edges = {{0,1}, {3,4}};
            for (int u : {0,1,2}) for (int v : {3,4,5}) edges.push_back({u, v});
        } else {
            edges = {{0,1}, {2,3}, {4,5}};
            for (int u : {0,1,2,3}) for (int v : {4,5,6}) edges.push_back({u, v});
        }
        for (auto [u, v] : edges) {
            if (rng() % 2 == 0) D.add_arc(u, v); else D.add_arc(v, u);
        }
        if (!D.is_sc()) continue;
        uint32_t full = (1u << n) - 1;
        auto qks = enumerate_qks(D);
        bool has_ok = false;
        for (uint32_t q : qks) if (D.closed_out(q) == full) has_ok = true;
        if (has_ok) continue;
        vector<vector<double>> A(2 * n, vector<double>(qks.size(), 0.0));
        for (size_t j = 0; j < qks.size(); ++j) {
            uint32_t q = qks[j], n1 = D.closed_out(q);
            for (int v = 0; v < n; ++v) {
                A[v][j] = ((n1 >> v) & 1u) ? 1.0 : 0.0;
                A[n + v][j] = ((q >> v) & 1u) ? 0.0 : 1.0;
            }
        }
        auto [beta, x] = solve_lp_with_dual(A);
        if (beta < 0.5 + 1e-4) {
            found++;
            cout << "\nTight depth-3 SC cograph #" << found << " (n=" << n << ", beta=" << beta << ", #qks=" << qks.size() << "):\n";
            cout << "  Dual w: ";
            for (int v = 0; v < n; ++v) cout << fixed << setprecision(3) << x[v] << " ";
            cout << "\n  Dual c: ";
            for (int v = 0; v < n; ++v) cout << fixed << setprecision(3) << x[n+v] << " ";
            cout << "\n  QKs: ";
            for (uint32_t q : qks) {
                cout << "{";
                for (int v = 0; v < n; ++v) if ((q >> v) & 1u) cout << v;
                cout << "} ";
            }
            cout << "\n";
        }
    }
    if (found == 0) cout << "None found with NO out-kernel and beta = 0.5 in 5000 trials!\n";

    cout << "\n=== TEST 2: Min beta_strong on Depth-3 SC Cographs WITHOUT Out-Kernel ===\n";
    double min_b_nook = 1e9;
    int nook_cnt = 0;
    for (int t = 0; t < 10000; ++t) {
        int n = 6 + (t % 3);
        Digraph D(n);
        vector<pair<int,int>> edges;
        if (n == 6) {
            edges = {{0,1}, {3,4}};
            for (int u : {0,1,2}) for (int v : {3,4,5}) edges.push_back({u, v});
        } else if (n == 7) {
            edges = {{0,1}, {2,3}, {4,5}};
            for (int u : {0,1,2,3}) for (int v : {4,5,6}) edges.push_back({u, v});
        } else {
            edges = {{0,1}, {2,3}, {4,5}, {6,7}};
            for (int u : {0,1,2,3}) for (int v : {4,5,6,7}) edges.push_back({u, v});
        }
        for (auto [u, v] : edges) {
            if (rng() % 2 == 0) D.add_arc(u, v); else D.add_arc(v, u);
        }
        if (!D.is_sc()) continue;
        uint32_t full = (1u << n) - 1;
        auto qks = enumerate_qks(D);
        bool has_ok = false;
        for (uint32_t q : qks) if (D.closed_out(q) == full) has_ok = true;
        if (has_ok) continue;
        nook_cnt++;
        vector<vector<double>> A(2 * n, vector<double>(qks.size(), 0.0));
        for (size_t j = 0; j < qks.size(); ++j) {
            uint32_t q = qks[j], n1 = D.closed_out(q);
            for (int v = 0; v < n; ++v) {
                A[v][j] = ((n1 >> v) & 1u) ? 1.0 : 0.0;
                A[n + v][j] = ((q >> v) & 1u) ? 0.0 : 1.0;
            }
        }
        auto [beta, x] = solve_lp_with_dual(A);
        if (beta < min_b_nook) min_b_nook = beta;
    }
    cout << "nook_cnt=" << nook_cnt << ", min_beta_strong_without_ok=" << min_b_nook << "\n";
    return 0;
}
