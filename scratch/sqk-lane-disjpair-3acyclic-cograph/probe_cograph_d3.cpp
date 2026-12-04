#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 20; i++) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt;
        }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt;
        }
        return vis == ((1u << n) - 1u);
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[u]; }
        return res;
    }
    bool is_qk(uint32_t Q) const {
        uint32_t tmp = Q, n1 = Q;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (out[u] & Q) return false;
            n1 |= out[u];
        }
        uint32_t n2 = n1, d1 = n1 & ~Q;
        while (d1) { int u = __builtin_ctz(d1); d1 &= d1 - 1; n2 |= out[u]; }
        return n2 == ((1u << n) - 1u);
    }
};

void enum_qks_rec(const Digraph& D, int idx, uint32_t Q, uint32_t forbidden, vector<uint32_t>& qks) {
    if (idx == D.n) {
        if (Q != 0 && D.is_qk(Q)) qks.push_back(Q);
        return;
    }
    enum_qks_rec(D, idx + 1, Q, forbidden, qks);
    if (!((forbidden >> idx) & 1u)) {
        uint32_t nf = forbidden | D.out[idx] | D.in[idx] | (1u << idx);
        enum_qks_rec(D, idx + 1, Q | (1u << idx), nf, qks);
    }
}

vector<uint32_t> get_qks(const Digraph& D) {
    vector<uint32_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);
    return qks;
}

double solve_maxmin_lp(int n, const vector<vector<double>>& cols) {
    int m = (int)cols.size();
    if (m == 0) return 0.0;
    for (int i = 0; i < n; i++) {
        bool ok = false;
        for (int j = 0; j < m; j++) if (cols[j][i] > 1e-12) { ok = true; break; }
        if (!ok) return 0.0;
    }
    vector<int> active;
    vector<uint8_t> in_active(m, 0);
    for (int i = 0; i < n; i++) {
        int best = 0;
        for (int j = 1; j < m; j++) if (cols[j][i] > cols[best][i]) best = j;
        if (!in_active[best]) { in_active[best] = 1; active.push_back(best); }
    }
    vector<double> y(n, 0.0);
    for (int iter = 0; iter < 200; iter++) {
        int r = (int)active.size();
        vector<vector<double>> T(r + 1, vector<double>(n + 1, 0.0));
        vector<int> basis(r), nonbasis(n);
        for (int i = 0; i < r; i++) {
            basis[i] = n + i;
            for (int j = 0; j < n; j++) T[i][j] = cols[active[i]][j];
            T[i][n] = 1.0;
        }
        for (int j = 0; j < n; j++) { nonbasis[j] = j; T[r][j] = 1.0; }
        for (int piv = 0; piv < 2000; piv++) {
            int enter = -1; double best_c = 1e-11;
            for (int j = 0; j < n; j++) if (T[r][j] > best_c) { best_c = T[r][j]; enter = j; }
            if (enter == -1) break;
            int leave = -1; double min_ratio = 1e100;
            for (int i = 0; i < r; i++) {
                if (T[i][enter] > 1e-11) {
                    double ratio = T[i][n] / T[i][enter];
                    if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && (leave == -1 || basis[i] < basis[leave]))) {
                        min_ratio = ratio; leave = i;
                    }
                }
            }
            if (leave == -1) break;
            double inv = 1.0 / T[leave][enter];
            for (int j = 0; j <= n; j++) if (j != enter) T[leave][j] *= inv;
            T[leave][enter] = inv;
            for (int i = 0; i <= r; i++) {
                if (i == leave) continue;
                double factor = T[i][enter];
                if (fabs(factor) < 1e-15) continue;
                for (int j = 0; j <= n; j++) if (j != enter) T[i][j] -= factor * T[leave][j];
                T[i][enter] = -factor * inv;
            }
            swap(basis[leave], nonbasis[enter]);
        }
        fill(y.begin(), y.end(), 0.0);
        for (int i = 0; i < r; i++) if (basis[i] < n) y[basis[i]] = max(0.0, T[i][n]);
        int worst_j = -1; double worst_val = 1.0 + 1e-9;
        for (int j = 0; j < m; j++) {
            if (in_active[j]) continue;
            double dot = 0.0;
            for (int i = 0; i < n; i++) dot += cols[j][i] * y[i];
            if (dot > worst_val) { worst_val = dot; worst_j = j; }
        }
        if (worst_j == -1) break;
        in_active[worst_j] = 1; active.push_back(worst_j);
    }
    double sum_y = 0.0;
    for (double v : y) sum_y += v;
    return (sum_y > 1e-12) ? (1.0 / sum_y) : 0.0;
}

void gen_cograph_rec(int l, int r, bool want_join, vector<vector<int>>& adj, mt19937& rng) {
    int len = r - l;
    if (len <= 1) return;
    int mid = l + 1 + (rng() % (len - 1));
    if (want_join) {
        for (int u = l; u < mid; u++)
            for (int v = mid; v < r; v++)
                adj[u][v] = adj[v][u] = 1;
    }
    gen_cograph_rec(l, mid, !want_join, adj, rng);
    gen_cograph_rec(mid, r, !want_join, adj, rng);
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(777);

    int total_sc = 0, neither_indep = 0;
    int both_sides_have_qk = 0, one_side_empty_qk = 0;
    int cross_pair_pass = 0, full_dp_pass = 0;
    double min_cross_dp = 1.0, min_full_dp = 1.0;

    for (int trial = 0; trial < 5000; trial++) {
        int n = 5 + (trial % 7);
        int n1 = 2 + (rng() % (n - 3));
        vector<vector<int>> adj(n, vector<int>(n, 0));
        for (int u = 0; u < n1; u++)
            for (int v = n1; v < n; v++)
                adj[u][v] = adj[v][u] = 1;
        gen_cograph_rec(0, n1, rng() % 2, adj, rng);
        gen_cograph_rec(n1, n, rng() % 2, adj, rng);

        Digraph D(n);
        bool allow_digons = (trial % 3 == 0);
        for (int u = 0; u < n; u++) {
            for (int v = u + 1; v < n; v++) {
                if (!adj[u][v]) continue;
                int r = rng() % (allow_digons ? 5 : 2);
                if (r == 0) D.add_arc(u, v);
                else if (r == 1) D.add_arc(v, u);
                else if (r == 2) { D.add_arc(u, v); D.add_arc(v, u); }
                else if (r == 3) D.add_arc(u, v);
                else D.add_arc(v, u);
            }
        }
        if (!D.is_sc()) continue;
        total_sc++;

        bool v1_ind = true, v2_ind = true;
        for (int u = 0; u < n1; u++)
            for (int v = u + 1; v < n1; v++)
                if (adj[u][v]) v1_ind = false;
        for (int u = n1; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if (adj[u][v]) v2_ind = false;
        if (!v1_ind && !v2_ind) neither_indep++;

        auto qks = get_qks(D);
        uint32_t m1 = (1u << n1) - 1u;
        uint32_t m2 = ((1u << n) - 1u) ^ m1;
        vector<uint32_t> q1, q2;
        for (uint32_t Q : qks) {
            if ((Q & m2) == 0) q1.push_back(Q);
            else if ((Q & m1) == 0) q2.push_back(Q);
        }
        if (!q1.empty() && !q2.empty()) {
            both_sides_have_qk++;
            vector<vector<double>> cols;
            for (uint32_t a : q1) {
                uint32_t ca = D.closed_out(a);
                for (uint32_t b : q2) {
                    uint32_t cb = D.closed_out(b);
                    vector<double> col(n);
                    for (int v = 0; v < n; v++)
                        col[v] = 0.5 * (((ca >> v) & 1u) + ((cb >> v) & 1u));
                    cols.push_back(move(col));
                }
            }
            double val = solve_maxmin_lp(n, cols);
            if (val >= 0.5 - 1e-7) cross_pair_pass++;
            if (val < min_cross_dp) {
                min_cross_dp = val;
                if (val < 0.5 - 1e-6) {
                    cout << "Cross-pair DP < 0.5: val=" << val << " n=" << n << " n1=" << n1
                         << " |q1|=" << q1.size() << " |q2|=" << q2.size() << "\n";
                }
            }
        } else {
            one_side_empty_qk++;
        }

        vector<uint64_t> keys;
        vector<uint32_t> cov(qks.size());
        for (size_t i = 0; i < qks.size(); i++) cov[i] = D.closed_out(qks[i]);
        for (size_t i = 0; i < qks.size(); i++) {
            for (size_t j = i + 1; j < qks.size(); j++) {
                if ((qks[i] & qks[j]) == 0) {
                    keys.push_back(((uint64_t)(cov[i] & cov[j]) << 32) | (cov[i] | cov[j]));
                }
            }
        }
        sort(keys.begin(), keys.end());
        keys.erase(unique(keys.begin(), keys.end()), keys.end());
        vector<vector<double>> fcols;
        for (uint64_t key : keys) {
            uint32_t both = (uint32_t)(key >> 32), any = (uint32_t)(key & 0xffffffffu);
            vector<double> col(n);
            for (int v = 0; v < n; v++) col[v] = 0.5 * (((any >> v) & 1u) + ((both >> v) & 1u));
            fcols.push_back(move(col));
        }
        double fval = solve_maxmin_lp(n, fcols);
        if (fval >= 0.5 - 1e-7) full_dp_pass++;
        if (fval < min_full_dp) min_full_dp = fval;
    }

    cout << "=== SC Cographs (n=5..11) ===\n";
    cout << "total_sc=" << total_sc << " neither_indep=" << neither_indep << "\n";
    cout << "both_sides_have_qk=" << both_sides_have_qk << " one_side_empty_qk=" << one_side_empty_qk << "\n";
    cout << "cross_pair_pass=" << cross_pair_pass << "/" << both_sides_have_qk
         << " (min_cross_dp=" << min_cross_dp << ")\n";
    cout << "full_dp_pass=" << full_dp_pass << "/" << total_sc
         << " (min_full_dp=" << min_full_dp << ")\n";
    return 0;
}
