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
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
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

double solve_maxmin_lp(int rows, const vector<vector<double>>& cols) {
    int m = (int)cols.size();
    if (m == 0) return 0.0;
    for (int i = 0; i < rows; i++) {
        bool ok = false;
        for (int j = 0; j < m; j++) if (cols[j][i] > 1e-12) { ok = true; break; }
        if (!ok) return 0.0;
    }
    vector<int> active;
    vector<uint8_t> in_active(m, 0);
    for (int i = 0; i < rows; i++) {
        int best = 0;
        for (int j = 1; j < m; j++) if (cols[j][i] > cols[best][i]) best = j;
        if (!in_active[best]) { in_active[best] = 1; active.push_back(best); }
    }
    vector<double> y(rows, 0.0);
    for (int iter = 0; iter < 300; iter++) {
        int r = (int)active.size();
        vector<vector<double>> T(r + 1, vector<double>(rows + 1, 0.0));
        vector<int> basis(r), nonbasis(rows);
        for (int i = 0; i < r; i++) {
            basis[i] = rows + i;
            for (int j = 0; j < rows; j++) T[i][j] = cols[active[i]][j];
            T[i][rows] = 1.0;
        }
        for (int j = 0; j < rows; j++) { nonbasis[j] = j; T[r][j] = 1.0; }
        for (int piv = 0; piv < 3000; piv++) {
            int enter = -1; double best_c = 1e-11;
            for (int j = 0; j < rows; j++) if (T[r][j] > best_c) { best_c = T[r][j]; enter = j; }
            if (enter == -1) break;
            int leave = -1; double min_ratio = 1e100;
            for (int i = 0; i < r; i++) {
                if (T[i][enter] > 1e-11) {
                    double ratio = T[i][rows] / T[i][enter];
                    if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && (leave == -1 || basis[i] < basis[leave]))) {
                        min_ratio = ratio; leave = i;
                    }
                }
            }
            if (leave == -1) break;
            double inv = 1.0 / T[leave][enter];
            for (int j = 0; j <= rows; j++) if (j != enter) T[leave][j] *= inv;
            T[leave][enter] = inv;
            for (int i = 0; i <= r; i++) {
                if (i == leave) continue;
                double factor = T[i][enter];
                if (fabs(factor) < 1e-15) continue;
                for (int j = 0; j <= rows; j++) if (j != enter) T[i][j] -= factor * T[leave][j];
                T[i][enter] = -factor * inv;
            }
            swap(basis[leave], nonbasis[enter]);
        }
        fill(y.begin(), y.end(), 0.0);
        for (int i = 0; i < r; i++) if (basis[i] < rows) y[basis[i]] = max(0.0, T[i][rows]);
        int worst_j = -1; double worst_val = 1.0 + 1e-9;
        for (int j = 0; j < m; j++) {
            if (in_active[j]) continue;
            double dot = 0.0;
            for (int i = 0; i < rows; i++) dot += cols[j][i] * y[i];
            if (dot > worst_val) { worst_val = dot; worst_j = j; }
        }
        if (worst_j == -1) break;
        in_active[worst_j] = 1; active.push_back(worst_j);
    }
    double sum_y = 0.0;
    for (double v : y) sum_y += v;
    return (sum_y > 1e-12) ? (1.0 / sum_y) : 0.0;
}

// Compute StrongSim beta_strong(D): max t s.t. Pr[v in N+[Q]] >= t AND Pr[v not in Q] >= t
double compute_beta_strong(const Digraph& D) {
    auto qks = get_qks(D);
    vector<vector<double>> cols;
    cols.reserve(qks.size());
    for (uint32_t Q : qks) {
        uint32_t c = D.closed_out(Q);
        vector<double> col(2 * D.n);
        for (int v = 0; v < D.n; v++) {
            col[v] = (c >> v) & 1u;
            col[D.n + v] = 1.0 - ((Q >> v) & 1u);
        }
        cols.push_back(move(col));
    }
    return solve_maxmin_lp(2 * D.n, cols);
}

Digraph make_P7() {
    Digraph D(7);
    int qr[3] = {1, 2, 4};
    for (int u = 0; u < 7; u++) for (int d : qr) D.add_arc(u, (u + d) % 7);
    return D;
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

    // 1. Check beta_strong on P7^{<->} (n=14) and P7^{ori} (n=15)
    cout << "=== TEST 1: beta_strong on P7^{<->} (n=14) and P7^{ori} (n=15) ===\n";
    Digraph P7 = make_P7();
    {
        Digraph D(14);
        for (int u = 0; u < 7; u++)
            for (int v = 0; v < 7; v++)
                if (P7.has_arc(u, v)) D.add_arc(u, v);
        for (int i = 0; i < 7; i++) { D.add_arc(i, 7 + i); D.add_arc(7 + i, i); }
        cout << "P7^{<->} (n=14 SC digon): beta_strong = " << compute_beta_strong(D) << "\n";
    }
    {
        Digraph D(15);
        for (int u = 0; u < 7; u++)
            for (int v = 0; v < 7; v++)
                if (P7.has_arc(u, v)) D.add_arc(u, v);
        for (int i = 0; i < 7; i++) { D.add_arc(i, 7 + i); D.add_arc(7 + i, 14); }
        D.add_arc(14, 0);
        cout << "P7^{ori} (n=15 SC ori):   beta_strong = " << compute_beta_strong(D) << "\n";
    }

    // 2. SA on SC cographs (n=6..10) trying to break cross_pair_pass AND checking one_side_empty_qk!
    cout << "\n=== TEST 2: SA on SC cographs for cross_pair_pass ===\n";
    mt19937 rng(314159);
    int cross_ce = 0;
    double min_cross = 1.0;
    int one_empty_nonindep_cograph = 0;
    for (int trial = 0; trial < 400; trial++) {
        int n = 6 + (trial % 5); // 6..10
        int n1 = 2 + (rng() % (n - 3));
        vector<vector<int>> adj(n, vector<int>(n, 0));
        for (int u = 0; u < n1; u++)
            for (int v = n1; v < n; v++)
                adj[u][v] = adj[v][u] = 1;
        // Force V1 and V2 to be disjoint unions (so this is a real depth>=3 cograph split)
        gen_cograph_rec(0, n1, false, adj, rng);
        gen_cograph_rec(n1, n, false, adj, rng);

        Digraph D(n);
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if (adj[u][v]) {
                    if (rng() % 2) D.add_arc(u, v); else D.add_arc(v, u);
                }
        if (!D.is_sc()) continue;

        auto eval_cross = [&](const Digraph& G) -> double {
            auto qks = get_qks(G);
            uint32_t m1 = (1u << n1) - 1u, m2 = ((1u << n) - 1u) ^ m1;
            vector<uint32_t> q1, q2;
            for (uint32_t Q : qks) {
                if ((Q & m2) == 0) q1.push_back(Q);
                else if ((Q & m1) == 0) q2.push_back(Q);
            }
            if (q1.empty() || q2.empty()) return 2.0; // sentinel: one side empty
            vector<vector<double>> cols;
            for (uint32_t a : q1) {
                uint32_t ca = G.closed_out(a);
                for (uint32_t b : q2) {
                    uint32_t cb = G.closed_out(b);
                    vector<double> col(n);
                    for (int v = 0; v < n; v++) col[v] = 0.5 * (((ca >> v) & 1u) + ((cb >> v) & 1u));
                    cols.push_back(move(col));
                }
            }
            return solve_maxmin_lp(n, cols);
        };

        double cur = eval_cross(D);
        if (cur == 2.0) {
            bool v1_ind = true, v2_ind = true;
            for (int u = 0; u < n1; u++) for (int v = u + 1; v < n1; v++) if (adj[u][v]) v1_ind = false;
            for (int u = n1; u < n; u++) for (int v = u + 1; v < n; v++) if (adj[u][v]) v2_ind = false;
            if (!v1_ind && !v2_ind) one_empty_nonindep_cograph++;
            continue;
        }
        if (cur < min_cross) min_cross = cur;
        // 50 SA steps flipping orientations of existing edges
        for (int s = 0; s < 50; s++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || !adj[u][v]) continue;
            Digraph cand = D;
            if (cand.has_arc(u, v) && !cand.has_arc(v, u)) { cand.del_arc(u, v); cand.add_arc(v, u); }
            else if (cand.has_arc(v, u) && !cand.has_arc(u, v)) { cand.del_arc(v, u); cand.add_arc(u, v); }
            if (!cand.is_sc()) continue;
            double cr = eval_cross(cand);
            if (cr == 2.0) continue;
            if (cr < min_cross) {
                min_cross = cr;
                if (cr < 0.5 - 1e-6) {
                    cross_ce++;
                    cout << "SC COGRAPH CROSS-PAIR CE! n=" << n << " n1=" << n1 << " val=" << cr << "\n";
                    break;
                }
            }
            if (cr <= cur || ((double)(rng() % 10000) / 10000.0 < exp(-(cr - cur) / 0.02))) {
                D = cand; cur = cr;
            }
        }
        if (cross_ce >= 3) break;
    }
    cout << "SC cograph cross-pair SA: min_cross=" << min_cross << " cross_ce=" << cross_ce
         << " one_empty_nonindep=" << one_empty_nonindep_cograph << "\n";
    return 0;
}
