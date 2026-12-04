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
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                if (M(v) & Mu) return false;
            }
        }
        return true;
    }
    vector<uint32_t> all_qks_alpha2() const {
        vector<uint32_t> qks;
        uint32_t all = mask_all();
        for (int u = 0; u < n; u++) {
            if (Npp(1u << u) == all) qks.push_back(1u << u);
            uint32_t Mu = M(u);
            for (int v = u + 1; v < n; v++) {
                if (((Mu >> v) & 1u) && (Npp((1u << u) | (1u << v)) == all)) {
                    qks.push_back((1u << u) | (1u << v));
                }
            }
        }
        return qks;
    }
};

struct LPRes { double val; vector<double> x, w; };

LPRes solve_matrix_game(const vector<vector<double>>& A) {
    int m = (int)A.size(), k = (int)A[0].size();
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

LPRes eval_wlqk(const Digraph& D) {
    auto qks = D.all_qks_alpha2();
    if (qks.empty()) return {-1.0, {}, {}};
    int n = D.n, k = qks.size();
    vector<vector<double>> A(n, vector<double>(k, 0.0));
    for (int j = 0; j < k; j++) {
        uint32_t cov = D.Nplus_closed(qks[j]);
        for (int v = 0; v < n; v++) if ((cov >> v) & 1u) A[v][j] = 1.0;
    }
    return solve_matrix_game(A);
}

Digraph gen_alpha2(int n, mt19937& rng, bool allow_digons) {
    vector<uint32_t> non_adj(n, 0);
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    double p_non = uniform_real_distribution<double>(0.2, 0.9)(rng);
    for (auto [u, v] : pairs) {
        if (uniform_real_distribution<double>(0.0, 1.0)(rng) < p_non) {
            if ((non_adj[u] & non_adj[v]) == 0) {
                non_adj[u] |= (1u << v);
                non_adj[v] |= (1u << u);
            }
        }
    }
    Digraph D(n);
    double p_digon = allow_digons ? uniform_real_distribution<double>(0.0, 0.25)(rng) : 0.0;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if ((non_adj[i] >> j) & 1u) continue;
            double r = uniform_real_distribution<double>(0.0, 1.0)(rng);
            if (r < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
            else if (uniform_int_distribution<int>(0, 1)(rng)) D.add_arc(i, j);
            else D.add_arc(j, i);
        }
    }
    return D;
}

int main() {
    // 1. Check our n=8 S_ok counterexample under full WLQK
    Digraph G8(8);
    vector<pair<int,int>> arcs = {
        {0,1},{0,4},{0,5},
        {1,2},{1,5},
        {2,0},{2,6},
        {3,7},
        {4,1},{4,2},
        {5,2},{5,4},
        {6,3},{6,7},
        {7,0},{7,2},{7,4},{7,5}
    };
    for (auto [u, v] : arcs) G8.add_arc(u, v);
    auto g8_res = eval_wlqk(G8);
    cout << "G8 (S_ok CE) full WLQK val = " << fixed << setprecision(6) << g8_res.val << "\n";

    // 2. Test SA on full WLQK for alpha(D) <= 2, n=5..14
    mt19937 rng(999);
    double best_wlqk = 1e9;
    int total_evals = 0, ce_wlqk = 0;

    // Also test a structural candidate for ANY alpha<=2 and its worst-case dual w:
    // Pick u* = argmax_{u in V} Phi_w(u).
    // Candidate QKs from u*:
    //   (A) {u*} or {u*, x} for x in M_QK(u*)
    //   (B) any QK of D[B(u*)] that is a QK of D
    //   (C) any {b, x} that is a QK of D with b in B(u*)
    int cand_fail_A_or_B = 0;
    int cand_fail_A_or_B_or_C = 0;
    int total_checked = 0;

    for (int n : {5, 6, 7, 8, 9, 10, 11, 12}) {
        for (int restart = 0; restart < 15; restart++) {
            bool dig = (restart % 3 == 0);
            Digraph cur = gen_alpha2(n, rng, dig);
            auto cur_res = eval_wlqk(cur);
            total_evals++;
            double cur_val = cur_res.val;
            best_wlqk = min(best_wlqk, cur_val);
            double T = 0.04;
            int steps = (n <= 9) ? 600 : 300;
            for (int step = 0; step < steps; step++) {
                T *= 0.995;
                int u = uniform_int_distribution<int>(0, n - 1)(rng);
                int v = uniform_int_distribution<int>(0, n - 2)(rng);
                if (v >= u) v++;
                Digraph nxt = cur;
                bool uv = cur.has_arc(u, v), vu = cur.has_arc(v, u);
                int choice = uniform_int_distribution<int>(0, dig ? 3 : 2)(rng);
                nxt.rem_arc(u, v); nxt.rem_arc(v, u);
                if (choice == 1) nxt.add_arc(u, v);
                else if (choice == 2) nxt.add_arc(v, u);
                else if (choice == 3) { nxt.add_arc(u, v); nxt.add_arc(v, u); }
                if (choice == 0 && (uv || vu) && !nxt.is_alpha_le_2()) continue;
                auto nxt_res = eval_wlqk(nxt);
                total_evals++;
                double nxt_val = nxt_res.val;
                if (nxt_val < 0.5 - 1e-7) {
                    ce_wlqk++;
                    cout << "!!! FULL WLQK CE at n=" << n << " val=" << nxt_val << " !!!\n";
                    return 0;
                }
                best_wlqk = min(best_wlqk, nxt_val);
                if (nxt_val <= cur_val || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-(nxt_val - cur_val) / max(T, 1e-6))) {
                    cur = nxt; cur_val = nxt_val; cur_res = nxt_res;
                }
                if (step % 50 == 0) {
                    // Test candidate on cur with dual weight cur_res.w
                    total_checked++;
                    const auto& w = cur_res.w;
                    int ustar = 0; double best_phi = -1;
                    for (int i = 0; i < n; i++) {
                        double phi = 0;
                        for (int j = 0; j < n; j++) {
                            if (j == i || cur.has_arc(i, j)) phi += w[j];
                            else if (!cur.has_arc(j, i)) phi += 0.5 * w[j];
                        }
                        if (phi > best_phi) { best_phi = phi; ustar = i; }
                    }
                    auto qks = cur.all_qks_alpha2();
                    uint32_t Bu = cur.B(ustar);
                    bool okAB = false, okABC = false;
                    for (uint32_t q : qks) {
                        uint32_t cov = cur.Nplus_closed(q);
                        double val = 0;
                        for (int i = 0; i < n; i++) if ((cov >> i) & 1u) val += w[i];
                        if (val < 0.5 - 1e-7) continue;
                        bool inA = ((q >> ustar) & 1u);
                        bool inB = ((q & ~Bu) == 0);
                        bool inC = ((q & Bu) != 0);
                        if (inA || inB) okAB = true;
                        if (inA || inB || inC) okABC = true;
                    }
                    if (!okAB) cand_fail_A_or_B++;
                    if (!okABC) cand_fail_A_or_B_or_C++;
                }
            }
        }
    }
    cout << "Full WLQK SA: evals=" << total_evals << " ce=" << ce_wlqk
         << " best_wlqk=" << fixed << setprecision(6) << best_wlqk << "\n";
    cout << "Candidate check (n=" << total_checked << "): fail_AB=" << cand_fail_A_or_B
         << " fail_ABC=" << cand_fail_A_or_B_or_C << "\n";
    return 0;
}
