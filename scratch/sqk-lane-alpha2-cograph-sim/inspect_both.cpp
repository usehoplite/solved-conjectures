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
    uint32_t M(int u) const { return mask_all() & ~(out[u] | in[u] | (1u << u)); }
    uint32_t B(uint32_t S) const { return mask_all() & ~Npp(S); }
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

// Check Target 1:
// For alpha(D) <= 2, let w in Delta(V).
// Pick I* = argmax_{I IS} w(N^+[I]).
// If I* is NOT a QK, check:
//   (1) Is there ALWAYS a king b of D[B(I*)] and an IS {b} or {b, x} with w(N^+[...]) >= 1/2?
//   (2) Even stronger: is there ALWAYS a QK Q of D with Q cap B(I*) != empty and w(N^+[Q]) >= 1/2?
//   (3) What about: if we take I with w(N^+[I]) >= 1/2 minimizing |B(I)|, does B(I) != empty EVER happen?!
//       (Of course B(I) = empty iff Plain WLQK >= 1/2 holds! We want to see WHY a non-QK I can't minimize |B(I)|!)
//   (4) Check: for ANY non-QK I* = argmax w(N^+[I]), does there exist J IS with w(N^+[J]) >= 1/2 AND |B(J)| < |B(I*)|?
//       Wait: better! Does there exist J IS with w(N^+[J]) >= 1/2 AND B(J) strict subset of B(I*)?!
void test_target1() {
    mt19937 rng(4242);
    int tested = 0, not_qk = 0;
    int fail_strict_subset_B = 0;
    int fail_smaller_B_with_b = 0;
    int fail_king_is = 0;
    for (int n = 5; n <= 12; n++) {
        int trials = (n <= 9) ? 2000 : 800;
        for (int t = 0; t < trials; t++) {
            Digraph D = gen_alpha2(n, rng, t % 2 == 1);
            vector<uint32_t> iss;
            for (int u = 0; u < n; u++) {
                iss.push_back(1u << u);
                uint32_t Mu = D.M(u);
                for (int v = u + 1; v < n; v++)
                    if ((Mu >> v) & 1u) iss.push_back((1u << u) | (1u << v));
            }
            for (int wtr = 0; wtr < 5; wtr++) {
                tested++;
                vector<double> w(n);
                double sw = 0;
                for (int i = 0; i < n; i++) {
                    w[i] = pow(uniform_real_distribution<double>(0.0, 1.0)(rng), 3.0);
                    sw += w[i];
                }
                for (int i = 0; i < n; i++) w[i] /= sw;
                auto cov_w = [&](uint32_t S) {
                    uint32_t c = D.Nplus_closed(S);
                    double s = 0;
                    for (int i = 0; i < n; i++) if ((c >> i) & 1u) s += w[i];
                    return s;
                };
                uint32_t best_I = 0; double best_v = -1;
                for (uint32_t I : iss) {
                    double v = cov_w(I);
                    if (v > best_v) { best_v = v; best_I = I; }
                }
                uint32_t BI = D.B(best_I);
                if (BI == 0) continue;
                not_qk++;
                bool has_strict_sub = false;
                bool has_smaller_b = false;
                for (uint32_t J : iss) {
                    if (cov_w(J) < 0.5 - 1e-9) continue;
                    uint32_t BJ = D.B(J);
                    if ((BJ & ~BI) == 0 && BJ != BI) has_strict_sub = true;
                    if ((J & BI) && __builtin_popcount(BJ) < __builtin_popcount(BI)) has_smaller_b = true;
                }
                if (!has_strict_sub) fail_strict_subset_B++;
                if (!has_smaller_b) fail_smaller_B_with_b++;
                // Check kings of D[BI]
                bool k_ok = false;
                for (int b = 0; b < n; b++) {
                    if (!((BI >> b) & 1u)) continue;
                    uint32_t n1 = (D.out[b] & BI) | (1u << b);
                    uint32_t n2 = n1, tmp = n1;
                    while (tmp) { int x = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= (D.out[x] & BI); }
                    if (n2 != BI) continue;
                    if (cov_w(1u << b) >= 0.5 - 1e-9) k_ok = true;
                    uint32_t Mb = D.M(b);
                    for (int x = 0; x < n; x++)
                        if (((Mb >> x) & 1u) && cov_w((1u << b) | (1u << x)) >= 0.5 - 1e-9) k_ok = true;
                }
                if (!k_ok) fail_king_is++;
            }
        }
    }
    cout << "=== Target 1 (max-cov I* in alpha<=2) ===\n";
    cout << "tested=" << tested << " not_qk=" << not_qk << "\n";
    cout << "fail_strict_subset_B=" << fail_strict_subset_B << "\n";
    cout << "fail_smaller_B_with_b=" << fail_smaller_B_with_b << "\n";
    cout << "fail_king_is=" << fail_king_is << "\n";
}

// Print first F_lift failure in cographs
void test_target2() {
    mt19937 rng(777);
    for (int n = 4; n <= 8; n++) {
        for (int t = 0; t < 1500; t++) {
            bool dig = (t % 2 == 1);
            vector<vector<bool>> adj(n, vector<bool>(n, false));
            auto build = [&](auto&& self, int l, int r) -> void {
                int len = r - l;
                if (len <= 1) return;
                int mid = l + uniform_int_distribution<int>(1, len - 1)(rng);
                int op = uniform_int_distribution<int>(0, 1)(rng);
                self(self, l, mid); self(self, mid, r);
                if (op == 1) for (int i = l; i < mid; i++) for (int j = mid; j < r; j++) adj[i][j] = adj[j][i] = true;
            };
            int n1 = uniform_int_distribution<int>(1, n - 1)(rng);
            build(build, 0, n1); build(build, n1, n);
            for (int i = 0; i < n1; i++) for (int j = n1; j < n; j++) adj[i][j] = adj[j][i] = true;
            Digraph H(n);
            double p_digon = dig ? uniform_real_distribution<double>(0.0, 0.25)(rng) : 0.0;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (!adj[i][j]) continue;
                double r = uniform_real_distribution<double>(0.0, 1.0)(rng);
                if (r < p_digon) { H.add_arc(i, j); H.add_arc(j, i); }
                else if (uniform_int_distribution<int>(0, 1)(rng)) H.add_arc(i, j);
                else H.add_arc(j, i);
            }
            uint32_t mask1 = (1u << n1) - 1u, mask2 = H.mask_all() & ~mask1;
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
            for (int side = 0; side < 2; side++) {
                uint32_t mine = (side == 0) ? mask1 : mask2;
                uint32_t other = (side == 0) ? mask2 : mask1;
                for (uint32_t q : get_induced_qks(mine)) {
                    uint32_t wstar = other & ~H.Nplus_closed(H.Nplus_closed(q) & mine);
                    if (wstar == 0) flift.insert(q);
                    else for (uint32_t qs : get_induced_qks(wstar)) flift.insert(qs);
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
            if (val < 0.5 - 1e-7) {
                cout << "\n=== First F_lift failure ===\n";
                cout << "n=" << n << " n1=" << n1 << " dig=" << dig << " lift_val=" << val << "\n";
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << " (D" << (i < n1 ? 1 : 2) << ") ->";
                    for (int j = 0; j < n; j++) if (H.has_arc(i, j)) cout << " " << j;
                    cout << "\n";
                }
                cout << "F_lift QKs:";
                for (uint32_t q : qlist) {
                    cout << " {";
                    for (int i = 0; i < n; i++) if ((q >> i) & 1u) cout << i << ",";
                    cout << "}";
                }
                cout << "\nAll H QKs:";
                for (uint32_t q : H.all_qks()) {
                    cout << " {";
                    for (int i = 0; i < n; i++) if ((q >> i) & 1u) cout << i << ",";
                    cout << "}";
                }
                cout << "\n";
                return;
            }
        }
    }
}

int main() {
    test_target1();
    test_target2();
    return 0;
}
