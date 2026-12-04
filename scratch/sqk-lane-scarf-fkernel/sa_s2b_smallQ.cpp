#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>
#include <iomanip>

using namespace std;

pair<double, double> scarf_solve_01(const vector<vector<int>>& A, const vector<vector<int>>& prefs) {
    int m = (int)A.size();
    int n = (int)A[0].size();
    int N = m + n;
    vector<vector<long long>> U(m, vector<long long>(N, 0));
    for (int i = 0; i < m; i++) {
        U[i][i] = 0;
        for (int k = 0; k < m; k++) if (k != i) U[i][k] = 1000000000LL + k;
        int L = (int)prefs[i].size();
        for (int idx = 0; idx < L; idx++) U[i][m + prefs[i][idx]] = 1000000LL + (L - idx);
        for (int j = 0; j < n; j++) if (A[i][j] == 0) U[i][m + j] = 100000000LL + j;
    }
    int j_star = m;
    for (int col = m; col < N; col++) if (U[0][col] > U[0][j_star]) j_star = col;
    vector<int> C(m), O(m);
    for (int i = 0; i < m; i++) C[i] = i;
    for (int i = 0; i < m - 1; i++) O[i] = i + 1;
    O[m - 1] = j_star;

    vector<vector<double>> B_inv(m, vector<double>(m, 0.0));
    vector<vector<double>> X_pert(m, vector<double>(m + 1, 0.0));
    for (int i = 0; i < m; i++) {
        B_inv[i][i] = 1.0;
        X_pert[i][0] = 1.0;
        X_pert[i][i + 1] = 1.0;
    }
    const double EPS = 1e-11;
    auto cardinal_pivot = [&](int enter_col) -> int {
        vector<double> d(m, 0.0);
        if (enter_col < m) {
            for (int r = 0; r < m; r++) d[r] = B_inv[r][enter_col];
        } else {
            int j = enter_col - m;
            for (int r = 0; r < m; r++) {
                double s = 0.0;
                for (int c = 0; c < m; c++) if (A[c][j]) s += B_inv[r][c];
                d[r] = s;
            }
        }
        int leave_r = -1;
        for (int r = 0; r < m; r++) {
            if (d[r] > EPS) {
                if (leave_r == -1) leave_r = r;
                else {
                    for (int k = 0; k <= m; k++) {
                        double v1 = X_pert[r][k] / d[r];
                        double v2 = X_pert[leave_r][k] / d[leave_r];
                        if (fabs(v1 - v2) > 1e-10) {
                            if (v1 < v2) leave_r = r;
                            break;
                        }
                    }
                }
            }
        }
        if (leave_r == -1) return -1;
        int leaving_col = C[leave_r];
        double piv = d[leave_r];
        for (int c = 0; c < m; c++) B_inv[leave_r][c] /= piv;
        for (int k = 0; k <= m; k++) X_pert[leave_r][k] /= piv;
        for (int r = 0; r < m; r++) {
            if (r != leave_r && fabs(d[r]) > 1e-14) {
                double f = d[r];
                for (int c = 0; c < m; c++) B_inv[r][c] -= f * B_inv[leave_r][c];
                for (int k = 0; k <= m; k++) X_pert[r][k] -= f * X_pert[leave_r][k];
            }
        }
        C[leave_r] = enter_col;
        return leaving_col;
    };
    auto ordinal_pivot = [&](int drop_col) -> int {
        vector<int> O_rem;
        O_rem.reserve(m - 1);
        for (int k : O) if (k != drop_col) O_rem.push_back(k);
        vector<long long> u_rem(m);
        vector<int> argmin_rem(m);
        for (int i = 0; i < m; i++) {
            long long mn = (1LL << 62);
            int arg = -1;
            for (int k : O_rem) if (U[i][k] < mn) { mn = U[i][k]; arg = k; }
            u_rem[i] = mn; argmin_rem[i] = arg;
        }
        int r1 = -1, r2 = -1;
        for (int i = 0; i < m && r1 == -1; i++)
            for (int j = i + 1; j < m; j++)
                if (argmin_rem[i] == argmin_rem[j]) { r1 = i; r2 = j; break; }
        if (r1 == -1) return -1;
        int i_drop = (U[r1][drop_col] < u_rem[r1]) ? r1 : r2;
        int r_other = (i_drop == r1) ? r2 : r1;
        int best_c = -1;
        long long best_val = -1;
        vector<char> in_rem(N, 0);
        for (int k : O_rem) in_rem[k] = 1;
        for (int c = 0; c < N; c++) {
            if (in_rem[c]) continue;
            bool ok = true;
            for (int i = 0; i < m; i++) if (i != r_other && U[i][c] <= u_rem[i]) { ok = false; break; }
            if (ok && U[r_other][c] > best_val) { best_val = U[r_other][c]; best_c = c; }
        }
        if (best_c == -1) return -1;
        for (int& k : O) if (k == drop_col) { k = best_c; break; }
        return best_c;
    };
    auto same_set = [&]() {
        for (int k : C) {
            bool found = false;
            for (int k2 : O) if (k2 == k) { found = true; break; }
            if (!found) return false;
        }
        return true;
    };
    int enter_C = j_star;
    for (int step = 0; step < 30000; step++) {
        int leave_C = cardinal_pivot(enter_C);
        if (leave_C == -1) return {-1.0, -1.0};
        if (same_set()) break;
        enter_C = ordinal_pivot(leave_C);
        if (enter_C == -1) return {-1.0, -1.0};
        if (same_set()) break;
    }
    vector<double> x(n, 0.0);
    double sx = 0.0;
    for (int r = 0; r < m; r++) if (C[r] >= m) { x[C[r] - m] = max(0.0, X_pert[r][0]); sx += x[C[r] - m]; }
    double max_row = 0.0;
    for (int i = 0; i < m; i++) {
        double rs = 0.0;
        for (int j = 0; j < n; j++) if (A[i][j]) rs += x[j];
        max_row = max(max_row, rs);
    }
    return {sx, max_row / sx};
}

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void set_arc(int u, int v, bool val) {
        if (u == v) return;
        if (val) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool is_sf() const { for (int v = 0; v < n; v++) if (in[v] == 0) return false; return true; }
    vector<uint32_t> get_qks(int limit = 100) const {
        vector<uint32_t> npp(n);
        for (int v = 0; v < n; v++) {
            uint32_t r = (1u << v) | out[v];
            uint32_t tmp = out[v];
            while (tmp) { int u = __builtin_ctz(tmp); r |= out[u]; tmp &= tmp - 1; }
            npp[v] = r;
        }
        uint32_t full = (1u << n) - 1;
        vector<uint32_t> qks;
        auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t blocked, uint32_t cov) -> void {
            if ((int)qks.size() > limit) return;
            if (idx == n) { if (cov == full) qks.push_back(cur); return; }
            self(self, idx + 1, cur, blocked, cov);
            if (!(blocked & (1u << idx)) && (out[idx] & cur) == 0 && (in[idx] & cur) == 0) {
                self(self, idx + 1, cur | (1u << idx), blocked | out[idx], cov | npp[idx]);
            }
        };
        dfs(dfs, 0, 0, 0, 0);
        return qks;
    }
};

// Score: try to MAXIMIZE Scarf maxP (and also track minimum-size QK disjointness / pairwise intersecting)
struct EvalRes {
    double maxp_smallQ;
    double maxp_smallNp;
    int min_disjoint_pairs; // 0 means NO two disjoint QKs!
    int minQ_hits_all;      // 1 if some minimum-size QK hits all other QKs
};

EvalRes evaluate(const Digraph& D) {
    auto qks = D.get_qks(90);
    if (qks.empty() || (int)qks.size() > 90) return {-1, -1, 9999, 0};
    int n = D.n, nQ = (int)qks.size();
    int disj = 0;
    int min_sz = 100;
    vector<int> szQ(nQ), szNp(nQ);
    for (int q = 0; q < nQ; q++) {
        szQ[q] = __builtin_popcount(qks[q]);
        min_sz = min(min_sz, szQ[q]);
        uint32_t np = qks[q], tmp = qks[q];
        while (tmp) { int u = __builtin_ctz(tmp); np |= D.out[u]; tmp &= tmp - 1; }
        szNp[q] = __builtin_popcount(np);
    }
    int minQ_hits = 0;
    for (int i = 0; i < nQ; i++) {
        bool hits_all = true;
        for (int j = 0; j < nQ; j++) {
            if ((qks[i] & qks[j]) == 0) {
                hits_all = false;
                if (i < j) disj++;
            }
        }
        if (hits_all && szQ[i] == min_sz) minQ_hits = 1;
    }
    vector<int> active_v;
    for (int v = 0; v < n; v++)
        for (uint32_t Q : qks) if ((Q >> v) & 1) { active_v.push_back(v); break; }
    int m = (int)active_v.size();
    vector<vector<int>> A(m, vector<int>(nQ, 0));
    for (int r = 0; r < m; r++)
        for (int q = 0; q < nQ; q++)
            if ((qks[q] >> active_v[r]) & 1) A[r][q] = 1;

    auto run_mode = [&](int mode) {
        vector<vector<int>> prefs(m);
        for (int r = 0; r < m; r++) {
            for (int q = 0; q < nQ; q++) if (A[r][q]) prefs[r].push_back(q);
            sort(prefs[r].begin(), prefs[r].end(), [&](int a, int b) {
                if (mode == 0) return make_pair(szQ[a], a) < make_pair(szQ[b], b);
                return make_pair(szNp[a], a) < make_pair(szNp[b], b);
            });
        }
        return scarf_solve_01(A, prefs).second;
    };
    return {run_mode(0), run_mode(1), disj, minQ_hits};
}

void print_arcs(const Digraph& D) {
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if (D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
    cout << "\n";
}

int main() {
    mt19937 rng(202612);
    double best_smallQ = 0.0, best_smallNp = 0.0;
    int total_evals = 0;
    bool found_smallQ = false, found_smallNp = false, found_no_disj = false;
    for (int n : {6, 7, 8, 9, 10, 11}) {
        for (int restart = 0; restart < 25; restart++) {
            Digraph D(n);
            double p = uniform_real_distribution<double>(0.22, 0.55)(rng);
            for (int u = 0; u < n; u++)
                for (int v = 0; v < n; v++)
                    if (u != v && uniform_real_distribution<double>(0, 1)(rng) < p)
                        D.set_arc(u, v, true);
            if (!D.is_sf()) {
                for (int v = 0; v < n; v++) if (D.in[v] == 0) D.set_arc((v + 1) % n, v, true);
            }
            EvalRes cur = evaluate(D);
            if (cur.maxp_smallQ < 0) continue;
            auto obj = [&](const EvalRes& e) {
                return max(e.maxp_smallQ, e.maxp_smallNp) - 0.02 * log(1.0 + e.min_disjoint_pairs);
            };
            double cur_score = obj(cur);
            for (int step = 0; step < 250; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool old = D.has_arc(u, v);
                D.set_arc(u, v, !old);
                if (!D.is_sf()) { D.set_arc(u, v, old); continue; }
                EvalRes nxt = evaluate(D);
                total_evals++;
                if (nxt.maxp_smallQ < 0) { D.set_arc(u, v, old); continue; }
                if (nxt.maxp_smallQ > best_smallQ) best_smallQ = nxt.maxp_smallQ;
                if (nxt.maxp_smallNp > best_smallNp) best_smallNp = nxt.maxp_smallNp;
                if (!found_smallQ && nxt.maxp_smallQ > 0.5 + 1e-7) {
                    found_smallQ = true;
                    cout << "FAIL small|Q| at n=" << n << ", maxP=" << nxt.maxp_smallQ << ", disj=" << nxt.min_disjoint_pairs << "\n  Arcs: ";
                    print_arcs(D);
                }
                if (!found_smallNp && nxt.maxp_smallNp > 0.5 + 1e-7) {
                    found_smallNp = true;
                    cout << "FAIL small|N+| at n=" << n << ", maxP=" << nxt.maxp_smallNp << ", disj=" << nxt.min_disjoint_pairs << "\n  Arcs: ";
                    print_arcs(D);
                }
                if (!found_no_disj && nxt.min_disjoint_pairs == 0) {
                    found_no_disj = true;
                    cout << "FOUND NO-DISJOINT-QKS at n=" << n << ", smallQ=" << nxt.maxp_smallQ << ", smallNp=" << nxt.maxp_smallNp << "\n  Arcs: ";
                    print_arcs(D);
                }
                double nxt_score = obj(nxt);
                double T = 0.05 * pow(0.01, (double)step / 250.0);
                if (nxt_score >= cur_score || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt_score - cur_score) / T)) {
                    cur = nxt; cur_score = nxt_score;
                } else {
                    D.set_arc(u, v, old);
                }
            }
        }
    }
    cout << "SA total evals=" << total_evals
         << ", best small|Q| maxP=" << fixed << setprecision(5) << best_smallQ
         << ", best small|N+| maxP=" << best_smallNp << "\n";
    return 0;
}
