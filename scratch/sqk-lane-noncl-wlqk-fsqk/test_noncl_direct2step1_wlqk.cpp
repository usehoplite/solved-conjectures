#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

// Solve min_{w in Delta_n} max_{i in [m]} (A w)_i
double solve_min_max(const vector<vector<double>>& A) {
    int m = (int)A.size();
    if (m == 0) return 0.0;
    int n = (int)A[0].size();
    int R = m, C = n + m;
    vector<vector<double>> tab(R + 1, vector<double>(C + 1, 0.0));
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) tab[i][j] = A[i][j] + 1.0;
        tab[i][n + i] = 1.0;
        tab[i][C] = 1.0;
    }
    for (int j = 0; j < n; j++) tab[R][j] = -1.0;
    vector<int> basis(R);
    for (int i = 0; i < m; i++) basis[i] = n + i;
    for (int iter = 0; iter < 5000; iter++) {
        int enter = -1; double best_rc = -1e-10;
        for (int c = 0; c < C; c++) if (tab[R][c] < best_rc) { best_rc = tab[R][c]; enter = c; }
        if (enter == -1) break;
        int leave = -1; double best_rat = 1e100;
        for (int r = 0; r < R; r++) {
            if (tab[r][enter] > 1e-12) {
                double rat = tab[r][C] / tab[r][enter];
                if (rat < best_rat - 1e-12) { best_rat = rat; leave = r; }
            }
        }
        if (leave == -1) return 0.0;
        double piv = tab[leave][enter];
        for (int c = 0; c <= C; c++) tab[leave][c] /= piv;
        for (int r = 0; r <= R; r++) {
            if (r != leave && fabs(tab[r][enter]) > 1e-14) {
                double f = tab[r][enter];
                for (int c = 0; c <= C; c++) tab[r][c] -= f * tab[leave][c];
            }
        }
        basis[leave] = enter;
    }
    double obj = tab[R][C];
    if (obj <= 1e-12) return 0.0;
    return (1.0 / obj) - 1.0;
}

struct Digraph {
    int n;
    uint32_t adj[16];
    uint32_t in_adj[16];
};
inline uint32_t n1_sub(const Digraph& D, uint32_t S, uint32_t sub) {
    uint32_t out = S, m = S;
    while (m) { int u = __builtin_ctz(m); out |= (D.adj[u] & sub); m &= m - 1; }
    return out;
}
inline uint32_t n2_sub(const Digraph& D, uint32_t S, uint32_t sub) { return n1_sub(D, n1_sub(D, S, sub), sub); }
inline bool is_indep(const Digraph& D, uint32_t S) {
    uint32_t m = S;
    while (m) { int u = __builtin_ctz(m); if (D.adj[u] & S) return false; m &= m - 1; }
    return true;
}
void enum_qks_sub(const Digraph& D, uint32_t sub, uint32_t avail, uint32_t cur, vector<uint32_t>& out, int cap = 80) {
    if ((int)out.size() > cap) return;
    if (avail == 0) { if (n2_sub(D, cur, sub) == sub) out.push_back(cur); return; }
    int u = __builtin_ctz(avail); uint32_t bit = 1u << u;
    enum_qks_sub(D, sub, avail ^ bit, cur, out, cap);
    enum_qks_sub(D, sub, avail & ~(D.adj[u] | D.in_adj[u] | bit), cur | bit, out, cap);
}

// Evaluate Direct-2Step-1 (unblocked 2-step lift from single vertex u) U CL1(D) for Plain WLQK
// Also evaluate Direct-2Step-1 alone!
pair<double, double> eval_d2_1_and_union(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1u;
    vector<uint32_t> fam_d2, fam_union;
    for (int u = 0; u < D.n; u++) {
        uint32_t rem2 = full & ~n2_sub(D, 1u << u, full);
        if (rem2 == 0) {
            fam_d2.push_back(1u << u);
            fam_union.push_back(1u << u);
        } else {
            vector<uint32_t> qks2;
            enum_qks_sub(D, rem2, rem2, 0, qks2, 60);
            for (uint32_t qp : qks2) {
                uint32_t F = (1u << u) | qp;
                if (is_indep(D, F)) {
                    fam_d2.push_back(F);
                    fam_union.push_back(F);
                }
            }
        }
        uint32_t rem1 = full & ~n1_sub(D, 1u << u, full);
        if (rem1 == 0) {
            fam_union.push_back(1u << u);
        } else {
            vector<uint32_t> qks1;
            enum_qks_sub(D, rem1, rem1, 0, qks1, 60);
            for (uint32_t qp : qks1) {
                uint32_t L = qp;
                if ((D.in_adj[u] & qp) == 0) L |= (1u << u);
                fam_union.push_back(L);
            }
        }
    }
    auto dedup_solve = [&](vector<uint32_t>& fam) -> double {
        sort(fam.begin(), fam.end());
        fam.erase(unique(fam.begin(), fam.end()), fam.end());
        if (fam.empty()) return 0.0;
        vector<vector<double>> A;
        A.reserve(fam.size());
        for (uint32_t Q : fam) {
            uint32_t n1 = n1_sub(D, Q, full);
            vector<double> row(D.n);
            for (int v = 0; v < D.n; v++) row[v] = ((n1 >> v) & 1) ? 1.0 : 0.0;
            A.push_back(move(row));
        }
        return solve_min_max(A);
    };
    return {dedup_solve(fam_d2), dedup_solve(fam_union)};
}

int main() {
    // 1. Exhaustive n=4 (all 4096)
    double min_d2_4 = 1.0, min_un_4 = 1.0;
    int fail_d2_4 = 0, fail_un_4 = 0;
    for (int mask = 0; mask < (1 << 12); mask++) {
        Digraph D{}; D.n = 4;
        int idx = 0;
        for (int u = 0; u < 4; u++)
            for (int v = 0; v < 4; v++) {
                if (u == v) continue;
                if ((mask >> idx) & 1) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                idx++;
            }
        auto [vd2, vun] = eval_d2_1_and_union(D);
        min_d2_4 = min(min_d2_4, vd2);
        min_un_4 = min(min_un_4, vun);
        if (vd2 < 0.5 - 1e-6) fail_d2_4++;
        if (vun < 0.5 - 1e-6) fail_un_4++;
    }
    cout << "Exhaustive n=4 (4096): Direct-2Step-1 min=" << min_d2_4 << " (fails=" << fail_d2_4
         << "), Direct-2Step-1 U CL1 min=" << min_un_4 << " (fails=" << fail_un_4 << ")\n";

    // 2. SA on n=6..10 (oriented & digons)
    mt19937 rng(55555);
    for (int oriented : {1, 0}) {
        double min_d2 = 1.0, min_un = 1.0;
        Digraph ce_d2{}, ce_un{};
        int evals = 0;
        for (int n : {6, 7, 8, 9, 10}) {
            for (int r = 0; r < 50; r++) {
                Digraph D{}; D.n = n;
                for (int u = 0; u < n; u++)
                    for (int v = u + 1; v < n; v++) {
                        int c = rng() % 10;
                        if (c < 4) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                        else if (c < 8) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                        else if (!oriented && c == 9) {
                            D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u);
                            D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v);
                        }
                    }
                auto [vd2, vun] = eval_d2_1_and_union(D);
                double cur = vun;
                evals++;
                if (vd2 < min_d2 - 1e-9) { min_d2 = vd2; ce_d2 = D; }
                if (vun < min_un - 1e-9) { min_un = vun; ce_un = D; }
                for (int step = 0; step < 100; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    Digraph D2 = D;
                    if (oriented) {
                        bool uv = (D2.adj[u] >> v) & 1, vu = (D2.adj[v] >> u) & 1;
                        int st = uv ? 1 : (vu ? 2 : 0);
                        int nst = (st + 1 + (rng() % 2)) % 3;
                        D2.adj[u] &= ~(1u << v); D2.in_adj[v] &= ~(1u << u);
                        D2.adj[v] &= ~(1u << u); D2.in_adj[u] &= ~(1u << v);
                        if (nst == 1) { D2.adj[u] |= (1u << v); D2.in_adj[v] |= (1u << u); }
                        else if (nst == 2) { D2.adj[v] |= (1u << u); D2.in_adj[u] |= (1u << v); }
                    } else {
                        D2.adj[u] ^= (1u << v); D2.in_adj[v] ^= (1u << u);
                    }
                    auto [vd2_2, vun_2] = eval_d2_1_and_union(D2);
                    evals++;
                    double temp = 0.03 * (1.0 - (double)step / 100.0) + 0.002;
                    if (vun_2 <= cur || exp((cur - vun_2) / temp) > (double)(rng() % 10000) / 10000.0) {
                        D = D2; cur = vun_2;
                    }
                    if (vd2_2 < min_d2 - 1e-9) { min_d2 = vd2_2; ce_d2 = D2; }
                    if (vun_2 < min_un - 1e-9) { min_un = vun_2; ce_un = D2; }
                }
            }
        }
        cout << (oriented ? "ORIENTED" : "DIGONS  ") << " SA (n=6..10, evals=" << evals
             << "): Direct-2Step-1 min=" << min_d2 << ", Direct-2Step-1 U CL1 min=" << min_un << "\n";
    }
    return 0;
}
