#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

// Solve skew-symmetric game M (m x m): find p in Delta_m s.t. (p^T M)_j >= 0 for all j.
// Using a small random perturbation of objective or standard simplex.
bool solve_bipartisan(const vector<vector<double>>& M, vector<double>& p_out) {
    int m = (int)M.size();
    if (m == 1) { p_out = {1.0}; return true; }
    int R = m, C = 2 * m;
    vector<vector<double>> tab(R + 1, vector<double>(C + 1, 0.0));
    for (int j = 0; j < m; j++) {
        for (int i = 0; i < m; i++) tab[j][i] = M[j][i] + 2.0;
        tab[j][m + j] = 1.0;
        tab[j][C] = 1.0;
    }
    for (int i = 0; i < m; i++) tab[R][i] = -1.0;
    vector<int> basis(R);
    for (int j = 0; j < m; j++) basis[j] = m + j;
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
        if (leave == -1) return false;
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
    p_out.assign(m, 0.0);
    double s = 0.0;
    for (int r = 0; r < R; r++) if (basis[r] < m) { p_out[basis[r]] = max(0.0, tab[r][C]); s += p_out[basis[r]]; }
    if (s <= 1e-12) return false;
    for (int i = 0; i < m; i++) p_out[i] /= s;
    return true;
}

struct Digraph {
    int n;
    uint32_t adj[16];
    uint32_t in_adj[16];
};
inline uint32_t n1_mask(const Digraph& D, uint32_t S) {
    uint32_t out = S, m = S;
    while (m) { int u = __builtin_ctz(m); out |= D.adj[u]; m &= m - 1; }
    return out;
}
inline uint32_t n2_mask(const Digraph& D, uint32_t S) { return n1_mask(D, n1_mask(D, S)); }
void enum_qks(const Digraph& D, uint32_t avail, uint32_t cur, uint32_t full, vector<uint32_t>& out) {
    if (out.size() > 60) return;
    if (avail == 0) { if (n2_mask(D, cur) == full) out.push_back(cur); return; }
    int u = __builtin_ctz(avail); uint32_t bit = 1u << u;
    enum_qks(D, avail ^ bit, cur, full, out);
    enum_qks(D, avail & ~(D.adj[u] | D.in_adj[u] | bit), cur | bit, full, out);
}

bool alpha_le_k(const Digraph& D, int k) {
    uint32_t sym[16];
    for (int u = 0; u < D.n; u++) sym[u] = D.adj[u] | D.in_adj[u] | (1u << u);
    auto has_is = [&](auto&& self, int start, int need, uint32_t avail) -> bool {
        if (need == 0) return true;
        if (__builtin_popcount(avail) < need) return false;
        uint32_t m = avail;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if (u < start) continue;
            if (self(self, u + 1, need - 1, avail & ~sym[u])) return true;
        }
        return false;
    };
    return !has_is(has_is, 0, k + 1, (1u << D.n) - 1u);
}

// Evaluate B_sub AND also check if there exists a PURE equilibrium Q (row >= 0) with N^+[Q] != V!
double eval_bsub_and_pure(const Digraph& D, double& pure_min_out, int& nq_out) {
    uint32_t full = (1u << D.n) - 1u;
    vector<uint32_t> qks;
    enum_qks(D, full, 0, full, qks);
    nq_out = (int)qks.size();
    if (nq_out == 0 || nq_out > 55) return 1.0;
    int m = nq_out;
    vector<uint32_t> n1s(m);
    for (int i = 0; i < m; i++) n1s[i] = n1_mask(D, qks[i]);
    vector<vector<double>> B(m, vector<double>(m, 0.0));
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            int sij = ((qks[j] & ~n1s[i]) == 0) ? 1 : 0;
            int sji = ((qks[i] & ~n1s[j]) == 0) ? 1 : 0;
            B[i][j] = (double)(sij - sji);
            B[j][i] = -B[i][j];
        }
    }
    // Check pure equilibria: any row i with all B[i][j] >= 0
    pure_min_out = 1.0;
    for (int i = 0; i < m; i++) {
        bool ok = true;
        for (int j = 0; j < m; j++) if (B[i][j] < -0.5) { ok = false; break; }
        if (ok && n1s[i] != full) pure_min_out = 0.0;
    }
    vector<double> mu;
    if (!solve_bipartisan(B, mu)) return 1.0;
    double min_cov = 1.0;
    for (int v = 0; v < D.n; v++) {
        double cov = 0.0;
        for (int i = 0; i < m; i++) if ((n1s[i] >> v) & 1) cov += mu[i];
        min_cov = min(min_cov, cov);
    }
    return min_cov;
}

int main() {
    mt19937 rng(424242);
    for (int mode = 0; mode < 3; mode++) {
        // mode 0: general (sparse/medium/dense), mode 1: alpha <= 2, mode 2: alpha <= 3
        double best_cov = 1.0, best_pure = 1.0;
        Digraph bestD{}, bestPureD{};
        int evals = 0;
        for (int n : {5, 6, 7, 8, 9, 10}) {
            for (int r = 0; r < 60; r++) {
                Digraph D{}; D.n = n;
                double p = (mode == 1) ? 0.6 : ((r % 3 == 0) ? 0.25 : ((r % 3 == 1) ? 0.45 : 0.7));
                for (int u = 0; u < n; u++) {
                    for (int v = 0; v < n; v++) {
                        if (u != v && (double)(rng() % 1000) / 1000.0 < p) {
                            D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u);
                        }
                    }
                }
                if (mode == 1 && !alpha_le_k(D, 2)) continue;
                if (mode == 2 && !alpha_le_k(D, 3)) continue;
                double pm = 1.0; int nq = 0;
                double cur = eval_bsub_and_pure(D, pm, nq);
                evals++;
                if (cur < best_cov - 1e-9) { best_cov = cur; bestD = D; }
                if (pm < best_pure - 1e-9) { best_pure = pm; bestPureD = D; }
                for (int step = 0; step < 120; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    Digraph D2 = D;
                    D2.adj[u] ^= (1u << v); D2.in_adj[v] ^= (1u << u);
                    if (mode == 1 && !alpha_le_k(D2, 2)) continue;
                    if (mode == 2 && !alpha_le_k(D2, 3)) continue;
                    double pm2 = 1.0; int nq2 = 0;
                    double val = eval_bsub_and_pure(D2, pm2, nq2);
                    if (nq2 > 55) continue;
                    evals++;
                    double temp = 0.04 * (1.0 - (double)step / 120.0) + 0.002;
                    if (val <= cur || exp((cur - val) / temp) > (double)(rng() % 10000) / 10000.0) {
                        D = D2; cur = val;
                    }
                    if (val < best_cov - 1e-9) { best_cov = val; bestD = D2; }
                    if (pm2 < best_pure - 1e-9) { best_pure = pm2; bestPureD = D2; }
                }
            }
        }
        const char* mnames[3] = {"GENERAL (sparse..dense)", "ALPHA <= 2", "ALPHA <= 3"};
        cout << "Mode " << mnames[mode] << " (evals=" << evals << "): min cov_sub = " << best_cov
             << ", min pure_eq_cov = " << best_pure << "\n";
        if (best_cov < 0.5 - 1e-6) {
            cout << "  B_sub CE (n=" << bestD.n << ") adj=[";
            for (int u = 0; u < bestD.n; u++) cout << bestD.adj[u] << (u + 1 < bestD.n ? "," : "");
            cout << "]\n";
        }
        if (best_pure < 0.5 - 1e-6) {
            cout << "  Pure-eq CE (n=" << bestPureD.n << ") adj=[";
            for (int u = 0; u < bestPureD.n; u++) cout << bestPureD.adj[u] << (u + 1 < bestPureD.n ? "," : "");
            cout << "]\n";
        }
    }
    return 0;
}
