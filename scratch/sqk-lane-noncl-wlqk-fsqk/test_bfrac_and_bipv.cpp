#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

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
    for (int iter = 0; iter < 8000; iter++) {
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
    for (int j = 0; j < m; j++) {
        double val = 0.0;
        for (int i = 0; i < m; i++) val += p_out[i] * M[i][j];
        if (val < -1e-5) return false;
    }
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
void enum_qks(const Digraph& D, uint32_t avail, uint32_t cur, uint32_t full, vector<uint32_t>& out, int cap = 80) {
    if ((int)out.size() > cap) return;
    if (avail == 0) { if (n2_mask(D, cur) == full) out.push_back(cur); return; }
    int u = __builtin_ctz(avail); uint32_t bit = 1u << u;
    enum_qks(D, avail ^ bit, cur, full, out, cap);
    enum_qks(D, avail & ~(D.adj[u] | D.in_adj[u] | bit), cur | bit, full, out, cap);
}

bool alpha_le_2(const Digraph& D) {
    uint32_t sym[16];
    for (int u = 0; u < D.n; u++) sym[u] = D.adj[u] | D.in_adj[u] | (1u << u);
    for (int a = 0; a < D.n; a++)
        for (int b = a + 1; b < D.n; b++) {
            if ((sym[a] >> b) & 1) continue;
            for (int c = b + 1; c < D.n; c++)
                if (!((sym[a] >> c) & 1) && !((sym[b] >> c) & 1)) return false;
        }
    return true;
}

double eval_bfrac(const Digraph& D, int& nq_out) {
    uint32_t full = (1u << D.n) - 1u;
    vector<uint32_t> qks;
    enum_qks(D, full, 0, full, qks, 75);
    nq_out = (int)qks.size();
    if (nq_out == 0 || nq_out > 75) return 1.0;
    int m = nq_out;
    vector<uint32_t> n1s(m);
    vector<double> sz(m);
    for (int i = 0; i < m; i++) {
        n1s[i] = n1_mask(D, qks[i]);
        sz[i] = (double)__builtin_popcount(qks[i]);
    }
    vector<vector<double>> B(m, vector<double>(m, 0.0));
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            double fij = (double)__builtin_popcount(qks[j] & n1s[i]) / sz[j];
            double fji = (double)__builtin_popcount(qks[i] & n1s[j]) / sz[i];
            B[i][j] = fij - fji;
            B[j][i] = -B[i][j];
        }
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
    // 1. Exhaustive n=3, 4
    for (int n : {3, 4}) {
        int arcs = n * (n - 1);
        double min_all = 1.0, min_a2 = 1.0;
        int fails_all = 0, fails_a2 = 0;
        Digraph worstD{};
        for (int mask = 0; mask < (1 << arcs); mask++) {
            Digraph D{}; D.n = n;
            int idx = 0;
            for (int u = 0; u < n; u++)
                for (int v = 0; v < n; v++) {
                    if (u == v) continue;
                    if ((mask >> idx) & 1) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                    idx++;
                }
            int nq = 0;
            double val = eval_bfrac(D, nq);
            if (val < min_all - 1e-9) { min_all = val; worstD = D; }
            if (val < 0.5 - 1e-6) fails_all++;
            if (alpha_le_2(D)) {
                if (val < min_a2 - 1e-9) min_a2 = val;
                if (val < 0.5 - 1e-6) fails_a2++;
            }
        }
        cout << "B_frac Exhaustive n=" << n << ": min_all=" << min_all << " (fails=" << fails_all
             << "), min_alpha<=2=" << min_a2 << " (fails=" << fails_a2 << ")\n";
    }

    // 2. Exhaustive oriented n=5
    {
        int n = 5;
        double min_all = 1.0, min_a2 = 1.0;
        int fails_all = 0, fails_a2 = 0;
        Digraph worstD{};
        for (int code = 0; code < 59049; code++) {
            Digraph D{}; D.n = n;
            int tmp = code;
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    int st = tmp % 3; tmp /= 3;
                    if (st == 1) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                    else if (st == 2) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                }
            int nq = 0;
            double val = eval_bfrac(D, nq);
            if (val < min_all - 1e-9) { min_all = val; worstD = D; }
            if (val < 0.5 - 1e-6) fails_all++;
            if (alpha_le_2(D)) {
                if (val < min_a2 - 1e-9) min_a2 = val;
                if (val < 0.5 - 1e-6) fails_a2++;
            }
        }
        cout << "B_frac Exhaustive ori n=5 (59049): min_all=" << min_all << " (fails=" << fails_all
             << "), min_alpha<=2=" << min_a2 << " (fails=" << fails_a2 << ")\n";
        if (fails_all > 0) {
            cout << "  worst ori n=5 adj=[";
            for (int u = 0; u < n; u++) cout << worstD.adj[u] << (u + 1 < n ? "," : "");
            cout << "]\n";
        }
    }

    // 3. Aggressive SA on n=6..11 (oriented + digons, general + alpha<=2)
    mt19937 rng(20261204);
    for (int mode = 0; mode < 3; mode++) {
        // 0: oriented general, 1: digons general, 2: alpha<=2 (digons+ori)
        double best = 1.0;
        Digraph bestD{};
        int evals = 0;
        for (int n : {6, 7, 8, 9, 10, 11}) {
            for (int r = 0; r < 80; r++) {
                Digraph D{}; D.n = n;
                for (int u = 0; u < n; u++) {
                    for (int v = u + 1; v < n; v++) {
                        int c = rng() % 10;
                        if (c < 4) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                        else if (c < 8) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                        else if (mode != 0 && c == 9) {
                            D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u);
                            D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v);
                        }
                    }
                }
                if (mode == 2 && !alpha_le_2(D)) continue;
                int nq = 0;
                double cur = eval_bfrac(D, nq);
                evals++;
                if (cur < best - 1e-9) { best = cur; bestD = D; }
                for (int step = 0; step < 150; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    Digraph D2 = D;
                    if (mode == 0) {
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
                    if (mode == 2 && !alpha_le_2(D2)) continue;
                    int nq2 = 0;
                    double val = eval_bfrac(D2, nq2);
                    if (nq2 > 75) continue;
                    evals++;
                    double temp = 0.03 * (1.0 - (double)step / 150.0) + 0.001;
                    if (val <= cur || exp((cur - val) / temp) > (double)(rng() % 10000) / 10000.0) {
                        D = D2; cur = val;
                    }
                    if (val < best - 1e-9) { best = val; bestD = D2; }
                }
            }
        }
        const char* mnames[3] = {"ORIENTED", "DIGONS  ", "ALPHA<=2"};
        cout << "B_frac SA " << mnames[mode] << " (n=6..11, evals=" << evals
             << "): min cov = " << best << " (n=" << bestD.n << ")\n";
        if (best < 0.5 - 1e-6) {
            cout << "  FOUND B_frac CE! adj=[";
            for (int u = 0; u < bestD.n; u++) cout << bestD.adj[u] << (u + 1 < bestD.n ? "," : "");
            cout << "]\n";
        }
    }
    return 0;
}
