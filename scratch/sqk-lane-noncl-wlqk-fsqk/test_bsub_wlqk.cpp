#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

// Solve skew-symmetric game M (m x m, M[i][j] = -M[j][i]):
// Find p in Delta_m s.t. for all j, sum_i p_i M[i][j] >= 0.
// Shift M by +2 (entries in [-1, 1] => [1, 3]), solve max sum z_i s.t. (M+2)^T z <= 1, z >= 0.
// Then p_i = z_i / sum(z).
bool solve_bipartisan(const vector<vector<double>>& M, vector<double>& p_out) {
    int m = (int)M.size();
    if (m == 1) {
        p_out = {1.0};
        return true;
    }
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
        int enter = -1;
        double best_rc = -1e-10;
        for (int c = 0; c < C; c++) {
            if (tab[R][c] < best_rc) {
                best_rc = tab[R][c];
                enter = c;
            }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_rat = 1e100;
        for (int r = 0; r < R; r++) {
            if (tab[r][enter] > 1e-12) {
                double rat = tab[r][C] / tab[r][enter];
                if (rat < best_rat - 1e-12) {
                    best_rat = rat;
                    leave = r;
                }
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
    for (int r = 0; r < R; r++) {
        if (basis[r] < m) {
            p_out[basis[r]] = max(0.0, tab[r][C]);
            s += p_out[basis[r]];
        }
    }
    if (s <= 1e-12) return false;
    for (int i = 0; i < m; i++) p_out[i] /= s;
    for (int j = 0; j < m; j++) {
        double val = 0.0;
        for (int i = 0; i < m; i++) val += p_out[i] * M[i][j];
        if (val < -1e-6) return false;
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
    while (m) {
        int u = __builtin_ctz(m);
        out |= D.adj[u];
        m &= m - 1;
    }
    return out;
}

inline uint32_t n2_mask(const Digraph& D, uint32_t S) {
    return n1_mask(D, n1_mask(D, S));
}

void enum_qks(const Digraph& D, uint32_t avail, uint32_t cur, uint32_t full, vector<uint32_t>& out) {
    if (avail == 0) {
        if (n2_mask(D, cur) == full) out.push_back(cur);
        return;
    }
    int u = __builtin_ctz(avail);
    uint32_t bit = 1u << u;
    enum_qks(D, avail ^ bit, cur, full, out);
    enum_qks(D, avail & ~(D.adj[u] | D.in_adj[u] | bit), cur | bit, full, out);
}

bool alpha_le_2(const Digraph& D) {
    uint32_t sym[16];
    for (int u = 0; u < D.n; u++) sym[u] = D.adj[u] | D.in_adj[u] | (1u << u);
    for (int a = 0; a < D.n; a++) {
        for (int b = a + 1; b < D.n; b++) {
            if ((sym[a] >> b) & 1) continue;
            for (int c = b + 1; c < D.n; c++) {
                if (!((sym[a] >> c) & 1) && !((sym[b] >> c) & 1)) return false;
            }
        }
    }
    return true;
}

double eval_bsub(const Digraph& D, int* n_qks_out = nullptr) {
    uint32_t full = (1u << D.n) - 1u;
    vector<uint32_t> qks;
    enum_qks(D, full, 0, full, qks);
    if (n_qks_out) *n_qks_out = (int)qks.size();
    int m = (int)qks.size();
    if (m == 0) return 0.0;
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
    vector<double> mu;
    if (!solve_bipartisan(B, mu)) return -1.0;
    double min_cov = 1.0;
    for (int v = 0; v < D.n; v++) {
        double cov = 0.0;
        for (int i = 0; i < m; i++) {
            if ((n1s[i] >> v) & 1) cov += mu[i];
        }
        min_cov = min(min_cov, cov);
    }
    return min_cov;
}

int main() {
    // 1. Exhaustive n=3 (all 64) and n=4 (all 4096)
    for (int n : {3, 4}) {
        int arcs = n * (n - 1);
        double min_all = 1.0, min_a2 = 1.0;
        int fails_all = 0, fails_a2 = 0;
        Digraph worstD{};
        for (int mask = 0; mask < (1 << arcs); mask++) {
            Digraph D{};
            D.n = n;
            int idx = 0;
            for (int u = 0; u < n; u++) {
                for (int v = 0; v < n; v++) {
                    if (u == v) continue;
                    if ((mask >> idx) & 1) {
                        D.adj[u] |= (1u << v);
                        D.in_adj[v] |= (1u << u);
                    }
                    idx++;
                }
            }
            double val = eval_bsub(D);
            if (val < min_all - 1e-9) {
                min_all = val;
                worstD = D;
            }
            if (val < 0.5 - 1e-7) fails_all++;
            if (alpha_le_2(D)) {
                if (val < min_a2 - 1e-9) min_a2 = val;
                if (val < 0.5 - 1e-7) fails_a2++;
            }
        }
        cout << "Exhaustive n=" << n << ": min_all=" << min_all << " (fails=" << fails_all
             << "), min_alpha<=2=" << min_a2 << " (fails=" << fails_a2 << ")\n";
        if (fails_all > 0) {
            cout << "  worst n=" << n << " adj=[";
            for (int u = 0; u < n; u++) cout << worstD.adj[u] << (u + 1 < n ? "," : "");
            cout << "]\n";
        }
    }

    // 2. Exhaustive oriented n=5 (all 3^10 = 59049)
    {
        int n = 5;
        int pairs = 10;
        int total = 59049;
        double min_all = 1.0, min_a2 = 1.0;
        int fails_all = 0, fails_a2 = 0;
        Digraph worstD{}, worstA2{};
        for (int code = 0; code < total; code++) {
            Digraph D{};
            D.n = n;
            int tmp = code;
            for (int u = 0; u < n; u++) {
                for (int v = u + 1; v < n; v++) {
                    int st = tmp % 3;
                    tmp /= 3;
                    if (st == 1) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                    else if (st == 2) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                }
            }
            double val = eval_bsub(D);
            if (val < min_all - 1e-9) { min_all = val; worstD = D; }
            if (val < 0.5 - 1e-7) fails_all++;
            if (alpha_le_2(D)) {
                if (val < min_a2 - 1e-9) { min_a2 = val; worstA2 = D; }
                if (val < 0.5 - 1e-7) fails_a2++;
            }
        }
        cout << "Exhaustive oriented n=5 (59049): min_all=" << min_all << " (fails=" << fails_all
             << "), min_alpha<=2=" << min_a2 << " (fails=" << fails_a2 << ")\n";
        if (fails_all > 0) {
            cout << "  worst ori n=5 adj=[";
            for (int u = 0; u < n; u++) cout << worstD.adj[u] << (u + 1 < n ? "," : "");
            cout << "]\n";
        }
        if (fails_a2 > 0) {
            cout << "  worst ori n=5 (alpha<=2) adj=[";
            for (int u = 0; u < n; u++) cout << worstA2.adj[u] << (u + 1 < n ? "," : "");
            cout << "]\n";
        }
    }

    // 3. SA on n=6..9 (general & alpha<=2, both oriented and digons)
    mt19937 rng(999);
    for (int only_a2 : {0, 1}) {
        double best_min = 1.0;
        Digraph bestD{};
        int evals = 0;
        for (int n : {6, 7, 8, 9}) {
            for (int restart = 0; restart < 30; restart++) {
                Digraph D{};
                D.n = n;
                // Start from random tournament (always alpha<=2)
                for (int u = 0; u < n; u++) {
                    for (int v = u + 1; v < n; v++) {
                        if (rng() & 1) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                        else { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                    }
                }
                double cur = eval_bsub(D);
                evals++;
                for (int step = 0; step < 100; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    Digraph D2 = D;
                    D2.adj[u] ^= (1u << v);
                    D2.in_adj[v] ^= (1u << u);
                    if (only_a2 && !alpha_le_2(D2)) continue;
                    int nq = 0;
                    double val = eval_bsub(D2, &nq);
                    if (nq > 40) continue; // keep simplex fast
                    evals++;
                    double temp = 0.05 * (1.0 - (double)step / 100.0) + 0.002;
                    if (val <= cur || exp((cur - val) / temp) > (double)(rng() % 10000) / 10000.0) {
                        D = D2;
                        cur = val;
                    }
                    if (val < best_min - 1e-9) {
                        best_min = val;
                        bestD = D2;
                    }
                }
            }
        }
        cout << "SA (only_alpha<=2=" << only_a2 << ", n=6..9, evals=" << evals
             << "): min cov_sub = " << best_min << " (n=" << bestD.n << ")\n";
        if (best_min < 0.5 - 1e-6) {
            cout << "  FOUND B_sub CE! adj=[";
            for (int u = 0; u < bestD.n; u++) cout << bestD.adj[u] << (u + 1 < bestD.n ? "," : "");
            cout << "]\n";
        }
    }
    return 0;
}
