#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

double solve_game_max_min(const vector<vector<double>>& A) {
    int m = (int)A.size();
    int q = (int)A[0].size();
    int R = q, C = m + q;
    vector<vector<double>> tab(R + 1, vector<double>(C + 1, 0.0));
    for (int j = 0; j < q; j++) {
        for (int i = 0; i < m; i++) tab[j][i] = A[i][j] + 1.0;
        tab[j][m + j] = 1.0;
        tab[j][C] = 1.0;
    }
    for (int i = 0; i < m; i++) tab[R][i] = -1.0;
    vector<int> basis(R);
    for (int j = 0; j < q; j++) basis[j] = m + j;

    for (int iter = 0; iter < 4000; iter++) {
        int enter = -1;
        double best_rc = -1e-10;
        for (int c = 0; c < C; c++) {
            if (tab[R][c] < best_rc) { best_rc = tab[R][c]; enter = c; }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_rat = 1e100;
        for (int r = 0; r < R; r++) {
            if (tab[r][enter] > 1e-12) {
                double rat = tab[r][C] / tab[r][enter];
                if (rat < best_rat - 1e-12) { best_rat = rat; leave = r; }
            }
        }
        if (leave == -1) break;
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

inline uint32_t n1_mask(const Digraph& D, uint32_t S, uint32_t sub) {
    uint32_t out = S, m = S;
    while (m) { int u = __builtin_ctz(m); out |= (D.adj[u] & sub); m &= m - 1; }
    return out;
}
inline uint32_t n2_mask(const Digraph& D, uint32_t S, uint32_t sub) {
    return n1_mask(D, n1_mask(D, S, sub), sub);
}
inline bool is_indep(const Digraph& D, uint32_t S) {
    uint32_t m = S;
    while (m) { int u = __builtin_ctz(m); if (D.adj[u] & S) return false; m &= m - 1; }
    return true;
}
void enum_qks_rec(const Digraph& D, uint32_t sub, uint32_t avail, uint32_t cur, vector<uint32_t>& out) {
    if (avail == 0) { if (n2_mask(D, cur, sub) == sub) out.push_back(cur); return; }
    int u = __builtin_ctz(avail);
    uint32_t bit = 1u << u;
    enum_qks_rec(D, sub, avail ^ bit, cur, out);
    enum_qks_rec(D, sub, avail & ~(D.adj[u] | D.in_adj[u] | bit), cur | bit, out);
}
vector<uint32_t> get_qks(const Digraph& D, uint32_t sub) {
    vector<uint32_t> out;
    enum_qks_rec(D, sub, sub, 0, out);
    return out;
}

double eval_mode(const Digraph& D, uint32_t Q0_mask, int mode) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t U_mask = full ^ Q0_mask;
    auto allD = get_qks(D, full);
    vector<uint8_t> in_fam(allD.size(), 0);
    auto mark_subsets = [&](uint32_t L) {
        for (size_t i = 0; i < allD.size(); i++)
            if ((allD[i] & ~L) == 0) in_fam[i] = 1;
    };
    if (mode == 0) {
        // CL-Any-V-pruned
        for (int v = 0; v < D.n; v++) {
            uint32_t rem = full & ~n1_mask(D, 1u << v, full);
            for (uint32_t qp : get_qks(D, rem)) {
                uint32_t L = qp;
                if ((D.in_adj[v] & qp) == 0) L |= (1u << v);
                mark_subsets(L);
            }
        }
    } else {
        // Direct-2Step-U U A5-pruned
        vector<uint32_t> u_is;
        auto dfs_is = [&](auto&& self, uint32_t avail, uint32_t cur) -> void {
            if (avail == 0) { if (cur) u_is.push_back(cur); return; }
            int u = __builtin_ctz(avail); uint32_t bit = 1u << u;
            self(self, avail ^ bit, cur);
            self(self, avail & ~(D.adj[u] | D.in_adj[u] | bit), cur | bit);
        };
        dfs_is(dfs_is, U_mask, 0);
        for (uint32_t S : u_is) {
            uint32_t rem1 = full & ~n1_mask(D, S, full);
            for (uint32_t qp : get_qks(D, rem1)) {
                uint32_t L = qp, ms = S;
                while (ms) {
                    int s = __builtin_ctz(ms);
                    if ((D.in_adj[s] & qp) == 0) L |= (1u << s);
                    ms &= ms - 1;
                }
                mark_subsets(L);
            }
            uint32_t rem2 = full & ~n2_mask(D, S, full);
            for (uint32_t qp : get_qks(D, rem2)) {
                uint32_t F = S | qp;
                if (is_indep(D, F)) mark_subsets(F);
            }
        }
    }
    vector<int> qv;
    for (int v = 0; v < D.n; v++) if ((Q0_mask >> v) & 1) qv.push_back(v);
    int q = (int)qv.size();
    vector<vector<double>> A;
    for (size_t i = 0; i < allD.size(); i++) {
        if (!in_fam[i]) continue;
        vector<double> row(q, 0.0);
        for (int j = 0; j < q; j++) if ((allD[i] >> qv[j]) & 1) row[j] = 1.0;
        A.push_back(move(row));
    }
    if (A.empty()) return 1.0;
    return solve_game_max_min(A);
}

bool is_source_free(const Digraph& D) {
    for (int v = 0; v < D.n; v++) if (D.in_adj[v] == 0) return false;
    return true;
}

int main() {
    mt19937 rng(77777);
    const char* names[2] = {"CL-Any-V-pruned", "Direct-2Step-U U A5-pruned"};
    for (int oriented : {0, 1}) {
        cout << "\n=== DEEP SA (" << (oriented ? "ORIENTED" : "DIGONS") << ", n=6..10) ===\n";
        for (int mode = 0; mode < 2; mode++) {
            double best = 0.0;
            Digraph bestD{};
            uint32_t bestQ0 = 0;
            int evals = 0;
            for (int n : {6, 7, 8, 9, 10}) {
                for (int r = 0; r < 60; r++) {
                    int qsz = (n <= 7) ? 3 : (n / 2);
                    uint32_t Q0 = ((1u << qsz) - 1u) << (n - qsz);
                    Digraph D{}; D.n = n;
                    for (int u = 0; u < n; u++) {
                        for (int v = u + 1; v < n; v++) {
                            if (((Q0 >> u) & 1) && ((Q0 >> v) & 1)) continue;
                            int c = rng() % (oriented ? 3 : 4);
                            if (c == 1) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                            else if (c == 2) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                            else if (c == 3) {
                                D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u);
                                D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v);
                            }
                        }
                    }
                    for (int v = 0; v < n; v++) {
                        if (D.in_adj[v] == 0) {
                            int u = rng() % (n - qsz);
                            if (u == v) u = (u + 1) % (n - qsz);
                            D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u);
                            if (oriented) { D.adj[v] &= ~(1u << u); D.in_adj[u] &= ~(1u << v); }
                        }
                    }
                    double cur = eval_mode(D, Q0, mode);
                    evals++;
                    for (int step = 0; step < 150; step++) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        if (((Q0 >> u) & 1) && ((Q0 >> v) & 1)) continue;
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
                        if (!is_source_free(D2)) continue;
                        double val = eval_mode(D2, Q0, mode);
                        evals++;
                        double temp = 0.04 * (1.0 - (double)step / 150.0) + 0.002;
                        if (val >= cur || exp((val - cur) / temp) > (double)(rng() % 10000) / 10000.0) {
                            D = D2; cur = val;
                        }
                        if (val > best + 1e-9) { best = val; bestD = D2; bestQ0 = Q0; }
                    }
                }
            }
            cout << "  " << names[mode] << ": max = " << best << " (evals=" << evals
                 << ", n=" << bestD.n << ", Q0=" << bestQ0 << ")\n";
            if (best > 0.5 + 1e-6) {
                cout << "    FOUND CE! adj=[";
                for (int u = 0; u < bestD.n; u++) cout << bestD.adj[u] << (u + 1 < bestD.n ? "," : "");
                cout << "]\n";
            }
        }
    }
    return 0;
}
