#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t adj[24];
    uint32_t radj[24];
};

inline void rebuild_radj(Digraph &D) {
    for (int i = 0; i < D.n; ++i) D.radj[i] = 0;
    for (int i = 0; i < D.n; ++i) {
        uint32_t a = D.adj[i];
        while (a) {
            int j = __builtin_ctz(a);
            D.radj[j] |= (1u << i);
            a &= a - 1;
        }
    }
}

inline uint32_t n1(const Digraph &D, uint32_t S) {
    uint32_t r = S, t = S;
    while (t) { int u = __builtin_ctz(t); r |= D.adj[u]; t &= t - 1; }
    return r;
}

inline bool is_qk_in(const Digraph &D, uint32_t mask, uint32_t S) {
    if (!S || (S & ~mask)) return false;
    uint32_t r1 = S, t = S;
    while (t) {
        int u = __builtin_ctz(t);
        if (D.adj[u] & S) return false;
        r1 |= (D.adj[u] & mask);
        t &= t - 1;
    }
    uint32_t r2 = r1; t = r1;
    while (t) { int u = __builtin_ctz(t); r2 |= (D.adj[u] & mask); t &= t - 1; }
    return r2 == mask;
}

void enum_qks_in(const Digraph &D, uint32_t mask, vector<uint32_t> &out) {
    out.clear();
    int verts[24], k = 0;
    uint32_t t = mask;
    while (t) { verts[k++] = __builtin_ctz(t); t &= t - 1; }
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t r1) {
        if (idx == k) {
            if (!cur) return;
            uint32_t r2 = r1, tt = r1;
            while (tt) { int u = __builtin_ctz(tt); r2 |= (D.adj[u] & mask); tt &= tt - 1; }
            if (r2 == mask) out.push_back(cur);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, r1);
        if (((D.adj[v] | D.radj[v]) & cur) == 0) {
            dfs(idx + 1, cur | (1u << v), r1 | (1u << v) | (D.adj[v] & mask));
        }
    };
    dfs(0, 0, 0);
}

// For Z_k symmetric, compute only orbit-coverage rows of M-Comp (no need to store all rotations!)
void get_mcomp_orbit_rows(const Digraph &D, int B, int k, vector<vector<int>> &irows) {
    uint32_t full = (1u << D.n) - 1;
    irows.clear();
    vector<uint32_t> qms;
    for (int b = 0; b < B; ++b) {
        int u = b * k;
        uint32_t Mu = full & ~((1u << u) | D.adj[u] | D.radj[u]);
        auto add_q = [&](uint32_t q) {
            uint32_t cov = n1(D, q);
            vector<int> row(B);
            for (int bb = 0; bb < B; ++bb) {
                uint32_t om = ((1u << k) - 1) << (bb * k);
                row[bb] = __builtin_popcount(cov & om);
            }
            irows.push_back(row);
        };
        if (Mu == 0) {
            if (is_qk_in(D, full, 1u << u)) add_q(1u << u);
        } else {
            enum_qks_in(D, Mu, qms);
            for (uint32_t qm : qms) {
                uint32_t q = qm | (1u << u);
                if (is_qk_in(D, full, q)) add_q(q);
            }
        }
    }
    sort(irows.begin(), irows.end());
    irows.erase(unique(irows.begin(), irows.end()), irows.end());
}

double solve_min_max_general(int m, int n, const vector<vector<double>> &M) {
    if (m == 0) return 0.0;
    for (int j = 0; j < n; ++j) {
        bool any = false;
        for (int i = 0; i < m; ++i) if (M[i][j] > 1e-12) { any = true; break; }
        if (!any) return 0.0;
    }
    int cols = n + m + 1;
    vector<vector<double>> tab(m + 1, vector<double>(cols, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) tab[i][j] = M[i][j];
        tab[i][n + i] = 1.0;
        tab[i][cols - 1] = 1.0;
    }
    for (int j = 0; j < n; ++j) tab[m][j] = -1.0;
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) basis[i] = n + i;
    for (int iter = 0; iter < 600; ++iter) {
        int enter = -1;
        double best_c = -1e-11;
        for (int j = 0; j < n + m; ++j) {
            if (tab[m][j] < best_c) { best_c = tab[m][j]; enter = j; }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_r = 1e100;
        for (int i = 0; i < m; ++i) {
            if (tab[i][enter] > 1e-11) {
                double r = tab[i][cols - 1] / tab[i][enter];
                if (r < best_r - 1e-12 || (fabs(r - best_r) <= 1e-12 && basis[i] < basis[leave])) {
                    best_r = r; leave = i;
                }
            }
        }
        if (leave == -1) return 0.0;
        double piv = tab[leave][enter];
        for (int j = 0; j < cols; ++j) tab[leave][j] /= piv;
        for (int i = 0; i <= m; ++i) {
            if (i == leave) continue;
            double f = tab[i][enter];
            if (fabs(f) > 1e-14) {
                for (int j = 0; j < cols; ++j) tab[i][j] -= f * tab[leave][j];
            }
        }
        basis[leave] = enter;
    }
    double sy = tab[m][cols - 1];
    if (sy <= 1e-12) return 1.0;
    return 1.0 / sy;
}

struct ZkParams {
    int B, k;
    // intra[b][d] for d = 1..k/2: 0=none, 1=i->i+d, 2=i+d->i, 3=digon
    int intra[8][4];
    int inter[8][8][7];
};

void build_from_zk(const ZkParams &P, Digraph &D) {
    D.n = P.B * P.k;
    for (int i = 0; i < D.n; ++i) D.adj[i] = 0;
    for (int b = 0; b < P.B; ++b) {
        for (int d = 1; d <= P.k / 2; ++d) {
            int st = P.intra[b][d];
            if (st == 0) continue;
            for (int i = 0; i < P.k; ++i) {
                int u = b * P.k + i;
                int v = b * P.k + ((i + d) % P.k);
                if (st == 1 || st == 3) D.adj[u] |= (1u << v);
                if (st == 2 || st == 3) D.adj[v] |= (1u << u);
            }
        }
    }
    for (int b1 = 0; b1 < P.B; ++b1) {
        for (int b2 = b1 + 1; b2 < P.B; ++b2) {
            for (int sh = 0; sh < P.k; ++sh) {
                int st = P.inter[b1][b2][sh];
                if (st == 0) continue;
                for (int i = 0; i < P.k; ++i) {
                    int u = b1 * P.k + i;
                    int v = b2 * P.k + ((i + sh) % P.k);
                    if (st == 1 || st == 3) D.adj[u] |= (1u << v);
                    if (st == 2 || st == 3) D.adj[v] |= (1u << u);
                }
            }
        }
    }
    rebuild_radj(D);
}

int main() {
    mt19937 rng(777);
    // Test Z_k x B where k = 5, 7 (B = 2, 3, 4) and Z_3 x B (B = 4, 5, 6)
    vector<pair<int,int>> configs = {{2, 5}, {3, 5}, {4, 5}, {2, 7}, {3, 7}, {6, 3}};
    for (int digon : {0, 1}) {
        for (auto [B, k] : configs) {
            int n = B * k;
            double best = 1.0;
            Digraph bestD; bestD.n = n;
            int restarts = (n <= 15 ? 40 : 15);
            int steps = (n <= 15 ? 800 : 300);
            int evals = 0;
            for (int r = 0; r < restarts; ++r) {
                ZkParams P; P.B = B; P.k = k;
                for (int b = 0; b < B; ++b)
                    for (int d = 1; d <= k / 2; ++d)
                        P.intra[b][d] = rng() % (digon ? 4 : 3);
                for (int b1 = 0; b1 < B; ++b1)
                    for (int b2 = b1 + 1; b2 < B; ++b2)
                        for (int sh = 0; sh < k; ++sh)
                            P.inter[b1][b2][sh] = rng() % (digon ? 4 : 3);
                Digraph D; build_from_zk(P, D);
                vector<vector<int>> irows;
                get_mcomp_orbit_rows(D, B, k, irows);
                vector<vector<double>> M(irows.size(), vector<double>(B));
                for (size_t i = 0; i < irows.size(); ++i)
                    for (int b = 0; b < B; ++b) M[i][b] = (double)irows[i][b] / k;
                double cv = solve_min_max_general((int)M.size(), B, M);
                if (cv < best) { best = cv; bestD = D; }
                if (best < 0.4999) break;
                for (int st = 0; st < steps; ++st) {
                    ZkParams Q = P;
                    if (rng() % 4 == 0) {
                        int b = rng() % B;
                        int d = 1 + (rng() % (k / 2));
                        Q.intra[b][d] = rng() % (digon ? 4 : 3);
                    } else {
                        int b1 = rng() % B, b2 = rng() % B;
                        if (b1 == b2) continue;
                        if (b1 > b2) swap(b1, b2);
                        int sh = rng() % k;
                        Q.inter[b1][b2][sh] = rng() % (digon ? 4 : 3);
                    }
                    Digraph Dn; build_from_zk(Q, Dn);
                    ++evals;
                    get_mcomp_orbit_rows(Dn, B, k, irows);
                    M.assign(irows.size(), vector<double>(B));
                    for (size_t i = 0; i < irows.size(); ++i)
                        for (int b = 0; b < B; ++b) M[i][b] = (double)irows[i][b] / k;
                    double nv = solve_min_max_general((int)M.size(), B, M);
                    double T = 0.04 * pow(0.02, (double)st / steps);
                    if (nv <= cv || uniform_real_distribution<double>(0, 1)(rng) < exp((cv - nv) / T)) {
                        P = Q; D = Dn; cv = nv;
                        if (nv < best) {
                            best = nv; bestD = Dn;
                            if (nv < 0.4999) goto done_cfg;
                        }
                    }
                }
            }
            done_cfg:
            cout << "[WLQK] " << (digon ? "digon" : "ori  ") << " Z_" << k << "x" << B << " (n=" << n << ")"
                 << " evals=" << evals << " min_WLQK=" << fixed << setprecision(6) << best << endl;
            if (best < 0.4999) {
                cout << "  !!! COUNTEREXAMPLE FOUND FOR M-COMPLETION PLAIN WLQK !!!" << endl;
                cout << "n=" << bestD.n << " adj=[";
                for (int i = 0; i < bestD.n; ++i) { if (i) cout << ", "; cout << bestD.adj[i]; }
                cout << "]" << endl;
            }
        }
    }
    return 0;
}
