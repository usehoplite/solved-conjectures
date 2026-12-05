#include <bits/stdc++.h>
using namespace std;

// Test specifically: under Heavy-IS-free + SC + alpha(D) <= 2,
// can max(Phi_1QK, B(I*)_hit) < 1/2?
// Also test: can B(I*)_hit < 1/2 under STRICT Heavy-IS-free (w(N+(S)) - w(S) >= eps, w_i >= eps)?

struct LPResult {
    bool feasible = false;
    double obj = 1e9;
    vector<double> x;
};

LPResult solve_lp(int nvars, const vector<vector<double>>& A_le, const vector<double>& b_le,
                  const vector<vector<double>>& A_eq, const vector<double>& b_eq,
                  const vector<double>& c_obj) {
    int mle = (int)A_le.size(), meq = (int)A_eq.size(), m = mle + meq;
    vector<int> row_sign(m, 1);
    int n_art = 0;
    for (int i = 0; i < mle; ++i) if (b_le[i] < -1e-12) { row_sign[i] = -1; n_art++; }
    for (int i = 0; i < meq; ++i) { if (b_eq[i] < -1e-12) row_sign[mle + i] = -1; n_art++; }
    int ncols = nvars + mle + n_art;
    vector<vector<double>> T(m + 1, vector<double>(ncols + 1, 0.0));
    vector<int> basis(m, -1);
    int cur_art = nvars + mle;
    for (int i = 0; i < mle; ++i) {
        double s = row_sign[i];
        for (int j = 0; j < nvars; ++j) T[i][j] = s * A_le[i][j];
        T[i][nvars + i] = s;
        T[i][ncols] = s * b_le[i];
        if (s == 1) basis[i] = nvars + i;
        else { T[i][cur_art] = 1.0; basis[i] = cur_art++; }
    }
    for (int i = 0; i < meq; ++i) {
        int r = mle + i; double s = row_sign[r];
        for (int j = 0; j < nvars; ++j) T[r][j] = s * A_eq[i][j];
        T[r][ncols] = s * b_eq[i];
        T[r][cur_art] = 1.0; basis[r] = cur_art++;
    }
    auto pivot = [&](int pr, int pc) {
        double inv = 1.0 / T[pr][pc];
        for (int j = 0; j <= ncols; ++j) T[pr][j] *= inv;
        for (int i = 0; i <= m; ++i) {
            if (i == pr) continue;
            double f = T[i][pc];
            if (fabs(f) < 1e-15) continue;
            for (int j = 0; j <= ncols; ++j) T[i][j] -= f * T[pr][j];
        }
        basis[pr] = pc;
    };
    auto run_simplex = [&](int active) -> bool {
        for (int it = 0; it < 2000; ++it) {
            int pc = -1;
            for (int j = 0; j < active; ++j) if (T[m][j] < -1e-10) { pc = j; break; }
            if (pc == -1) return true;
            int pr = -1; double best_r = 1e30;
            for (int i = 0; i < m; ++i) if (T[i][pc] > 1e-10) {
                double r = T[i][ncols] / T[i][pc];
                if (r < best_r - 1e-12 || (fabs(r - best_r) <= 1e-12 && basis[i] < basis[pr])) {
                    best_r = r; pr = i;
                }
            }
            if (pr == -1) return false;
            pivot(pr, pc);
        }
        return false;
    };
    if (n_art > 0) {
        for (int j = nvars + mle; j < ncols; ++j) T[m][j] = 1.0;
        for (int i = 0; i < m; ++i) if (basis[i] >= nvars + mle)
            for (int j = 0; j <= ncols; ++j) T[m][j] -= T[i][j];
        if (!run_simplex(ncols) || -T[m][ncols] > 1e-7) return {};
        for (int i = 0; i < m; ++i) if (basis[i] >= nvars + mle) {
            for (int j = 0; j < nvars + mle; ++j) if (fabs(T[i][j]) > 1e-9) { pivot(i, j); break; }
        }
    }
    fill(T[m].begin(), T[m].end(), 0.0);
    for (int j = 0; j < nvars; ++j) T[m][j] = c_obj[j];
    for (int i = 0; i < m; ++i) if (basis[i] < nvars && fabs(T[m][basis[i]]) > 1e-15) {
        double f = T[m][basis[i]];
        for (int j = 0; j <= ncols; ++j) T[m][j] -= f * T[i][j];
    }
    if (!run_simplex(nvars + mle)) return {};
    LPResult res; res.feasible = true; res.obj = -T[m][ncols]; res.x.assign(nvars, 0.0);
    for (int i = 0; i < m; ++i) if (basis[i] < nvars) res.x[basis[i]] = max(0.0, T[i][ncols]);
    return res;
}

int n;
uint32_t outm[16], inm[16];

bool is_sc() {
    uint32_t full = (1u << n) - 1, vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = outm[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != full) return false;
    vis = 1; q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = inm[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == full;
}

bool is_alpha_le_2() {
    uint32_t adj[16];
    for (int i = 0; i < n; ++i) adj[i] = outm[i] | inm[i] | (1u << i);
    uint32_t full = (1u << n) - 1;
    for (int i = 0; i < n; ++i) {
        uint32_t ni = full & ~adj[i];
        for (uint32_t m1 = ni & ~((1u << (i + 1)) - 1); m1; m1 &= m1 - 1) {
            int j = __builtin_ctz(m1);
            if ((ni & ~adj[j]) & ~((1u << (j + 1)) - 1)) return false;
        }
    }
    return true;
}

uint32_t cl(uint32_t S) {
    uint32_t r = S;
    for (uint32_t m = S; m; m &= m - 1) r |= outm[__builtin_ctz(m)];
    return r;
}
uint32_t r2(uint32_t S) { return cl(cl(S)); }

struct Res {
    double min_max_phi_bhit = 1.0;
    double min_strict_bhit = 1.0;
    uint32_t I_phi = 0, I_str = 0;
    vector<double> w_phi, w_str;
};

Res eval_graph() {
    Res er;
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> iset, qks, qks1, non_qk;
    for (int i = 0; i < n; ++i) iset.push_back(1u << i);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (!((outm[i] >> j) & 1) && !((outm[j] >> i) & 1))
                iset.push_back((1u << i) | (1u << j));
    for (uint32_t S : iset) {
        if (r2(S) == full) {
            qks.push_back(S);
            if (__builtin_popcount(S) == 1) qks1.push_back(S);
        } else non_qk.push_back(S);
    }
    if (non_qk.empty()) return er;

    vector<vector<double>> his_A;
    vector<double> his_b;
    for (uint32_t S : iset) {
        uint32_t op = cl(S) & ~S;
        vector<double> row(n + 1, 0.0);
        for (int i = 0; i < n; ++i) {
            if ((S >> i) & 1) row[i] = 1.0;
            else if ((op >> i) & 1) row[i] = -1.0;
        }
        his_A.push_back(row);
        his_b.push_back(0.0);
    }
    vector<vector<double>> eq_A(1, vector<double>(n + 1, 1.0));
    eq_A[0][n] = 0.0;
    vector<double> eq_b = {1.0}, c_obj(n + 1, 0.0);
    c_obj[n] = 1.0;

    for (uint32_t Istar : non_qk) {
        uint32_t B = full & ~r2(Istar);
        bool b_sc = true;
        for (uint32_t m1 = B; m1 && b_sc; m1 &= m1 - 1) {
            int u = __builtin_ctz(m1);
            for (uint32_t m2 = m1 & (m1 - 1); m2; m2 &= m2 - 1) {
                int v = __builtin_ctz(m2);
                if (!((outm[u] >> v) & 1) && !((outm[v] >> u) & 1)) { b_sc = false; break; }
            }
        }
        if (!b_sc) continue;

        auto A = his_A;
        auto b = his_b;
        uint32_t cl_star = cl(Istar);
        for (uint32_t I : iset) {
            if (I == Istar) continue;
            uint32_t cl_I = cl(I);
            vector<double> row(n + 1, 0.0);
            for (int i = 0; i < n; ++i) {
                if ((cl_I >> i) & 1) row[i] += 1.0;
                if ((cl_star >> i) & 1) row[i] -= 1.0;
            }
            A.push_back(row);
            b.push_back(0.0);
        }

        // 1) Minimize max(Phi_1QK, B(I*)_hit) under weak HIS
        {
            auto A1 = A; auto b1 = b;
            for (uint32_t Q : qks1) {
                uint32_t cQ = cl(Q);
                vector<double> row(n + 1, 0.0);
                for (int i = 0; i < n; ++i) if ((cQ >> i) & 1) row[i] = 1.0;
                row[n] = -1.0;
                A1.push_back(row); b1.push_back(0.0);
            }
            for (uint32_t Q : qks) {
                if (Q & B) {
                    uint32_t cQ = cl(Q);
                    vector<double> row(n + 1, 0.0);
                    for (int i = 0; i < n; ++i) if ((cQ >> i) & 1) row[i] = 1.0;
                    row[n] = -1.0;
                    A1.push_back(row); b1.push_back(0.0);
                }
            }
            auto res = solve_lp(n + 1, A1, b1, eq_A, eq_b, c_obj);
            if (res.feasible && res.obj < er.min_max_phi_bhit) {
                er.min_max_phi_bhit = res.obj;
                er.I_phi = Istar;
                er.w_phi.assign(res.x.begin(), res.x.begin() + n);
            }
        }

        // 2) Minimize B(I*)_hit under STRICT HIS (eps = 1e-3, w_i >= 1e-3)
        {
            auto A2 = A; auto b2 = b;
            // Tighten HIS constraints to <= -1e-3 and add w_i >= 1e-3
            for (size_t i = 0; i < his_A.size(); ++i) b2[i] = -1e-3;
            for (int i = 0; i < n; ++i) {
                vector<double> row(n + 1, 0.0);
                row[i] = -1.0;
                A2.push_back(row); b2.push_back(-1e-3);
            }
            int cnt_bh = 0;
            for (uint32_t Q : qks) {
                if (Q & B) {
                    cnt_bh++;
                    uint32_t cQ = cl(Q);
                    vector<double> row(n + 1, 0.0);
                    for (int i = 0; i < n; ++i) if ((cQ >> i) & 1) row[i] = 1.0;
                    row[n] = -1.0;
                    A2.push_back(row); b2.push_back(0.0);
                }
            }
            auto res = solve_lp(n + 1, A2, b2, eq_A, eq_b, c_obj);
            if (res.feasible) {
                double val = (cnt_bh == 0) ? 0.0 : res.obj;
                if (val < er.min_strict_bhit) {
                    er.min_strict_bhit = val;
                    er.I_str = Istar;
                    er.w_str.assign(res.x.begin(), res.x.begin() + n);
                }
            }
        }
    }
    return er;
}

void print_g(int nn, uint32_t om[16], const vector<double>& w) {
    cout << "  n=" << nn << " arcs=[";
    bool f = true;
    for (int i = 0; i < nn; ++i) for (int j = 0; j < nn; ++j) if ((om[i] >> j) & 1) { if (!f) cout << ","; cout << "(" << i << "," << j << ")"; f = false; }
    cout << "]\n  w=[";
    for (int i = 0; i < nn; ++i) { if (i) cout << ","; cout << fixed << setprecision(5) << w[i]; }
    cout << "]\n";
}

int main() {
    mt19937 rng(2026);
    auto t0 = chrono::steady_clock::now();
    long long evals = 0;
    double g_phi = 1.0, g_str = 1.0;
    int g_phi_n = 0, g_str_n = 0;
    uint32_t g_phi_om[16], g_str_om[16], g_phi_I = 0, g_str_I = 0;
    vector<double> g_phi_w, g_str_w;

    for (int round = 0; ; ++round) {
        if (chrono::duration<double>(chrono::steady_clock::now() - t0).count() > 22.0) break;
        n = 6 + (round % 5); // 6..10
        memset(outm, 0, sizeof(outm));
        memset(inm, 0, sizeof(inm));
        auto add_arc = [&](int u, int v) { outm[u] |= (1u << v); inm[v] |= (1u << u); };
        int p = 50 + (rng() % 40);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if ((int)(rng() % 100) < p) {
                    int r = rng() % 5;
                    if (r < 2) add_arc(i, j);
                    else if (r < 4) add_arc(j, i);
                    else { add_arc(i, j); add_arc(j, i); }
                }
        while (!is_alpha_le_2()) {
            uint32_t adj[16];
            for (int i = 0; i < n; ++i) adj[i] = outm[i] | inm[i] | (1u << i);
            bool fixed = false;
            for (int i = 0; i < n && !fixed; ++i)
                for (int j = i + 1; j < n && !fixed; ++j)
                    if (!((adj[i] >> j) & 1))
                        for (int k = j + 1; k < n && !fixed; ++k)
                            if (!((adj[i] >> k) & 1) && !((adj[j] >> k) & 1)) {
                                int u = i, v = j; int c = rng() % 3;
                                if (c == 1) { u = i; v = k; } else if (c == 2) { u = j; v = k; }
                                if (rng() & 1) add_arc(u, v); else add_arc(v, u);
                                fixed = true;
                            }
        }
        if (!is_sc()) continue;
        Res cur = eval_graph();
        evals++;
        auto upd = [&](const Res& r) {
            if (r.min_max_phi_bhit < g_phi - 1e-9) {
                g_phi = r.min_max_phi_bhit; g_phi_n = n; g_phi_I = r.I_phi;
                memcpy(g_phi_om, outm, sizeof(outm)); g_phi_w = r.w_phi;
            }
            if (r.min_strict_bhit < g_str - 1e-9) {
                g_str = r.min_strict_bhit; g_str_n = n; g_str_I = r.I_str;
                memcpy(g_str_om, outm, sizeof(outm)); g_str_w = r.w_str;
            }
        };
        upd(cur);
        double cs = min(cur.min_max_phi_bhit, cur.min_strict_bhit);
        for (int step = 0; step < 25; ++step) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            uint32_t oom[16], oim[16];
            memcpy(oom, outm, sizeof(outm)); memcpy(oim, inm, sizeof(inm));
            if ((outm[u] >> v) & 1) { outm[u] &= ~(1u << v); inm[v] &= ~(1u << u); }
            else { outm[u] |= (1u << v); inm[v] |= (1u << u); }
            if (!is_sc() || !is_alpha_le_2()) { memcpy(outm, oom, sizeof(outm)); memcpy(inm, oim, sizeof(inm)); continue; }
            Res nxt = eval_graph(); evals++;
            upd(nxt);
            double ns = min(nxt.min_max_phi_bhit, nxt.min_strict_bhit);
            if (ns <= cs + 0.02) cs = ns;
            else { memcpy(outm, oom, sizeof(outm)); memcpy(inm, oim, sizeof(inm)); }
        }
    }
    cout << "Total SA+LP evals: " << evals << "\n";
    cout << "Global min max(Phi_1QK, B(I*)_hit) under weak HIS: " << fixed << setprecision(6) << g_phi << " (I*=" << g_phi_I << ")\n";
    if (g_phi_n) print_g(g_phi_n, g_phi_om, g_phi_w);
    cout << "Global min B(I*)_hit under STRICT HIS (eps=1e-3): " << fixed << setprecision(6) << g_str << " (I*=" << g_str_I << ")\n";
    if (g_str_n) print_g(g_str_n, g_str_om, g_str_w);
    return 0;
}
