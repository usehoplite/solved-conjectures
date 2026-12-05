#include <bits/stdc++.h>
using namespace std;

// Fast dense simplex solver for:
// minimize c^T x subject to A x <= b, x >= 0 (or with equality via 2-phase)
// Here we solve:
// variables: w_0..w_{n-1} >= 0, t >= 0
// minimize t
// subject to:
//   sum w_i = 1
//   for each IS S: sum_{v in S} w_v - sum_{u in N+(S)} w_u <= 0   (Heavy-IS-free)
//   for each Q in family: sum_{v in N+[Q]} w_v - t <= 0
//   optional: for each IS I: sum_{v in N+[I]} w_v - sum_{v in N+[I*]} w_v <= 0
// Let's implement a clean 2-phase Simplex in double with Bland's rule.

struct LPResult {
    bool feasible = false;
    double obj = 1e9;
    vector<double> x;
};

LPResult solve_lp(int nvars, const vector<vector<double>>& A_le, const vector<double>& b_le,
                  const vector<vector<double>>& A_eq, const vector<double>& b_eq,
                  const vector<double>& c_obj) {
    // Minimize c_obj^T x subject to A_le x <= b_le, A_eq x = b_eq, x >= 0.
    int mle = (int)A_le.size();
    int meq = (int)A_eq.size();
    int m = mle + meq;
    // Standard form: A_le x + s = b_le (flip sign if b_le < 0 and add art), A_eq x + art = b_eq
    int n_slack = mle;
    vector<int> row_sign(m, 1);
    vector<int> art_cols;
    for (int i = 0; i < mle; ++i) {
        if (b_le[i] < -1e-12) {
            row_sign[i] = -1;
            art_cols.push_back(i);
        }
    }
    for (int i = 0; i < meq; ++i) {
        if (b_eq[i] < -1e-12) row_sign[mle + i] = -1;
        art_cols.push_back(mle + i);
    }
    int n_art = (int)art_cols.size();
    int ncols = nvars + n_slack + n_art;
    vector<vector<double>> T(m + 1, vector<double>(ncols + 1, 0.0));
    vector<int> basis(m, -1);

    int cur_art = nvars + n_slack;
    for (int i = 0; i < mle; ++i) {
        double sgn = row_sign[i];
        for (int j = 0; j < nvars; ++j) T[i][j] = sgn * A_le[i][j];
        T[i][nvars + i] = sgn;
        T[i][ncols] = sgn * b_le[i];
        if (row_sign[i] == 1) {
            basis[i] = nvars + i;
        } else {
            T[i][cur_art] = 1.0;
            basis[i] = cur_art++;
        }
    }
    for (int i = 0; i < meq; ++i) {
        int r = mle + i;
        double sgn = row_sign[r];
        for (int j = 0; j < nvars; ++j) T[r][j] = sgn * A_eq[i][j];
        T[r][ncols] = sgn * b_eq[i];
        T[r][cur_art] = 1.0;
        basis[r] = cur_art++;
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

    auto run_simplex = [&](int active_cols) -> bool {
        int max_iter = 2000;
        for (int it = 0; it < max_iter; ++it) {
            int pc = -1;
            double best = -1e-10;
            for (int j = 0; j < active_cols; ++j) {
                if (T[m][j] < best) {
                    best = T[m][j];
                    pc = j;
                    break; // Bland's rule
                }
            }
            if (pc == -1) return true;
            int pr = -1;
            double best_ratio = 1e30;
            for (int i = 0; i < m; ++i) {
                if (T[i][pc] > 1e-10) {
                    double r = T[i][ncols] / T[i][pc];
                    if (r < best_ratio - 1e-12 || (fabs(r - best_ratio) <= 1e-12 && basis[i] < basis[pr])) {
                        best_ratio = r;
                        pr = i;
                    }
                }
            }
            if (pr == -1) return false; // unbounded
            pivot(pr, pc);
        }
        return false;
    };

    // Phase 1: minimize sum of artificials
    if (n_art > 0) {
        fill(T[m].begin(), T[m].end(), 0.0);
        for (int j = nvars + n_slack; j < ncols; ++j) T[m][j] = 1.0;
        for (int i = 0; i < m; ++i) {
            if (basis[i] >= nvars + n_slack) {
                for (int j = 0; j <= ncols; ++j) T[m][j] -= T[i][j];
            }
        }
        if (!run_simplex(ncols)) return {};
        if (-T[m][ncols] > 1e-7) return {}; // infeasible
        // Drive artificials out of basis if any
        for (int i = 0; i < m; ++i) {
            if (basis[i] >= nvars + n_slack) {
                int pc = -1;
                for (int j = 0; j < nvars + n_slack; ++j) {
                    if (fabs(T[i][j]) > 1e-9) { pc = j; break; }
                }
                if (pc != -1) pivot(i, pc);
            }
        }
    }

    // Phase 2
    fill(T[m].begin(), T[m].end(), 0.0);
    for (int j = 0; j < nvars; ++j) T[m][j] = c_obj[j];
    for (int i = 0; i < m; ++i) {
        int b = basis[i];
        if (b < nvars && fabs(T[m][b]) > 1e-15) {
            double f = T[m][b];
            for (int j = 0; j <= ncols; ++j) T[m][j] -= f * T[i][j];
        }
    }
    if (!run_simplex(nvars + n_slack)) return {};
    LPResult res;
    res.feasible = true;
    res.obj = -T[m][ncols];
    res.x.assign(nvars, 0.0);
    for (int i = 0; i < m; ++i) {
        if (basis[i] < nvars) res.x[basis[i]] = max(0.0, T[i][ncols]);
    }
    return res;
}

int n;
uint32_t outm[16], inm[16];

bool is_sc() {
    uint32_t full = (1u << n) - 1;
    // BFS from 0 forward and backward
    uint32_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = outm[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != full) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = inm[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == full;
}

bool is_alpha_le_2() {
    uint32_t adj[16];
    for (int i = 0; i < n; ++i) adj[i] = outm[i] | inm[i] | (1u << i);
    for (int i = 0; i < n; ++i) {
        uint32_t ni = ((1u << n) - 1) & ~adj[i];
        for (uint32_t m1 = ni & ~((1u << (i + 1)) - 1); m1; m1 &= m1 - 1) {
            int j = __builtin_ctz(m1);
            uint32_t nij = ni & ~adj[j];
            if (nij & ~((1u << (j + 1)) - 1)) return false;
        }
    }
    return true;
}

vector<uint32_t> get_all_is() {
    vector<uint32_t> iset;
    for (int i = 0; i < n; ++i) iset.push_back(1u << i);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (!((outm[i] >> j) & 1) && !((outm[j] >> i) & 1)) {
                iset.push_back((1u << i) | (1u << j));
            }
        }
    }
    return iset;
}

uint32_t closed_out(uint32_t S) {
    uint32_t res = S;
    for (uint32_t m = S; m; m &= m - 1) res |= outm[__builtin_ctz(m)];
    return res;
}

uint32_t open_out(uint32_t S) {
    uint32_t res = 0;
    for (uint32_t m = S; m; m &= m - 1) res |= outm[__builtin_ctz(m)];
    return res & ~S;
}

uint32_t reach2(uint32_t S) {
    uint32_t r1 = closed_out(S);
    uint32_t r2 = r1;
    for (uint32_t m = r1; m; m &= m - 1) r2 |= outm[__builtin_ctz(m)];
    return r2;
}

struct EvalRes {
    double min_all_qk = 1.0;
    double min_bhit = 1.0;
    double min_king = 1.0;
    uint32_t best_Istar = 0;
    int best_king_v = -1;
    vector<double> best_w_bhit;
    vector<double> best_w_all;
    vector<double> best_w_king;
};

EvalRes evaluate_graph() {
    EvalRes er;
    uint32_t full = (1u << n) - 1;
    auto iset = get_all_is();
    vector<uint32_t> qks;
    vector<uint32_t> non_qk_is;
    for (uint32_t S : iset) {
        if (reach2(S) == full) qks.push_back(S);
        else non_qk_is.push_back(S);
    }

    // Build HIS constraints: w(S) - w(N+(S)) <= 0
    vector<vector<double>> his_A;
    vector<double> his_b;
    for (uint32_t S : iset) {
        uint32_t op = open_out(S);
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
    vector<double> eq_b = {1.0};
    vector<double> c_obj(n + 1, 0.0);
    c_obj[n] = 1.0;

    // 1) All QKs under HIS
    {
        auto A = his_A;
        auto b = his_b;
        for (uint32_t Q : qks) {
            uint32_t cl = closed_out(Q);
            vector<double> row(n + 1, 0.0);
            for (int i = 0; i < n; ++i) if ((cl >> i) & 1) row[i] = 1.0;
            row[n] = -1.0;
            A.push_back(row);
            b.push_back(0.0);
        }
        auto res = solve_lp(n + 1, A, b, eq_A, eq_b, c_obj);
        if (res.feasible) {
            er.min_all_qk = res.obj;
            er.best_w_all.assign(res.x.begin(), res.x.begin() + n);
        } else {
            return er; // not HIS-feasible
        }
    }

    // 2) For each non-QK IS I*, check B(I*)_hit and king_hit when I* is w-max
    for (uint32_t Istar : non_qk_is) {
        uint32_t B = full & ~reach2(Istar);
        // Check if D[B] is semicomplete (always true if I* can be lex-max, quick filter)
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
        uint32_t cl_star = closed_out(Istar);
        for (uint32_t I : iset) {
            if (I == Istar) continue;
            uint32_t cl = closed_out(I);
            vector<double> row(n + 1, 0.0);
            for (int i = 0; i < n; ++i) {
                if ((cl >> i) & 1) row[i] += 1.0;
                if ((cl_star >> i) & 1) row[i] -= 1.0;
            }
            A.push_back(row);
            b.push_back(0.0);
        }

        // B(I*)_hit QKs
        auto A_bh = A;
        auto b_bh = b;
        int cnt_bh = 0;
        for (uint32_t Q : qks) {
            if (Q & B) {
                cnt_bh++;
                uint32_t cl = closed_out(Q);
                vector<double> row(n + 1, 0.0);
                for (int i = 0; i < n; ++i) if ((cl >> i) & 1) row[i] = 1.0;
                row[n] = -1.0;
                A_bh.push_back(row);
                b_bh.push_back(0.0);
            }
        }
        if (cnt_bh == 0) {
            // Check feasibility
            auto res = solve_lp(n + 1, A, b, eq_A, eq_b, c_obj);
            if (res.feasible) {
                er.min_bhit = 0.0;
                er.best_Istar = Istar;
                er.best_w_bhit.assign(res.x.begin(), res.x.begin() + n);
            }
        } else {
            auto res = solve_lp(n + 1, A_bh, b_bh, eq_A, eq_b, c_obj);
            if (res.feasible && res.obj < er.min_bhit) {
                er.min_bhit = res.obj;
                er.best_Istar = Istar;
                er.best_w_bhit.assign(res.x.begin(), res.x.begin() + n);
            }
        }

        // Also check weighted-king b* of D[B]: for each b_star in B that is a king of D[B]
        for (uint32_t mb = B; mb; mb &= mb - 1) {
            int bv = __builtin_ctz(mb);
            // Check if bv is a king of D[B]
            uint32_t r1 = (1u << bv) | (outm[bv] & B);
            uint32_t r2 = r1;
            for (uint32_t m = r1; m; m &= m - 1) r2 |= (outm[__builtin_ctz(m)] & B);
            if ((r2 & B) != B) continue;

            // Add constraint that bv maximizes w(N+_B[b]) among b in B
            auto A_k = A;
            auto b_k = b;
            uint32_t cl_bv = (1u << bv) | (outm[bv] & B);
            for (uint32_t m2 = B; m2; m2 &= m2 - 1) {
                int u = __builtin_ctz(m2);
                if (u == bv) continue;
                uint32_t cl_u = (1u << u) | (outm[u] & B);
                vector<double> row(n + 1, 0.0);
                for (int i = 0; i < n; ++i) {
                    if ((cl_u >> i) & 1) row[i] += 1.0;
                    if ((cl_bv >> i) & 1) row[i] -= 1.0;
                }
                A_k.push_back(row);
                b_k.push_back(0.0);
            }
            int cnt_k = 0;
            for (uint32_t Q : qks) {
                if ((Q >> bv) & 1) {
                    cnt_k++;
                    uint32_t cl = closed_out(Q);
                    vector<double> row(n + 1, 0.0);
                    for (int i = 0; i < n; ++i) if ((cl >> i) & 1) row[i] = 1.0;
                    row[n] = -1.0;
                    A_k.push_back(row);
                    b_k.push_back(0.0);
                }
            }
            if (cnt_k == 0) {
                auto res = solve_lp(n + 1, A_k, b_k, eq_A, eq_b, c_obj);
                if (res.feasible && 0.0 < er.min_king) {
                    er.min_king = 0.0;
                    er.best_king_v = bv;
                    er.best_Istar = Istar;
                    er.best_w_king.assign(res.x.begin(), res.x.begin() + n);
                }
            } else {
                auto res = solve_lp(n + 1, A_k, b_k, eq_A, eq_b, c_obj);
                if (res.feasible && res.obj < er.min_king) {
                    er.min_king = res.obj;
                    er.best_king_v = bv;
                    er.best_Istar = Istar;
                    er.best_w_king.assign(res.x.begin(), res.x.begin() + n);
                }
            }
        }
    }
    return er;
}

void print_graph(int nn, uint32_t om[16], const vector<double>& w) {
    cout << "  n=" << nn << " arcs: [";
    bool first = true;
    for (int i = 0; i < nn; ++i)
        for (int j = 0; j < nn; ++j)
            if ((om[i] >> j) & 1) {
                if (!first) cout << ", ";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
    cout << "]\n  w: [";
    for (int i = 0; i < nn; ++i) {
        if (i) cout << ", ";
        cout << fixed << setprecision(5) << w[i];
    }
    cout << "]\n";
}

int main() {
    mt19937 rng(42);
    auto t0 = chrono::steady_clock::now();
    long long total_sc_his = 0;
    double glob_all = 1.0, glob_bhit = 1.0, glob_king = 1.0;
    int glob_all_n = 0, glob_bhit_n = 0, glob_king_n = 0;
    uint32_t best_all_om[16], best_bhit_om[16], best_king_om[16];
    vector<double> best_all_w, best_bhit_w, best_king_w;
    uint32_t best_bhit_I = 0, best_king_I = 0;
    int best_king_v = -1;

    for (int round = 0; ; ++round) {
        double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (elapsed > 22.0) break;

        n = 6 + (round % 5); // n = 6, 7, 8, 9, 10
        // Generate random co-bipartite or alpha<=2 graph
        // Co-bipartite: two cliques of sizes a and n-a, with random edges between them
        int mode = round % 3;
        memset(outm, 0, sizeof(outm));
        memset(inm, 0, sizeof(inm));
        auto add_arc = [&](int u, int v) { outm[u] |= (1u << v); inm[v] |= (1u << u); };

        if (mode == 0) {
            // Co-bipartite with digons
            int a = n / 2;
            for (int i = 0; i < a; ++i)
                for (int j = i + 1; j < a; ++j) {
                    int r = rng() % 5;
                    if (r < 2) add_arc(i, j);
                    else if (r < 4) add_arc(j, i);
                    else { add_arc(i, j); add_arc(j, i); }
                }
            for (int i = a; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    int r = rng() % 5;
                    if (r < 2) add_arc(i, j);
                    else if (r < 4) add_arc(j, i);
                    else { add_arc(i, j); add_arc(j, i); }
                }
            int p = 20 + (rng() % 60);
            for (int i = 0; i < a; ++i)
                for (int j = a; j < n; ++j) {
                    if ((int)(rng() % 100) < p) {
                        int r = rng() % 5;
                        if (r < 2) add_arc(i, j);
                        else if (r < 4) add_arc(j, i);
                        else { add_arc(i, j); add_arc(j, i); }
                    }
                }
        } else {
            // Random dense digraph, repair alpha<=2 by adding arcs to 3-IS
            int p_arc = 55 + (rng() % 35);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    if ((int)(rng() % 100) < p_arc) {
                        int r = (mode == 1) ? (rng() % 2) : (rng() % 5);
                        if (r == 0 || r == 1 && mode == 2) add_arc(i, j);
                        else if (r == 1 || r == 2 || r == 3) add_arc(j, i);
                        else { add_arc(i, j); add_arc(j, i); }
                    }
                }
            // Repair alpha <= 2
            while (!is_alpha_le_2()) {
                uint32_t adj[16];
                for (int i = 0; i < n; ++i) adj[i] = outm[i] | inm[i] | (1u << i);
                bool fixed = false;
                for (int i = 0; i < n && !fixed; ++i)
                    for (int j = i + 1; j < n && !fixed; ++j)
                        if (!((adj[i] >> j) & 1))
                            for (int k = j + 1; k < n && !fixed; ++k)
                                if (!((adj[i] >> k) & 1) && !((adj[j] >> k) & 1)) {
                                    int pair_pick = rng() % 3;
                                    int u = (pair_pick == 0) ? i : (pair_pick == 1 ? i : j);
                                    int v = (pair_pick == 0) ? j : (pair_pick == 1 ? k : k);
                                    if (rng() & 1) add_arc(u, v); else add_arc(v, u);
                                    fixed = true;
                                }
            }
        }

        if (!is_sc()) continue;
        // Run short SA hill-climbing to minimize min_bhit (and min_king)
        EvalRes cur = evaluate_graph();
        if (cur.best_w_all.empty()) continue;
        total_sc_his++;

        auto update_globs = [&](const EvalRes& er) {
            if (er.min_all_qk < glob_all - 1e-9) {
                glob_all = er.min_all_qk; glob_all_n = n;
                memcpy(best_all_om, outm, sizeof(outm)); best_all_w = er.best_w_all;
            }
            if (er.min_bhit < glob_bhit - 1e-9) {
                glob_bhit = er.min_bhit; glob_bhit_n = n; best_bhit_I = er.best_Istar;
                memcpy(best_bhit_om, outm, sizeof(outm)); best_bhit_w = er.best_w_bhit;
            }
            if (er.min_king < glob_king - 1e-9) {
                glob_king = er.min_king; glob_king_n = n; best_king_I = er.best_Istar; best_king_v = er.best_king_v;
                memcpy(best_king_om, outm, sizeof(outm)); best_king_w = er.best_w_king;
            }
        };
        update_globs(cur);

        double cur_score = min(cur.min_bhit, cur.min_king);
        for (int step = 0; step < 30; ++step) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            uint32_t old_om[16], old_im[16];
            memcpy(old_om, outm, sizeof(outm));
            memcpy(old_im, inm, sizeof(inm));

            // Toggle arc u->v
            if ((outm[u] >> v) & 1) {
                outm[u] &= ~(1u << v); inm[v] &= ~(1u << u);
            } else {
                outm[u] |= (1u << v); inm[v] |= (1u << u);
            }
            if (!is_sc() || !is_alpha_le_2()) {
                memcpy(outm, old_om, sizeof(outm));
                memcpy(inm, old_im, sizeof(inm));
                continue;
            }
            EvalRes nxt = evaluate_graph();
            if (nxt.best_w_all.empty()) {
                memcpy(outm, old_om, sizeof(outm));
                memcpy(inm, old_im, sizeof(inm));
                continue;
            }
            total_sc_his++;
            update_globs(nxt);
            double nxt_score = min(nxt.min_bhit, nxt.min_king);
            if (nxt_score <= cur_score + 0.02) {
                cur_score = nxt_score;
            } else {
                memcpy(outm, old_om, sizeof(outm));
                memcpy(inm, old_im, sizeof(inm));
            }
        }
    }

    cout << "Total SC+HIS alpha<=2 LP-evaluated graphs: " << total_sc_his << "\n";
    cout << "Global min Plain WLQK (all QKs): " << fixed << setprecision(6) << glob_all << "\n";
    if (glob_all_n) print_graph(glob_all_n, best_all_om, best_all_w);
    cout << "Global min B(I*)_hit: " << fixed << setprecision(6) << glob_bhit << " (I*=" << best_bhit_I << ")\n";
    if (glob_bhit_n) print_graph(glob_bhit_n, best_bhit_om, best_bhit_w);
    cout << "Global min weighted-king_hit: " << fixed << setprecision(6) << glob_king << " (I*=" << best_king_I << ", b*=" << best_king_v << ")\n";
    if (glob_king_n) print_graph(glob_king_n, best_king_om, best_king_w);
    return 0;
}
