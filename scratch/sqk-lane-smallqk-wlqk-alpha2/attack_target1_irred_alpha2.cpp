#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

static double solve_game_val(int m, int k, const double* M, vector<double>* dual_w = nullptr) {
    if (k == 0) return 0.0;
    for (int i = 0; i < m; ++i) {
        double mx = 0.0;
        for (int j = 0; j < k; ++j) mx = max(mx, M[i * k + j]);
        if (mx <= 1e-12) return 0.0;
    }
    int rows = k + 1;
    int cols = m + k + 1;
    vector<double> T(rows * cols, 0.0);
    vector<int> basis(k);
    for (int j = 0; j < k; ++j) {
        for (int i = 0; i < m; ++i) T[j * cols + i] = M[i * k + j];
        T[j * cols + (m + j)] = 1.0;
        T[j * cols + (cols - 1)] = 1.0;
        basis[j] = m + j;
    }
    for (int i = 0; i < m; ++i) T[k * cols + i] = -1.0;

    for (int iter = 0; iter < 500; ++iter) {
        int enter = -1;
        double best = -1e-11;
        for (int c = 0; c < cols - 1; ++c) {
            if (T[k * cols + c] < best) {
                best = T[k * cols + c];
                enter = c;
            }
        }
        if (enter == -1) break;
        int leave = -1;
        double min_ratio = 1e100;
        for (int r = 0; r < k; ++r) {
            double a = T[r * cols + enter];
            if (a > 1e-12) {
                double ratio = T[r * cols + (cols - 1)] / a;
                if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && basis[r] < basis[leave])) {
                    min_ratio = ratio;
                    leave = r;
                }
            }
        }
        if (leave == -1) return 0.0;
        double piv = T[leave * cols + enter];
        double inv_piv = 1.0 / piv;
        for (int c = 0; c < cols; ++c) T[leave * cols + c] *= inv_piv;
        for (int r = 0; r < rows; ++r) {
            if (r == leave) continue;
            double factor = T[r * cols + enter];
            if (fabs(factor) > 1e-15) {
                for (int c = 0; c < cols; ++c) {
                    T[r * cols + c] -= factor * T[leave * cols + c];
                }
            }
        }
        basis[leave] = enter;
    }
    double obj = T[k * cols + (cols - 1)];
    if (dual_w) {
        dual_w->assign(m, 0.0);
        for (int r = 0; r < k; ++r) {
            if (basis[r] < m) (*dual_w)[basis[r]] = T[r * cols + (cols - 1)] / obj;
        }
    }
    return (obj > 1e-12) ? (1.0 / obj) : 0.0;
}

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    uint32_t all_mask;

    void init(int n_) {
        n = n_;
        all_mask = (1u << n) - 1u;
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void set_arc(int u, int v, bool on) {
        if (u == v) return;
        if (on) {
            out[u] |= (1u << v);
            in[v] |= (1u << u);
        } else {
            out[u] &= ~(1u << v);
            in[v] &= ~(1u << u);
        }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t M(int u) const {
        return all_mask & ~(out[u] | in[u] | (1u << u));
    }
    uint32_t Npp(int u) const {
        uint32_t r = out[u] | (1u << u);
        uint32_t tmp = out[u];
        while (tmp) {
            int x = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            r |= out[x];
        }
        return r;
    }
    uint32_t B(int u) const {
        return all_mask & ~Npp(u);
    }
    bool is_alpha_le_2() const {
        for (int u = 0; u < n; ++u) {
            uint32_t mu = M(u);
            uint32_t tmp = mu;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                if (v <= u) continue;
                if (mu & M(v)) return false;
            }
        }
        return true;
    }
    int count_b_covered_pairs() const {
        int cnt = 0;
        for (int u = 0; u < n; ++u) {
            uint32_t bu = B(u);
            uint32_t mu = M(u);
            while (bu) {
                int b = __builtin_ctz(bu);
                bu &= bu - 1;
                if (((in[b] | (1u << b)) & mu) == 0) cnt++;
            }
        }
        return cnt;
    }
};

struct EvalResult {
    double lp_val;
    int num_not_sok;
    int num_b_cov;
    uint32_t sok_mask;
};

static EvalResult evaluate_sok_lp(const Digraph& D, vector<double>* dual_w = nullptr) {
    int n = D.n;
    uint32_t npp[20];
    uint32_t bu[20];
    uint32_t mu[20];
    for (int u = 0; u < n; ++u) {
        npp[u] = D.Npp(u);
        bu[u] = D.all_mask & ~npp[u];
        mu[u] = D.M(u);
    }

    int num_b_cov = 0;
    uint32_t sok_mask = 0;
    int num_not_sok = 0;

    for (int u = 0; u < n; ++u) {
        uint32_t btmp = bu[u];
        while (btmp) {
            int b = __builtin_ctz(btmp);
            btmp &= btmp - 1;
            if (((D.in[b] | (1u << b)) & mu[u]) == 0) num_b_cov++;
        }
        if (bu[u] == 0) {
            sok_mask |= (1u << u);
            continue;
        }
        if (mu[u] == 0) {
            num_not_sok++;
            continue;
        }
        int m_verts[20], nm = 0;
        int mqk_verts[20], nmqk = 0;
        uint32_t mtmp = mu[u];
        while (mtmp) {
            int x = __builtin_ctz(mtmp);
            mtmp &= mtmp - 1;
            m_verts[nm++] = x;
            if ((bu[u] & ~npp[x]) == 0) {
                mqk_verts[nmqk++] = x;
            }
        }
        if (nmqk == 0) {
            num_not_sok++;
            continue;
        }
        if (nmqk == nm) {
            sok_mask |= (1u << u);
            continue;
        }
        double mat[20 * 20];
        for (int i = 0; i < nm; ++i) {
            int v = m_verts[i];
            for (int j = 0; j < nmqk; ++j) {
                int x = mqk_verts[j];
                mat[i * nmqk + j] = (x == v || D.has_arc(x, v)) ? 1.0 : 0.0;
            }
        }
        double vcov = solve_game_val(nm, nmqk, mat);
        if (vcov >= 0.5 - 1e-9) {
            sok_mask |= (1u << u);
        } else {
            num_not_sok++;
        }
    }

    int sok_verts[20], nsok = 0;
    for (int u = 0; u < n; ++u) {
        if ((sok_mask >> u) & 1u) sok_verts[nsok++] = u;
    }
    if (nsok == 0) {
        return {0.0, num_not_sok, num_b_cov, sok_mask};
    }
    double mat[20 * 20];
    for (int v = 0; v < n; ++v) {
        for (int j = 0; j < nsok; ++j) {
            int u = sok_verts[j];
            if (u == v || D.has_arc(u, v)) mat[v * nsok + j] = 1.0;
            else if (!D.has_arc(v, u)) mat[v * nsok + j] = 0.5;
            else mat[v * nsok + j] = 0.0;
        }
    }
    double val = solve_game_val(n, nsok, mat, dual_w);
    return {val, num_not_sok, num_b_cov, sok_mask};
}

static void print_digraph(const Digraph& D, double val, const vector<double>& dw) {
    printf("n=%d lp_val=%.9f b_cov=%d alpha<=2=%d\n", D.n, val, D.count_b_covered_pairs(), (int)D.is_alpha_le_2());
    printf("arcs = [");
    bool first = true;
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.has_arc(u, v)) {
                if (!first) printf(", ");
                printf("(%d,%d)", u, v);
                first = false;
            }
        }
    }
    printf("]\n");
    if (!dw.empty()) {
        printf("dual_w = [");
        for (int i = 0; i < (int)dw.size(); ++i) {
            printf("%s%.6f", i ? ", " : "", dw[i]);
        }
        printf("]\n");
    }
}

int main() {
    mt19937_64 rng(20261204111ULL);
    int total_irred_evals = 0;
    int total_irred_ge2_notsok = 0;
    double global_min_irred = 1.0;
    Digraph best_D;
    best_D.n = 0;
    vector<double> best_dw;

    vector<int> ns = {8, 9, 10, 11, 12, 13, 14};
    for (int mode = 0; mode < 4; ++mode) {
        bool allow_digons = (mode & 1) != 0;
        bool cobip_only = (mode & 2) != 0;
        double mode_min = 1.0;
        int mode_irred = 0;
        int mode_ge2 = 0;

        for (int n : ns) {
            int restarts = (n <= 10) ? 120 : (n <= 12 ? 90 : 50);
            int steps = (n <= 10) ? 500 : (n <= 12 ? 400 : 250);

            for (int r = 0; r < restarts; ++r) {
                Digraph D;
                D.init(n);
                int split = n / 2;
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        bool same_side = (u < split && v < split) || (u >= split && v >= split);
                        int st;
                        if (same_side) {
                            st = allow_digons ? (rng() % 3) : (rng() % 2);
                        } else {
                            st = allow_digons ? (rng() % 4) : (rng() % 3);
                            if (!allow_digons && st == 2) st = 3;
                        }
                        if (st == 0) { D.set_arc(u, v, true); }
                        else if (st == 1) { D.set_arc(v, u, true); }
                        else if (st == 2) { D.set_arc(u, v, true); D.set_arc(v, u, true); }
                    }
                }

                EvalResult cur = evaluate_sok_lp(D);
                auto energy = [](const EvalResult& e) {
                    return e.lp_val + 0.08 * e.num_b_cov - 0.005 * min(e.num_not_sok, 4);
                };
                double cur_E = energy(cur);

                for (int s = 0; s < steps; ++s) {
                    double T = 0.04 * pow(0.01, (double)s / steps);
                    int u = rng() % n;
                    int v = rng() % (n - 1);
                    if (v >= u) v++;
                    if (u > v) swap(u, v);

                    bool old_uv = D.has_arc(u, v);
                    bool old_vu = D.has_arc(v, u);
                    int old_st = (old_uv ? 1 : 0) | (old_vu ? 2 : 0);

                    bool same_side = cobip_only && ((u < split && v < split) || (u >= split && v >= split));
                    int cand_st;
                    if (same_side) {
                        if (allow_digons) {
                            int choices[3] = {1, 2, 3};
                            cand_st = choices[rng() % 3];
                        } else {
                            cand_st = (old_st == 1) ? 2 : 1;
                        }
                    } else {
                        if (allow_digons) {
                            cand_st = rng() % 4;
                        } else {
                            int choices[3] = {0, 1, 2};
                            cand_st = choices[rng() % 3];
                        }
                    }
                    if (cand_st == old_st) continue;

                    D.set_arc(u, v, (cand_st & 1) != 0);
                    D.set_arc(v, u, (cand_st & 2) != 0);

                    if (cand_st == 0 && !cobip_only) {
                        if ((D.M(u) & D.M(v)) != 0) {
                            D.set_arc(u, v, old_uv);
                            D.set_arc(v, u, old_vu);
                            continue;
                        }
                    }

                    EvalResult nxt = evaluate_sok_lp(D);
                    if (nxt.num_b_cov == 0) {
                        total_irred_evals++;
                        mode_irred++;
                        if (nxt.num_not_sok >= 2) {
                            total_irred_ge2_notsok++;
                            mode_ge2++;
                        }
                        if (nxt.lp_val < mode_min) mode_min = nxt.lp_val;
                        if (nxt.lp_val < global_min_irred) {
                            global_min_irred = nxt.lp_val;
                            best_D = D;
                            evaluate_sok_lp(D, &best_dw);
                            if (global_min_irred < 0.5 - 1e-9) {
                                printf("\n!!! COUNTEREXAMPLE FOUND (mode=%d, n=%d) !!!\n", mode, n);
                                print_digraph(best_D, global_min_irred, best_dw);
                                fflush(stdout);
                                return 0;
                            }
                        }
                    }

                    double nxt_E = energy(nxt);
                    if (nxt_E <= cur_E || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_E - nxt_E) / T)) {
                        cur = nxt;
                        cur_E = nxt_E;
                    } else {
                        D.set_arc(u, v, old_uv);
                        D.set_arc(v, u, old_vu);
                    }
                }
            }
        }
        printf("mode=%d (digons=%d, cobip=%d): irred_evals=%d, ge2_notsok=%d, min_lp=%.6f\n",
               mode, (int)allow_digons, (int)cobip_only, mode_irred, mode_ge2, mode_min);
        fflush(stdout);
    }

    printf("\nSUMMARY: total_irred_evals=%d, ge2_notsok=%d, global_min_irred=%.6f\n",
           total_irred_evals, total_irred_ge2_notsok, global_min_irred);
    if (best_D.n > 0) {
        printf("Closest B-covered-irreducible digraph:\n");
        print_digraph(best_D, global_min_irred, best_dw);
    }
    return 0;
}
