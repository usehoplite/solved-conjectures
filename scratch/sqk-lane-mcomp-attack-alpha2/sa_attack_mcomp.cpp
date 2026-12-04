#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t adj[16];
    uint32_t radj[16];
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

inline bool is_source_free(const Digraph &D) {
    for (int i = 0; i < D.n; ++i) if (D.radj[i] == 0) return false;
    return true;
}

inline uint32_t n1(const Digraph &D, uint32_t S) {
    uint32_t r = S, t = S;
    while (t) {
        int u = __builtin_ctz(t);
        r |= D.adj[u];
        t &= t - 1;
    }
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
    uint32_t r2 = r1;
    t = r1;
    while (t) {
        int u = __builtin_ctz(t);
        r2 |= (D.adj[u] & mask);
        t &= t - 1;
    }
    return r2 == mask;
}

void enum_qks_in(const Digraph &D, uint32_t mask, vector<uint32_t> &out) {
    out.clear();
    int verts[16], k = 0;
    uint32_t t = mask;
    while (t) { verts[k++] = __builtin_ctz(t); t &= t - 1; }
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t r1) {
        if (idx == k) {
            if (!cur) return;
            uint32_t r2 = r1, tt = r1;
            while (tt) {
                int u = __builtin_ctz(tt);
                r2 |= (D.adj[u] & mask);
                tt &= tt - 1;
            }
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

void get_mcomp(const Digraph &D, vector<uint32_t> &mc) {
    uint32_t full = (1u << D.n) - 1;
    mc.clear();
    vector<uint32_t> qms;
    for (int u = 0; u < D.n; ++u) {
        uint32_t Mu = full & ~((1u << u) | D.adj[u] | D.radj[u]);
        if (Mu == 0) {
            if (is_qk_in(D, full, 1u << u)) mc.push_back(1u << u);
        } else {
            enum_qks_in(D, Mu, qms);
            for (uint32_t qm : qms) {
                uint32_t q = qm | (1u << u);
                if (is_qk_in(D, full, q)) mc.push_back(q);
            }
        }
    }
    sort(mc.begin(), mc.end());
    mc.erase(unique(mc.begin(), mc.end()), mc.end());
}

void get_dpruned(const Digraph &D, const vector<uint32_t> &mc, vector<uint32_t> &dp) {
    uint32_t full = (1u << D.n) - 1;
    vector<uint32_t> allp;
    for (uint32_t q : mc) {
        for (uint32_t sub = q; sub > 0; sub = (sub - 1) & q) {
            if (is_qk_in(D, full, sub)) allp.push_back(sub);
        }
    }
    sort(allp.begin(), allp.end());
    allp.erase(unique(allp.begin(), allp.end()), allp.end());
    dp.clear();
    for (uint32_t q : allp) {
        bool minimal = true;
        for (uint32_t p : allp) {
            if (p != q && (p & q) == p) { minimal = false; break; }
        }
        if (minimal) dp.push_back(q);
    }
}

double solve_min_max(int m, int n, const vector<uint32_t> &row_masks) {
    if (m == 0) return 0.0;
    for (int j = 0; j < n; ++j) {
        bool any = false;
        for (int i = 0; i < m; ++i) if ((row_masks[i] >> j) & 1) { any = true; break; }
        if (!any) return 0.0;
    }
    uint32_t alln = (1u << n) - 1;
    for (int i = 0; i < m; ++i) if ((row_masks[i] & alln) == alln) return 1.0;

    int cols = n + m + 1;
    vector<vector<double>> tab(m + 1, vector<double>(cols, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) tab[i][j] = ((row_masks[i] >> j) & 1) ? 1.0 : 0.0;
        tab[i][n + i] = 1.0;
        tab[i][cols - 1] = 1.0;
    }
    for (int j = 0; j < n; ++j) tab[m][j] = -1.0;
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) basis[i] = n + i;

    for (int iter = 0; iter < 500; ++iter) {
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

double eval_wlqk(const Digraph &D, const vector<uint32_t> &mc) {
    if (mc.empty()) return 0.0;
    vector<uint32_t> rows;
    rows.reserve(mc.size());
    for (uint32_t q : mc) rows.push_back(n1(D, q));
    return solve_min_max((int)rows.size(), D.n, rows);
}

double eval_fsqk(const Digraph &D, const vector<uint32_t> &dp, uint32_t &best_q0) {
    if (dp.empty()) return 1.0;
    best_q0 = 0;
    double best = 0.0;
    uint32_t full = (1u << D.n) - 1;
    function<void(uint32_t, uint32_t, uint32_t)> bron = [&](uint32_t R, uint32_t P, uint32_t X) {
        if (P == 0 && X == 0) {
            for (uint32_t q : dp) if ((q & R) == 0) return;
            int verts[16], k = 0;
            uint32_t t = R;
            while (t) { verts[k++] = __builtin_ctz(t); t &= t - 1; }
            vector<uint32_t> rows;
            rows.reserve(dp.size());
            for (uint32_t q : dp) {
                uint32_t rm = 0;
                for (int j = 0; j < k; ++j) if (!((q >> verts[j]) & 1)) rm |= (1u << j);
                rows.push_back(rm);
            }
            double val = 1.0 - solve_min_max((int)rows.size(), k, rows);
            if (val > best) { best = val; best_q0 = R; }
            return;
        }
        uint32_t PX = P | X;
        int u = __builtin_ctz(PX);
        uint32_t non_nb_u = full & ~((1u << u) | D.adj[u] | D.radj[u]);
        uint32_t cands = P & ~non_nb_u;
        while (cands) {
            int v = __builtin_ctz(cands);
            uint32_t non_nb_v = full & ~((1u << v) | D.adj[v] | D.radj[v]);
            bron(R | (1u << v), P & non_nb_v, X & non_nb_v);
            P &= ~(1u << v);
            X |= (1u << v);
            cands &= cands - 1;
        }
    };
    bron(0, full, 0);
    return best;
}

void print_graph(const Digraph &D) {
    cout << "n=" << D.n << " adj=[";
    for (int i = 0; i < D.n; ++i) {
        if (i) cout << ", ";
        cout << D.adj[i];
    }
    cout << "]" << endl;
}

int main() {
    mt19937 rng(42);
    cout << "=== ATTACK 1: All-V Minimal D-Pruned M-Completion Full FSQK (> 0.5) ===" << endl;
    for (int digon = 0; digon <= 1; ++digon) {
        for (int n : {6, 7, 8, 9, 10}) {
            double global_best = 0.0;
            Digraph bestD; bestD.n = n;
            uint32_t bestQ0 = 0;
            int total_evals = 0;
            int restarts = (n <= 8 ? 40 : 20);
            int steps = (n <= 8 ? 2000 : 800);
            for (int r = 0; r < restarts; ++r) {
                Digraph D; D.n = n;
                for (int i = 0; i < n; ++i) D.adj[i] = 0;
                for (int i = 0; i < n; ++i) D.adj[i] |= (1u << ((i + 1) % n));
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        int rv = rng() % (digon ? 4 : 3);
                        if (rv == 0) D.adj[i] |= (1u << j);
                        else if (rv == 1) D.adj[j] |= (1u << i);
                        else if (digon && rv == 2) { D.adj[i] |= (1u << j); D.adj[j] |= (1u << i); }
                    }
                }
                rebuild_radj(D);
                vector<uint32_t> mc, dp;
                get_mcomp(D, mc); get_dpruned(D, mc, dp);
                uint32_t q0 = 0;
                double cur_val = eval_fsqk(D, dp, q0);
                auto score = [&](double v, int dsz) { return v + 0.08 / (1.0 + dsz); };
                double cur_sc = score(cur_val, (int)dp.size());
                if (cur_val > global_best) { global_best = cur_val; bestD = D; bestQ0 = q0; }

                for (int st = 0; st < steps; ++st) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    uint32_t old_u = D.adj[u], old_v = D.adj[v];
                    if (digon) {
                        D.adj[u] ^= (1u << v);
                    } else {
                        bool uv = (D.adj[u] >> v) & 1;
                        bool vu = (D.adj[v] >> u) & 1;
                        int state = (uv ? 1 : (vu ? 2 : 0));
                        int nstate = (state + 1 + (rng() % 2)) % 3;
                        D.adj[u] &= ~(1u << v); D.adj[v] &= ~(1u << u);
                        if (nstate == 1) D.adj[u] |= (1u << v);
                        else if (nstate == 2) D.adj[v] |= (1u << u);
                    }
                    rebuild_radj(D);
                    if (!is_source_free(D)) {
                        D.adj[u] = old_u; D.adj[v] = old_v; rebuild_radj(D);
                        continue;
                    }
                    ++total_evals;
                    get_mcomp(D, mc); get_dpruned(D, mc, dp);
                    uint32_t nq0 = 0;
                    double nv = eval_fsqk(D, dp, nq0);
                    double nsc = score(nv, (int)dp.size());
                    double T = 0.05 * pow(0.02, (double)st / steps);
                    if (nsc >= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((nsc - cur_sc) / T)) {
                        cur_val = nv; cur_sc = nsc;
                        if (nv > global_best) {
                            global_best = nv; bestD = D; bestQ0 = nq0;
                            if (nv > 0.5001) goto found_fsqk;
                        }
                    } else {
                        D.adj[u] = old_u; D.adj[v] = old_v; rebuild_radj(D);
                    }
                }
            }
            found_fsqk:
            cout << (digon ? "digon" : "ori  ") << " n=" << n << " evals=" << total_evals
                 << " max_FSQK=" << fixed << setprecision(6) << global_best << " Q0=" << bestQ0 << endl;
            if (global_best > 0.5001) {
                cout << "  !!! COUNTEREXAMPLE FOUND FOR D-PRUNED M-COMPLETION FSQK !!!" << endl;
                print_graph(bestD);
            }
        }
    }

    cout << "\n=== ATTACK 2: M-Completion Plain WLQK (< 0.5) ===" << endl;
    for (int digon = 0; digon <= 1; ++digon) {
        for (int n : {6, 7, 8, 9, 10}) {
            double global_best = 1.0;
            Digraph bestD; bestD.n = n;
            int total_evals = 0;
            int restarts = (n <= 8 ? 40 : 20);
            int steps = (n <= 8 ? 2000 : 800);
            for (int r = 0; r < restarts; ++r) {
                Digraph D; D.n = n;
                for (int i = 0; i < n; ++i) D.adj[i] = 0;
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        int rv = rng() % (digon ? 4 : 3);
                        if (rv == 0) D.adj[i] |= (1u << j);
                        else if (rv == 1) D.adj[j] |= (1u << i);
                        else if (digon && rv == 2) { D.adj[i] |= (1u << j); D.adj[j] |= (1u << i); }
                    }
                }
                rebuild_radj(D);
                vector<uint32_t> mc;
                get_mcomp(D, mc);
                double cur_val = eval_wlqk(D, mc);
                auto score = [&](double v, int msz) { return v - 0.05 / (1.0 + msz); };
                double cur_sc = score(cur_val, (int)mc.size());
                if (cur_val < global_best) { global_best = cur_val; bestD = D; }

                for (int st = 0; st < steps; ++st) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    uint32_t old_u = D.adj[u], old_v = D.adj[v];
                    if (digon) {
                        D.adj[u] ^= (1u << v);
                    } else {
                        bool uv = (D.adj[u] >> v) & 1;
                        bool vu = (D.adj[v] >> u) & 1;
                        int state = (uv ? 1 : (vu ? 2 : 0));
                        int nstate = (state + 1 + (rng() % 2)) % 3;
                        D.adj[u] &= ~(1u << v); D.adj[v] &= ~(1u << u);
                        if (nstate == 1) D.adj[u] |= (1u << v);
                        else if (nstate == 2) D.adj[v] |= (1u << u);
                    }
                    rebuild_radj(D);
                    ++total_evals;
                    get_mcomp(D, mc);
                    double nv = eval_wlqk(D, mc);
                    double nsc = score(nv, (int)mc.size());
                    double T = 0.05 * pow(0.02, (double)st / steps);
                    if (nsc <= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_sc - nsc) / T)) {
                        cur_val = nv; cur_sc = nsc;
                        if (nv < global_best) {
                            global_best = nv; bestD = D;
                            if (nv < 0.4999) goto found_wlqk;
                        }
                    } else {
                        D.adj[u] = old_u; D.adj[v] = old_v; rebuild_radj(D);
                    }
                }
            }
            found_wlqk:
            cout << (digon ? "digon" : "ori  ") << " n=" << n << " evals=" << total_evals
                 << " min_WLQK=" << fixed << setprecision(6) << global_best << endl;
            if (global_best < 0.4999) {
                cout << "  !!! COUNTEREXAMPLE FOUND FOR M-COMPLETION WLQK !!!" << endl;
                print_graph(bestD);
            }
        }
    }
    return 0;
}
