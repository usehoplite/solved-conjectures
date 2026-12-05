#include <bits/stdc++.h>
using namespace std;

// Fast double-precision Simplex for JointStrongSim(D):
// Maximize t s.t. sum_j p_j = 1, p_j >= 0,
//   for all v: sum_j (I[v in Q_j] - 0.5) p_j + t <= 0
//   for all v: sum_j (0.5 - I[v in N+[Q_j]]) p_j + t <= 0
// Shift s = t + 1 >= 0:
//   sum_j p_j = 1
//   sum_j (I[v in Q_j] - 0.5) p_j + s + slack_v = 1
//   sum_j (0.5 - I[v in N+[Q_j]]) p_j + s + slack_{n+v} = 1
// Maximize s. Initial feasible basis: p_0 and all 2n slacks.

struct Digraph {
    int n;
    vector<uint32_t> out;
};

bool is_source_free(const Digraph& D) {
    uint32_t has_in = 0;
    for (int u = 0; u < D.n; ++u) has_in |= D.out[u];
    return has_in == ((1u << D.n) - 1u);
}

bool is_strongly_connected(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1u;
    for (int s = 0; s < D.n; ++s) {
        uint32_t vis = 1u << s, q = 1u << s;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = D.out[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != full) return false;
    }
    return true;
}

int max_indep_size(const Digraph& D) {
    vector<uint32_t> adj(D.n, 0);
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if ((D.out[u] >> v) & 1u) {
                adj[u] |= 1u << v;
                adj[v] |= 1u << u;
            }
        }
    }
    int best = 0;
    function<void(int, uint32_t, int)> dfs = [&](int u, uint32_t blocked, int sz) {
        if (sz + (D.n - u) <= best) return;
        if (u == D.n) { best = max(best, sz); return; }
        if (!((blocked >> u) & 1u)) {
            dfs(u + 1, blocked | adj[u] | (1u << u), sz + 1);
        }
        dfs(u + 1, blocked, sz);
    };
    dfs(0, 0, 0);
    return best;
}

void get_qks(const Digraph& D, vector<uint32_t>& qks, vector<uint32_t>& co_list, int cap = 500) {
    qks.clear(); co_list.clear();
    vector<uint32_t> adj(D.n, 0);
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if ((D.out[u] >> v) & 1u) {
                adj[u] |= 1u << v;
                adj[v] |= 1u << u;
            }
        }
    }
    uint32_t full = (1u << D.n) - 1u;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int u, uint32_t q, uint32_t blocked) {
        if ((int)qks.size() >= cap) return;
        if (u == D.n) {
            uint32_t n1 = 0, tmp = q;
            while (tmp) { int i = __builtin_ctz(tmp); tmp &= tmp - 1; n1 |= D.out[i]; }
            uint32_t co = q | n1;
            uint32_t n2 = 0; tmp = n1;
            while (tmp) { int i = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= D.out[i]; }
            if ((co | n2) == full) {
                qks.push_back(q);
                co_list.push_back(co);
            }
            return;
        }
        if (!((blocked >> u) & 1u)) {
            dfs(u + 1, q | (1u << u), blocked | adj[u] | (1u << u));
        }
        dfs(u + 1, q, blocked);
    };
    dfs(0, 0, 0);
}

double solve_jss_lp(int n, const vector<uint32_t>& qks, const vector<uint32_t>& co_list) {
    int m = (int)qks.size();
    if (m == 0) return -1.0;
    int rows = 2 * n + 1;
    int cols = m + 1 + 2 * n; // last col is RHS at index cols
    vector<double> tab((rows + 1) * (cols + 1), 0.0);
    auto at = [&](int r, int c) -> double& { return tab[r * (cols + 1) + c]; };

    for (int j = 0; j < m; ++j) at(0, j) = 1.0;
    at(0, cols) = 1.0;
    for (int v = 0; v < n; ++v) {
        int r1 = 1 + v;
        for (int j = 0; j < m; ++j) at(r1, j) = ((qks[j] >> v) & 1u) ? 0.5 : -0.5;
        at(r1, m) = 1.0;
        at(r1, m + 1 + v) = 1.0;
        at(r1, cols) = 1.0;

        int r2 = 1 + n + v;
        for (int j = 0; j < m; ++j) at(r2, j) = ((co_list[j] >> v) & 1u) ? -0.5 : 0.5;
        at(r2, m) = 1.0;
        at(r2, m + 1 + n + v) = 1.0;
        at(r2, cols) = 1.0;
    }
    at(rows, m) = -1.0;

    vector<int> basis(rows);
    basis[0] = 0;
    for (int k = 0; k < 2 * n; ++k) basis[1 + k] = m + 1 + k;

    for (int r = 1; r < rows; ++r) {
        double f = at(r, 0);
        if (fabs(f) > 1e-12) {
            for (int c = 0; c <= cols; ++c) at(r, c) -= f * at(0, c);
        }
    }

    int iter = 0;
    while (++iter < 5000) {
        int pc = -1;
        double best_rc = -1e-9;
        for (int c = 0; c < cols; ++c) {
            if (at(rows, c) < best_rc) {
                best_rc = at(rows, c);
                pc = c;
            }
        }
        if (pc == -1) break;
        int pr = -1;
        double best_ratio = 1e100;
        for (int r = 0; r < rows; ++r) {
            double a = at(r, pc);
            if (a > 1e-11) {
                double ratio = at(r, cols) / a;
                if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && basis[r] < basis[pr])) {
                    best_ratio = ratio;
                    pr = r;
                }
            }
        }
        if (pr == -1) break;
        double pv = at(pr, pc);
        for (int c = 0; c <= cols; ++c) at(pr, c) /= pv;
        for (int r = 0; r <= rows; ++r) {
            if (r == pr) continue;
            double f = at(r, pc);
            if (fabs(f) > 1e-14) {
                for (int c = 0; c <= cols; ++c) at(r, c) -= f * at(pr, c);
            }
        }
        basis[pr] = pc;
    }
    return at(rows, cols) - 1.0;
}

int main() {
    mt19937 rng(20261205);
    double global_min_t = 1e9;
    Digraph best_D;
    long long total_solved = 0;
    long long ce_count = 0;
    long long alpha2_solved = 0, alpha3_solved = 0, d3_solved = 0, tour_minus_solved = 0;

    auto eval_digraph = [&](const Digraph& D, const string& tag) {
        if (!is_source_free(D)) return 1.0;
        vector<uint32_t> qks, co;
        get_qks(D, qks, co, 400);
        if (qks.empty() || (int)qks.size() >= 400) return 1.0;
        double t = solve_jss_lp(D.n, qks, co);
        total_solved++;
        if (t < global_min_t) {
            global_min_t = t;
            best_D = D;
        }
        if (t < -1e-6) {
            ce_count++;
            cout << "POTENTIAL CE [" << tag << "] n=" << D.n << " t=" << t << " out=";
            for (int u = 0; u < D.n; ++u) cout << D.out[u] << (u+1<D.n?",":"");
            cout << "\n";
        }
        return t;
    };

    // 1. Targeted alpha <= 2 (tournaments minus a matching/few arcs, n=6..10)
    for (int n = 6; n <= 10; ++n) {
        for (int trial = 0; trial < 800; ++trial) {
            Digraph D{n, vector<uint32_t>(n, 0)};
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    int r = rng() % 100;
                    if (r < 45) D.out[u] |= 1u << v;
                    else if (r < 90) D.out[v] |= 1u << u;
                    else if (r < 95) { D.out[u] |= 1u << v; D.out[v] |= 1u << u; }
                    // else missing edge (5% chance)
                }
            if (!is_source_free(D)) continue;
            int al = max_indep_size(D);
            if (al <= 2) alpha2_solved++;
            else if (al <= 3) alpha3_solved++;
            tour_minus_solved++;
            eval_digraph(D, "tour_minus");
        }
    }

    // 2. SA specifically minimizing t*(D) on strongly connected digraphs n=6..10
    for (int n = 6; n <= 10; ++n) {
        for (int restart = 0; restart < 30; ++restart) {
            Digraph D{n, vector<uint32_t>(n, 0)};
            for (int i = 0; i < n; ++i) D.out[i] |= 1u << ((i + 1) % n);
            double p_arc = (restart % 3 == 0) ? 0.25 : (restart % 3 == 1 ? 0.45 : 0.70);
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (u != v && uniform_real_distribution<>(0,1)(rng) < p_arc)
                        D.out[u] |= 1u << v;
            double cur_t = eval_digraph(D, "sa_init");
            for (int step = 0; step < 250; ++step) {
                Digraph cand = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                cand.out[u] ^= (1u << v);
                if (!is_source_free(cand)) continue;
                double nt = eval_digraph(cand, "sa");
                double temp = 0.05 * (1.0 - step / 250.0) + 0.001;
                if (nt <= cur_t || uniform_real_distribution<>(0,1)(rng) < exp((cur_t - nt) / temp)) {
                    D = cand;
                    cur_t = nt;
                }
            }
        }
    }

    // 3. Delta^- <= 3 strongly connected digraphs n=7..11
    for (int n = 7; n <= 11; ++n) {
        for (int trial = 0; trial < 400; ++trial) {
            Digraph D{n, vector<uint32_t>(n, 0)};
            for (int v = 0; v < n; ++v) {
                int din = 1 + (rng() % 3);
                D.out[(v + n - 1) % n] |= 1u << v;
                for (int k = 1; k < din; ++k) {
                    int u = rng() % n;
                    if (u != v) D.out[u] |= 1u << v;
                }
            }
            if (!is_source_free(D)) continue;
            d3_solved++;
            eval_digraph(D, "dminus<=3");
        }
    }

    cout << "DONE! total_solved=" << total_solved
         << " ce_count=" << ce_count
         << " global_min_t=" << fixed << setprecision(6) << global_min_t
         << " (alpha<=2:" << alpha2_solved
         << ", alpha=3:" << alpha3_solved
         << ", tour_minus:" << tour_minus_solved
         << ", dminus<=3:" << d3_solved << ")\n";
    cout << "Tightest digraph (n=" << best_D.n << ", t=" << global_min_t << "): ";
    for (int u = 0; u < best_D.n; ++u) cout << best_D.out[u] << (u+1<best_D.n?",":"");
    cout << "\n";
    return 0;
}
