#include <bits/stdc++.h>
using namespace std;

struct QK {
    uint32_t q;
    uint32_t cov1;
};

int N;
uint32_t adj[16];
uint32_t undir[16];
vector<QK> qks;

void dfs_qk(int v, uint32_t mask, uint32_t forbid, uint32_t cov1) {
    if (v == N) {
        if (!mask) return;
        uint32_t cov2 = cov1;
        uint32_t m = cov1;
        while (m) {
            int w = __builtin_ctz(m);
            m &= m - 1;
            cov2 |= adj[w];
        }
        if (cov2 == ((1u << N) - 1u)) {
            qks.push_back({mask, cov1});
        }
        return;
    }
    dfs_qk(v + 1, mask, forbid, cov1);
    if (!((forbid >> v) & 1u)) {
        dfs_qk(v + 1, mask | (1u << v), forbid | undir[v] | (1u << v), cov1 | (1u << v) | adj[v]);
    }
}

void compute_qks() {
    qks.clear();
    for (int i = 0; i < N; ++i) undir[i] = 0;
    for (int u = 0; u < N; ++u) {
        for (int v = 0; v < N; ++v) {
            if ((adj[u] >> v) & 1u) {
                undir[u] |= (1u << v);
                undir[v] |= (1u << u);
            }
        }
    }
    dfs_qk(0, 0, 0, 0);
}

bool is_source_free_sink_free() {
    uint32_t in_has = 0;
    for (int u = 0; u < N; ++u) {
        if (adj[u] == 0) return false; // sink
        in_has |= adj[u];
    }
    return in_has == ((1u << N) - 1u);
}

bool is_sc() {
    uint32_t vis = 1u;
    uint32_t q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = adj[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != ((1u << N) - 1u)) return false;
    uint32_t radj[16] = {};
    for (int u = 0; u < N; ++u)
        for (int v = 0; v < N; ++v)
            if ((adj[u] >> v) & 1u) radj[v] |= (1u << u);
    vis = 1u; q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = radj[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == ((1u << N) - 1u);
}

// Fast approximate + exact minimax solver for JointStrongSim:
// Maximize min_{i=0..2N-1} sum_j C[i][j] mu_j
// using Multiplicative Weights (MWU) / Fictitious Play for fast screening,
// and if value < 0.02, run exact double Simplex!
double solve_mwu(int iters = 150) {
    int m = (int)qks.size();
    int k = 2 * N;
    if (m == 0) return -1.0;
    double w[32];
    for (int i = 0; i < k; ++i) w[i] = 1.0 / k;
    double avg_c[32] = {};
    double eta = 0.5;
    double best_dual = 1e9;

    for (int t = 1; t <= iters; ++t) {
        // Best response QK j maximizing sum_i w[i] C[i][j]
        int best_j = 0;
        double best_val = -1e9;
        for (int j = 0; j < m; ++j) {
            uint32_t q = qks[j].q;
            uint32_t c1 = qks[j].cov1;
            double val = 0.0;
            for (int v = 0; v < N; ++v) {
                val += w[v] * (0.5 - ((q >> v) & 1u ? 1.0 : 0.0));
                val += w[N + v] * (((c1 >> v) & 1u ? 1.0 : 0.0) - 0.5);
            }
            if (val > best_val) {
                best_val = val;
                best_j = j;
            }
        }
        if (best_val < best_dual) best_dual = best_val;
        if (best_dual < -1e-6) return best_dual; // PROVEN INFEASIBLE by dual w!

        uint32_t q = qks[best_j].q;
        uint32_t c1 = qks[best_j].cov1;
        double sumw = 0.0;
        double step = eta / sqrt((double)t);
        for (int v = 0; v < N; ++v) {
            double c_a = 0.5 - ((q >> v) & 1u ? 1.0 : 0.0);
            double c_b = ((c1 >> v) & 1u ? 1.0 : 0.0) - 0.5;
            avg_c[v] += c_a;
            avg_c[N + v] += c_b;
            w[v] *= exp(-step * c_a);
            w[N + v] *= exp(-step * c_b);
            sumw += w[v] + w[N + v];
        }
        for (int i = 0; i < k; ++i) w[i] /= sumw;
    }
    double primal_min = 1e9;
    for (int i = 0; i < k; ++i) primal_min = min(primal_min, avg_c[i] / iters);
    return primal_min;
}

// Double-precision Simplex for exact LP value when MWU gives small/negative value
double solve_simplex() {
    int m = (int)qks.size();
    int k = 2 * N;
    if (m == 0) return -1.0;
    if (m > 2500) return solve_mwu(400);
    int nv = m + 1 + k;
    int rows = k + 2;
    vector<double> tab(rows * (nv + 1), 0.0);
    auto at = [&](int r, int c) -> double& { return tab[r * (nv + 1) + c]; };
    vector<int> basis(k + 1);
    for (int j = 0; j < m; ++j) at(0, j) = 1.0;
    at(0, nv) = 1.0;
    basis[0] = 0;

    auto Cij = [&](int i, int j) -> double {
        if (i < N) return 0.5 - ((qks[j].q >> i) & 1u ? 1.0 : 0.0);
        int v = i - N;
        return ((qks[j].cov1 >> v) & 1u ? 1.0 : 0.0) - 0.5;
    };

    for (int i = 0; i < k; ++i) {
        basis[1 + i] = m + 1 + i;
        double c0 = Cij(i, 0);
        for (int j = 1; j < m; ++j) at(1 + i, j) = c0 - Cij(i, j);
        at(1 + i, m) = 1.0;
        at(1 + i, m + 1 + i) = 1.0;
        at(1 + i, nv) = 1.0 + c0;
    }
    at(k + 1, m) = -1.0;

    for (int iter = 0; iter < 5000; ++iter) {
        int enter = -1;
        double min_rc = -1e-9;
        for (int j = 0; j < nv; ++j) {
            if (at(k + 1, j) < min_rc) {
                min_rc = at(k + 1, j);
                enter = j;
            }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_r = 1e18;
        for (int i = 0; i <= k; ++i) {
            double a = at(i, enter);
            if (a > 1e-11) {
                double r = at(i, nv) / a;
                if (r < best_r - 1e-12 || (fabs(r - best_r) <= 1e-12 && basis[i] < basis[leave])) {
                    best_r = r;
                    leave = i;
                }
            }
        }
        if (leave == -1) break;
        double piv = at(leave, enter);
        double inv = 1.0 / piv;
        for (int j = 0; j <= nv; ++j) at(leave, j) *= inv;
        for (int i = 0; i <= k + 1; ++i) {
            if (i == leave) continue;
            double f = at(i, enter);
            if (fabs(f) < 1e-15) continue;
            for (int j = 0; j <= nv; ++j) at(i, j) -= f * at(leave, j);
        }
        basis[leave] = enter;
    }
    return at(k + 1, nv) - 1.0;
}

void print_graph(const char* tag, double val) {
    cout << "FOUND " << tag << " n=" << N << " #QK=" << qks.size() << " val=" << fixed << setprecision(6) << val << " adj=[";
    for (int i = 0; i < N; ++i) {
        if (i) cout << ",";
        cout << adj[i];
    }
    cout << "]" << endl;
}

int main() {
    mt19937_64 rng(20261205ULL);
    auto t0 = chrono::steady_clock::now();
    long long evals = 0;
    long long simplex_calls = 0;
    int found_ce = 0;
    double global_min = 1.0;

    vector<int> ns = {5, 6, 7, 8, 9, 10, 11, 12};
    for (int mode = 0; mode < 2; ++mode) { // 0 = oriented, 1 = with digons
        for (int n : ns) {
            N = n;
            double best_n = 1.0;
            uint32_t best_adj[16] = {};
            int restarts = (n <= 8 ? 60 : (n <= 10 ? 35 : 15));
            int steps = (n <= 8 ? 250 : (n <= 10 ? 150 : 80));

            for (int r = 0; r < restarts; ++r) {
                auto now = chrono::steady_clock::now();
                if (chrono::duration<double>(now - t0).count() > 24.0) break;

                // Random init: Hamiltonian cycle + random arcs
                for (int i = 0; i < N; ++i) adj[i] = 0;
                for (int i = 0; i < N; ++i) adj[i] |= (1u << ((i + 1) % N));
                double p = (r % 3 == 0 ? 0.15 : (r % 3 == 1 ? 0.30 : 0.45));
                for (int u = 0; u < N; ++u) {
                    for (int v = 0; v < N; ++v) {
                        if (u == v || ((adj[u] >> v) & 1u)) continue;
                        if (mode == 0 && ((adj[v] >> u) & 1u)) continue;
                        if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                            adj[u] |= (1u << v);
                        }
                    }
                }
                compute_qks();
                double cur = solve_mwu(80);
                if (cur < 0.02) {
                    cur = solve_simplex();
                    simplex_calls++;
                }
                evals++;
                if (cur < best_n) {
                    best_n = cur;
                    memcpy(best_adj, adj, sizeof(adj));
                    if (cur < -1e-6) {
                        found_ce++;
                        print_graph(mode == 0 ? "ORI_CE" : "DIGON_CE", cur);
                        return 0;
                    }
                }

                for (int s = 0; s < steps; ++s) {
                    int u = rng() % N, v = rng() % N;
                    if (u == v) continue;
                    uint32_t old_u = adj[u], old_v = adj[v];
                    if (mode == 0) {
                        // flip or toggle oriented edge between u and v
                        if ((adj[u] >> v) & 1u) {
                            if (rng() & 1) adj[u] ^= (1u << v);
                            else { adj[u] ^= (1u << v); adj[v] |= (1u << u); }
                        } else if ((adj[v] >> u) & 1u) {
                            if (rng() & 1) adj[v] ^= (1u << u);
                            else { adj[v] ^= (1u << u); adj[u] |= (1u << v); }
                        } else {
                            adj[u] |= (1u << v);
                        }
                    } else {
                        adj[u] ^= (1u << v);
                    }
                    if (!is_source_free_sink_free()) {
                        adj[u] = old_u; adj[v] = old_v;
                        continue;
                    }
                    compute_qks();
                    if (qks.size() > 2500) {
                        adj[u] = old_u; adj[v] = old_v;
                        continue;
                    }
                    double nxt = solve_mwu(80);
                    if (nxt < 0.02) {
                        nxt = solve_simplex();
                        simplex_calls++;
                    }
                    evals++;
                    double temp = 0.03 * (1.0 - (double)s / steps) + 0.002;
                    if (nxt < cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / temp)) {
                        cur = nxt;
                        if (cur < best_n) {
                            best_n = cur;
                            memcpy(best_adj, adj, sizeof(adj));
                            if (cur < -1e-6) {
                                found_ce++;
                                print_graph(mode == 0 ? "ORI_CE" : "DIGON_CE", cur);
                                return 0;
                            }
                        }
                    } else {
                        adj[u] = old_u; adj[v] = old_v;
                    }
                }
            }
            if (best_n < global_min) global_min = best_n;
            cout << (mode == 0 ? "ORI" : "DIGON") << " n=" << n
                 << " best_margin=" << fixed << setprecision(6) << best_n
                 << " (evals=" << evals << ", simplex=" << simplex_calls << ")" << endl;
        }
    }
    cout << "DONE: found_ce=" << found_ce << " global_min=" << global_min
         << " total_evals=" << evals << " simplex_calls=" << simplex_calls << endl;
    return 0;
}
