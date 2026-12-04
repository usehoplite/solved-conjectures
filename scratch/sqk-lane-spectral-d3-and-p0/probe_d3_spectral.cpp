#include <bits/stdc++.h>
using namespace std;

// Fast bitmask representation for n <= 32
struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in_[32];
    uint32_t M[32]; // non-neighbors
};

struct Analysis {
    bool valid_alpha2 = false;
    bool valid_d3 = false;
    int bcov_viol = 0;
    int T_cnt = 0;
    int min_B_Sok = 99;
    int min_Brep_Sok = 99;
    int min_Brep_all = 99;
    double max_row_N = 0.0;
    double lmax_N = 0.0;
    double max_H_neg_entry = 0.0;
    int neg_entries_N = 0;
    uint32_t T_mask = 0;
    uint32_t Sok_mask = 0;
};

static inline void compute_in_M(Digraph &g) {
    uint32_t all = (g.n == 32) ? ~0u : ((1u << g.n) - 1u);
    for (int i = 0; i < g.n; i++) g.in_[i] = 0;
    for (int i = 0; i < g.n; i++) {
        uint32_t o = g.out[i];
        while (o) {
            int j = __builtin_ctz(o);
            o &= o - 1;
            g.in_[j] |= (1u << i);
        }
    }
    for (int i = 0; i < g.n; i++) {
        g.M[i] = all & ~(g.out[i] | g.in_[i] | (1u << i));
    }
}

Analysis analyze(const Digraph &g, bool compute_spectral = true) {
    Analysis res;
    int n = g.n;
    uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1u);

    res.valid_d3 = true;
    res.valid_alpha2 = true;
    for (int u = 0; u < n; u++) {
        if (__builtin_popcount(g.M[u]) > 3) { res.valid_d3 = false; return res; }
        uint32_t m = g.M[u];
        while (m) {
            int x = __builtin_ctz(m);
            m &= m - 1;
            if (g.M[u] & g.M[x]) { res.valid_alpha2 = false; return res; }
        }
    }

    uint32_t n2[32], B[32];
    for (int u = 0; u < n; u++) {
        uint32_t r = (1u << u) | g.out[u];
        uint32_t o = g.out[u];
        while (o) {
            int y = __builtin_ctz(o);
            o &= o - 1;
            r |= g.out[y];
        }
        n2[u] = r;
        B[u] = all & ~(r | g.M[u]);
    }

    res.bcov_viol = 0;
    for (int u = 0; u < n; u++) {
        uint32_t bmask = B[u];
        while (bmask) {
            int b = __builtin_ctz(bmask);
            bmask &= bmask - 1;
            if ((g.M[u] & g.in_[b]) == 0) res.bcov_viol++;
        }
    }
    if (res.bcov_viol > 0) return res;

    // Compute S_ok, T
    uint32_t T_mask = 0, Sok_mask = 0;
    for (int u = 0; u < n; u++) {
        if (g.M[u] == 0) {
            if (B[u] == 0) Sok_mask |= (1u << u);
            else T_mask |= (1u << u);
        } else {
            uint32_t mq = 0;
            uint32_t m = g.M[u];
            while (m) {
                int x = __builtin_ctz(m);
                m &= m - 1;
                if ((n2[u] | n2[x]) == all) mq |= (1u << x);
            }
            bool ok = false;
            uint32_t m1 = mq;
            while (m1 && !ok) {
                int a = __builtin_ctz(m1);
                m1 &= m1 - 1;
                uint32_t cov1 = (1u << a) | g.out[a];
                if ((g.M[u] & ~cov1) == 0) { ok = true; break; }
                uint32_t m2 = m1;
                while (m2) {
                    int b = __builtin_ctz(m2);
                    m2 &= m2 - 1;
                    uint32_t cov2 = cov1 | (1u << b) | g.out[b];
                    if ((g.M[u] & ~cov2) == 0) { ok = true; break; }
                }
            }
            if (ok) Sok_mask |= (1u << u);
            else T_mask |= (1u << u);
        }
    }

    res.T_mask = T_mask;
    res.Sok_mask = Sok_mask;
    res.T_cnt = __builtin_popcount(T_mask);
    if (res.T_cnt == 0) return res;

    // For each u in T, find B(u) cap S_ok and rep blockers
    vector<int> chosen_rep[32];
    for (int u = 0; u < n; u++) {
        if (!(T_mask & (1u << u))) continue;
        int cnt_BSok = __builtin_popcount(B[u] & Sok_mask);
        res.min_B_Sok = min(res.min_B_Sok, cnt_BSok);

        // Rep blockers in all B(u)
        uint32_t seen_all = 0;
        int rep_all = 0;
        uint32_t bm = B[u];
        while (bm) {
            int b = __builtin_ctz(bm);
            bm &= bm - 1;
            uint32_t inm = g.M[u] & g.in_[b];
            if (__builtin_popcount(inm) == 1 && !(inm & seen_all)) {
                rep_all++;
                seen_all |= inm;
            }
        }
        res.min_Brep_all = min(res.min_Brep_all, rep_all);

        // Rep blockers in B(u) cap S_ok
        uint32_t seen_s = 0;
        bm = B[u] & Sok_mask;
        while (bm) {
            int b = __builtin_ctz(bm);
            bm &= bm - 1;
            uint32_t inm = g.M[u] & g.in_[b];
            if (__builtin_popcount(inm) == 1 && !(inm & seen_s)) {
                chosen_rep[u].push_back(b);
                seen_s |= inm;
            }
        }
        res.min_Brep_Sok = min(res.min_Brep_Sok, (int)chosen_rep[u].size());
    }

    if (!compute_spectral || res.min_Brep_Sok < 2) return res;

    // Build F(v, x) - 1/2
    auto Fhalf = [&](int v, int x) -> double {
        if (v == x || (g.out[x] & (1u << v))) return 0.5;
        if (g.M[x] & (1u << v)) return 0.0;
        return -0.5;
    };

    double Q[32][32];
    for (int v = 0; v < n; v++) {
        for (int u = 0; u < n; u++) {
            if (Sok_mask & (1u << u)) {
                Q[v][u] = Fhalf(v, u);
            } else {
                double s = 0.0;
                for (int b : chosen_rep[u]) s += Fhalf(v, b);
                Q[v][u] = s / (double)chosen_rep[u].size();
            }
        }
    }

    double Nmat[32][32];
    res.max_row_N = 0.0;
    res.max_H_neg_entry = 0.0;
    res.neg_entries_N = 0;
    for (int i = 0; i < n; i++) {
        double rsum = 0.0;
        for (int j = 0; j < n; j++) {
            if (i == j) {
                Nmat[i][j] = 0.0;
            } else {
                double h = Q[i][j] + Q[j][i];
                double val = (h < -1e-12) ? -h : 0.0;
                Nmat[i][j] = val;
                rsum += val;
                if (val > 1e-12) {
                    res.neg_entries_N++;
                    res.max_H_neg_entry = max(res.max_H_neg_entry, val);
                }
            }
        }
        res.max_row_N = max(res.max_row_N, rsum);
    }

    // Power iteration for lambda_max(N) (symmetric nonnegative matrix)
    if (res.max_row_N > 1e-12) {
        double vec[32], nxt[32];
        for (int i = 0; i < n; i++) vec[i] = 1.0 / sqrt((double)n);
        double lam = 0.0;
        for (int it = 0; it < 40; it++) {
            double norm2 = 0.0;
            for (int i = 0; i < n; i++) {
                double s = 0.0;
                for (int j = 0; j < n; j++) s += Nmat[i][j] * vec[j];
                nxt[i] = s;
                norm2 += s * s;
            }
            if (norm2 < 1e-24) { lam = 0.0; break; }
            double norm = sqrt(norm2);
            lam = norm;
            for (int i = 0; i < n; i++) vec[i] = nxt[i] / norm;
        }
        res.lmax_N = lam;
    }
    return res;
}

// Generate random triangle-free graph with Delta <= 3 on n vertices, then orient remaining edges
Digraph random_d3_digraph(int n, mt19937 &rng, bool allow_digons) {
    Digraph g;
    g.n = n;
    for (int i = 0; i < n; i++) g.out[i] = 0;
    // Build random triangle-free M graph with max deg <= 3
    uint32_t M[32] = {0};
    int deg[32] = {0};
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [u, v] : pairs) {
        if (deg[u] < 3 && deg[v] < 3 && (M[u] & M[v]) == 0) {
            if (rng() % 100 < 75) {
                M[u] |= (1u << v);
                M[v] |= (1u << u);
                deg[u]++; deg[v]++;
            }
        }
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (M[i] & (1u << j)) continue;
            int r = allow_digons ? (rng() % 5) : (rng() % 2);
            if (r == 0 || r == 2) g.out[i] |= (1u << j);
            if (r == 1 || r == 3) g.out[j] |= (1u << i);
            if (r == 4) { g.out[i] |= (1u << j); g.out[j] |= (1u << i); }
        }
    }
    compute_in_M(g);
    return g;
}

void print_graph(const string &label, const Digraph &g, const Analysis &a) {
    cout << label << " n=" << g.n << " |T|=" << a.T_cnt
         << " min_B_Sok=" << a.min_B_Sok
         << " min_Brep_Sok=" << a.min_Brep_Sok
         << " max_row_N=" << fixed << setprecision(6) << a.max_row_N
         << " lmax_N=" << a.lmax_N
         << " max_entry=" << a.max_H_neg_entry << "\n";
    cout << "  arcs=[";
    bool first = true;
    for (int i = 0; i < g.n; i++) {
        for (int j = 0; j < g.n; j++) {
            if (g.out[i] & (1u << j)) {
                if (!first) cout << ",";
                first = false;
                cout << "(" << i << "," << j << ")";
            }
        }
    }
    cout << "]\n";
}

int main() {
    mt19937 rng(202612041);
    double global_max_lmax = 0.0;
    double global_max_row = 0.0;
    int global_min_B_Sok = 99;
    int global_min_Brep_Sok = 99;
    long long valid_evals = 0;
    Digraph best_lmax_g, best_row_g, best_bsok_g;
    Analysis best_lmax_a, best_row_a, best_bsok_a;

    // SA over multiple n in {10, 12, 14, 16, 18, 20}
    // Two modes: Mode 0 = maximize lmax_N / max_row_N; Mode 1 = minimize min_Brep_Sok
    vector<int> ns = {10, 12, 14, 16, 18, 20};
    for (int mode = 0; mode < 2; mode++) {
        for (int n : ns) {
            for (int restart = 0; restart < 25; restart++) {
                bool digons = (restart % 3 == 0);
                Digraph cur = random_d3_digraph(n, rng, digons);
                Analysis curA = analyze(cur);
                auto score = [&](const Analysis &a) -> double {
                    if (!a.valid_alpha2 || !a.valid_d3) return -1e9;
                    if (a.bcov_viol > 0) return -100.0 * a.bcov_viol;
                    if (a.T_cnt == 0) return -10.0;
                    if (mode == 0) {
                        return 10.0 * a.lmax_N + 2.0 * a.max_row_N + 0.1 * a.T_cnt;
                    } else {
                        return 50.0 * (3 - a.min_Brep_Sok) + 20.0 * (3 - a.min_B_Sok) + 1.0 * a.T_cnt;
                    }
                };
                double curS = score(curA);
                for (int step = 0; step < 1200; step++) {
                    Digraph nxt = cur;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    // Random arc mutation: flip, add, delete, or make non-edge
                    int op = rng() % 4;
                    bool uv = (nxt.out[u] >> v) & 1;
                    bool vu = (nxt.out[v] >> u) & 1;
                    if (op == 0) { // reverse if single arc
                        if (uv && !vu) { nxt.out[u] ^= (1u<<v); nxt.out[v] |= (1u<<u); }
                        else if (!uv && vu) { nxt.out[v] ^= (1u<<u); nxt.out[u] |= (1u<<v); }
                        else { nxt.out[u] |= (1u<<v); nxt.out[v] &= ~(1u<<u); }
                    } else if (op == 1) { // toggle uv
                        nxt.out[u] ^= (1u << v);
                    } else if (op == 2) { // make non-edge
                        nxt.out[u] &= ~(1u << v);
                        nxt.out[v] &= ~(1u << u);
                    } else { // make digon or single arc
                        if (digons) { nxt.out[u] |= (1u<<v); nxt.out[v] |= (1u<<u); }
                        else { nxt.out[u] |= (1u<<v); nxt.out[v] &= ~(1u<<u); }
                    }
                    compute_in_M(nxt);
                    Analysis nxtA = analyze(nxt);
                    if (nxtA.valid_alpha2 && nxtA.valid_d3 && nxtA.bcov_viol == 0 && nxtA.T_cnt > 0) {
                        valid_evals++;
                        if (nxtA.min_Brep_Sok < global_min_Brep_Sok) {
                            global_min_Brep_Sok = nxtA.min_Brep_Sok;
                            best_bsok_g = nxt; best_bsok_a = nxtA;
                            print_graph("[NEW MIN Brep_Sok]", nxt, nxtA);
                        }
                        if (nxtA.min_B_Sok < global_min_B_Sok) {
                            global_min_B_Sok = nxtA.min_B_Sok;
                        }
                        if (nxtA.lmax_N > global_max_lmax) {
                            global_max_lmax = nxtA.lmax_N;
                            best_lmax_g = nxt; best_lmax_a = nxtA;
                            if (global_max_lmax > 0.85)
                                print_graph("[NEW MAX lmax_N]", nxt, nxtA);
                        }
                        if (nxtA.max_row_N > global_max_row) {
                            global_max_row = nxtA.max_row_N;
                            best_row_g = nxt; best_row_a = nxtA;
                            if (global_max_row > 0.99)
                                print_graph("[NEW MAX row_N]", nxt, nxtA);
                        }
                    }
                    double nxtS = score(nxtA);
                    double temp = 0.5 * (1.0 - (double)step / 1200.0) + 0.02;
                    if (nxtS >= curS || exp((nxtS - curS) / temp) > (double)(rng() % 10000) / 10000.0) {
                        cur = nxt; curA = nxtA; curS = nxtS;
                    }
                }
            }
        }
    }

    cout << "\n=== SUMMARY (probe_d3_spectral) ===\n";
    cout << "Valid B-cov-irred Delta<=3 alpha<=2 |T|>0 evals: " << valid_evals << "\n";
    cout << "Global min |B(u) cap S_ok|: " << global_min_B_Sok << "\n";
    cout << "Global min |B_rep(u) cap S_ok|: " << global_min_Brep_Sok << "\n";
    cout << "Global max row_sum(N): " << fixed << setprecision(6) << global_max_row << "\n";
    cout << "Global max lmax(N): " << global_max_lmax << "\n";
    if (global_max_lmax > 0) print_graph("BEST lmax_N:", best_lmax_g, best_lmax_a);
    if (global_max_row > 0) print_graph("BEST row_N:", best_row_g, best_row_a);
    return 0;
}
