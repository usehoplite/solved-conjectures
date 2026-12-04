#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

static inline void compute_B_M(int n, const vector<u64>& adj, vector<u64>& B, vector<u64>& M, vector<u64>& in_adj) {
    u64 full = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    B.assign(n, 0); in_adj.assign(n, 0); M.assign(n, 0);
    for (int u = 0; u < n; ++u) {
        u64 m = adj[u], r = (1ULL << u) | m;
        while (m) {
            int w = __builtin_ctzll(m);
            in_adj[w] |= (1ULL << u);
            r |= adj[w];
            m &= m - 1;
        }
        B[u] = full ^ r;
    }
    for (int u = 0; u < n; ++u) M[u] = full & ~((1ULL << u) | adj[u] | in_adj[u]);
}

static inline bool has_indep3(int n, const vector<u64>& M) {
    for (int u = 0; u < n; ++u) {
        u64 mu = M[u], m = mu & ~((1ULL << (u + 1)) - 1);
        while (m) {
            int v = __builtin_ctzll(m);
            if ((mu & M[v]) & ~((1ULL << (v + 1)) - 1)) return true;
            m &= m - 1;
        }
    }
    return false;
}

// Exact StrongSim check via Simplex / LP? We use high-precision MWU (2000 iters) as filter
double eval_strongsim_a2(int n, const vector<u64>& adj, int iters = 1500) {
    vector<u64> B, M, in_adj;
    compute_B_M(n, adj, B, M, in_adj);
    vector<u64> qm, cm;
    for (int u = 0; u < n; ++u) {
        if (B[u] == 0) { qm.push_back(1ULL << u); cm.push_back((1ULL << u) | adj[u]); }
    }
    for (int u = 0; u < n; ++u) {
        u64 m = M[u] & ~((1ULL << (u + 1)) - 1);
        while (m) {
            int v = __builtin_ctzll(m);
            if ((B[u] & B[v]) == 0) {
                qm.push_back((1ULL << u) | (1ULL << v));
                cm.push_back((1ULL << u) | (1ULL << v) | adj[u] | adj[v]);
            }
            m &= m - 1;
        }
    }
    int k = (int)qm.size();
    if (k == 0) return 0.0;
    vector<double> a(n, 0.5 / n), b(n, 0.5 / n), p(k, 0.0);
    double eta = 0.2;
    for (int t = 1; t <= iters; ++t) {
        double sumb = 0.0; for (double x : b) sumb += x;
        double best = -1.0; int bi = 0;
        for (int i = 0; i < k; ++i) {
            double val = sumb;
            u64 m1 = cm[i]; while (m1) { val += a[__builtin_ctzll(m1)]; m1 &= m1 - 1; }
            u64 m2 = qm[i]; while (m2) { val -= b[__builtin_ctzll(m2)]; m2 &= m2 - 1; }
            if (val > best) { best = val; bi = i; }
        }
        p[bi] += 1.0;
        double tot = 0.0;
        for (int v = 0; v < n; ++v) {
            if ((cm[bi] >> v) & 1) a[v] *= (1.0 - eta);
            if (!((qm[bi] >> v) & 1)) b[v] *= (1.0 - eta);
            tot += a[v] + b[v];
        }
        for (int v = 0; v < n; ++v) { a[v] /= tot; b[v] /= tot; }
        if (t % 400 == 0) eta *= 0.5;
    }
    double ss_min = 1.0;
    for (int v = 0; v < n; ++v) {
        double cov_v = 0.0, inq_v = 0.0;
        for (int i = 0; i < k; ++i) {
            if ((cm[i] >> v) & 1) cov_v += p[i];
            if ((qm[i] >> v) & 1) inq_v += p[i];
        }
        ss_min = min(ss_min, min(cov_v / iters, 1.0 - inq_v / iters));
    }
    return ss_min;
}

// Test QK-restricted normalized conditional sampling on alpha<=3!
// For an alpha<=3 digraph D with weights w >= 0:
// Suppose we sample v1 ~ w/W among vertices that belong to at least one QK (or all vertices),
// then v2 ~ w/M_valid(v1) among partners in M(v1) that extend {v1} to a QK (if any with w>0; else if {v1} is a QK stop, else pick any valid extension),
// then v3 ~ w/M_valid(v1,v2) among partners in M(v1)&M(v2) making {v1,v2,v3} a QK!
double qk_norm_sampling_alpha3(int n, const vector<u64>& adj, const vector<u64>& B, const vector<u64>& M,
                               const vector<double>& w, bool& all_mis_are_qk) {
    // Precompute which 1,2,3-indep sets are QKs
    // Actually let's check BOTH:
    // (1) Does every maximal independent set of D form a QK? (all_mis_are_qk)
    // (2) QK-restricted normalized sampling:
    //     First find all valid QKs of size 1, 2, 3.
    vector<u64> qks;
    all_mis_are_qk = true;
    for (int u = 0; u < n; ++u) {
        if (M[u] == 0 && B[u] != 0) all_mis_are_qk = false;
        if (B[u] == 0) qks.push_back(1ULL << u);
    }
    for (int u = 0; u < n; ++u) {
        u64 m1 = M[u] & ~((1ULL << (u + 1)) - 1);
        while (m1) {
            int v = __builtin_ctzll(m1);
            u64 m2 = M[u] & M[v];
            if (m2 == 0 && (B[u] & B[v]) != 0) all_mis_are_qk = false;
            if ((B[u] & B[v]) == 0) qks.push_back((1ULL << u) | (1ULL << v));
            u64 m3 = m2 & ~((1ULL << (v + 1)) - 1);
            while (m3) {
                int z = __builtin_ctzll(m3);
                if ((B[u] & B[v] & B[z]) == 0) {
                    qks.push_back((1ULL << u) | (1ULL << v) | (1ULL << z));
                } else {
                    all_mis_are_qk = false;
                }
                m3 &= m3 - 1;
            }
            m1 &= m1 - 1;
        }
    }
    // Build prefix-extendability sets for QK-restricted normalized sampling
    // S1 = {u : exists Q in qks with u in Q}
    u64 S1 = 0;
    vector<u64> S2(n, 0);
    for (u64 q : qks) {
        S1 |= q;
        u64 m = q;
        while (m) {
            int u = __builtin_ctzll(m);
            S2[u] |= (q & ~(1ULL << u));
            m &= m - 1;
        }
    }
    // Compute E[w(N^+[Q])] under QK-restricted normalized sampling:
    // Sample v1 ~ w on S1 (if w(S1)>0 else return -1)
    double W = 0.0, W_S1 = 0.0;
    for (int u = 0; u < n; ++u) { W += w[u]; if ((S1 >> u) & 1) W_S1 += w[u]; }
    if (W == 0 || W_S1 == 0) return -1.0;
    double exp_cov = 0.0;
    for (int v1 = 0; v1 < n; ++v1) {
        if (!((S1 >> v1) & 1) || w[v1] == 0) continue;
        double p1 = w[v1] / W_S1;
        u64 ext1 = S2[v1]; // vertices v2 such that {v1, v2} extends to a QK
        double W2 = 0.0;
        for (int u = 0; u < n; ++u) if ((ext1 >> u) & 1) W2 += w[u];
        if (W2 == 0) {
            // If {v1} is a QK, output {v1}; else pick best/first QK containing v1
            u64 best_cov = 0;
            if (B[v1] == 0) {
                best_cov = (1ULL << v1) | adj[v1];
            } else {
                for (u64 q : qks) if ((q >> v1) & 1) {
                    u64 c = 0, m = q;
                    while (m) { int x = __builtin_ctzll(m); c |= (1ULL << x) | adj[x]; m &= m - 1; }
                    best_cov = c; break;
                }
            }
            double s = 0.0; for (int x = 0; x < n; ++x) if ((best_cov >> x) & 1) s += w[x];
            exp_cov += p1 * s;
            continue;
        }
        for (int v2 = 0; v2 < n; ++v2) {
            if (!((ext1 >> v2) & 1) || w[v2] == 0) continue;
            double p2 = p1 * (w[v2] / W2);
            // Find v3 in M[v1] & M[v2] such that {v1, v2, v3} is a QK
            u64 m2 = M[v1] & M[v2];
            u64 ext2 = 0;
            u64 tmp = m2;
            while (tmp) {
                int v3 = __builtin_ctzll(tmp);
                if ((B[v1] & B[v2] & B[v3]) == 0) ext2 |= (1ULL << v3);
                tmp &= tmp - 1;
            }
            double W3 = 0.0;
            for (int u = 0; u < n; ++u) if ((ext2 >> u) & 1) W3 += w[u];
            if (W3 == 0) {
                u64 c = (1ULL << v1) | adj[v1] | (1ULL << v2) | adj[v2];
                if ((B[v1] & B[v2]) != 0) {
                    int v3 = __builtin_ctzll(ext2);
                    c |= (1ULL << v3) | adj[v3];
                }
                double s = 0.0; for (int x = 0; x < n; ++x) if ((c >> x) & 1) s += w[x];
                exp_cov += p2 * s;
                continue;
            }
            for (int v3 = 0; v3 < n; ++v3) {
                if (!((ext2 >> v3) & 1) || w[v3] == 0) continue;
                double p3 = p2 * (w[v3] / W3);
                u64 c = (1ULL << v1) | adj[v1] | (1ULL << v2) | adj[v2] | (1ULL << v3) | adj[v3];
                double s = 0.0; for (int x = 0; x < n; ++x) if ((c >> x) & 1) s += w[x];
                exp_cov += p3 * s;
            }
        }
    }
    return exp_cov / W;
}

int main() {
    mt19937_64 rng(123456);
    // Part 1: Test StrongSim on alpha<=2 with heavy sinks / low-indegree / digons!
    cout << "=== Part 1: StrongSim stress test on source-free alpha<=2 (n=4..12) ===\n";
    double worst_ss = 1.0;
    int worst_n = 0;
    vector<u64> worst_adj;
    for (int n : {4, 5, 6, 7, 8, 9, 10}) {
        for (int rep = 0; rep < 400; ++rep) {
            // Bias towards sinks (low out-degree on some vertices) and digons
            vector<u64> M(n, 0);
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
            shuffle(pairs.begin(), pairs.end(), rng);
            double p_ne = uniform_real_distribution<double>(0.0, 0.55)(rng);
            for (auto [i, j] : pairs) {
                if (uniform_real_distribution<double>(0,1)(rng) < p_ne && (M[i] & M[j]) == 0) {
                    M[i] |= (1ULL << j); M[j] |= (1ULL << i);
                }
            }
            vector<u64> adj(n, 0);
            double p_dig = uniform_real_distribution<double>(0.0, 0.25)(rng);
            // Hierarchical orientation bias (creates non-kings and sinks!)
            double bias = uniform_real_distribution<double>(0.5, 0.95)(rng);
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if ((M[i] >> j) & 1) continue;
                    double r = uniform_real_distribution<double>(0,1)(rng);
                    if (r < p_dig) { adj[i] |= (1ULL << j); adj[j] |= (1ULL << i); }
                    else if (r < p_dig + (1.0 - p_dig) * bias) adj[i] |= (1ULL << j);
                    else adj[j] |= (1ULL << i);
                }
            }
            vector<u64> B, M2, in_adj;
            compute_B_M(n, adj, B, M2, in_adj);
            bool sf = true;
            for (int u = 0; u < n; ++u) if (in_adj[u] == 0) sf = false;
            if (!sf) continue;
            double ss = eval_strongsim_a2(n, adj, 1000);
            if (ss < worst_ss) {
                worst_ss = ss; worst_n = n; worst_adj = adj;
            }
        }
    }
    cout << "Worst StrongSim on biased sf alpha<=2: " << fixed << setprecision(6) << worst_ss << " at n=" << worst_n << "\n";
    if (worst_ss < 0.49) {
        cout << "STRONGSIM COUNTEREXAMPLE CANDIDATE at n=" << worst_n << ":\n";
        for (int u = 0; u < worst_n; ++u) cout << "  adj[" << u << "]=" << worst_adj[u] << "\n";
    }

    // Part 2: Test QK-restricted normalized sampling on alpha<=3!
    cout << "\n=== Part 2: QK-restricted normalized sampling on sf alpha<=3 (n=4..10) ===\n";
    double worst_a3_all = 1.0, worst_a3_mis = 1.0;
    int fails_a3 = 0, tested_a3 = 0;
    int witness_n = 0; vector<u64> witness_adj; vector<double> witness_w;
    for (int n : {4, 5, 6, 7, 8, 9, 10}) {
        for (int rep = 0; rep < 300; ++rep) {
            vector<u64> M(n, 0);
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
            shuffle(pairs.begin(), pairs.end(), rng);
            double p_ne = uniform_real_distribution<double>(0.2, 0.75)(rng);
            for (auto [i, j] : pairs) {
                if (uniform_real_distribution<double>(0,1)(rng) < p_ne) {
                    u64 common = M[i] & M[j];
                    bool k4 = false;
                    u64 c = common;
                    while (c) {
                        int u = __builtin_ctzll(c);
                        if (common & M[u]) { k4 = true; break; }
                        c &= c - 1;
                    }
                    if (!k4) { M[i] |= (1ULL << j); M[j] |= (1ULL << i); }
                }
            }
            vector<u64> adj(n, 0);
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if ((M[i] >> j) & 1) continue;
                    if (uniform_real_distribution<double>(0,1)(rng) < 0.65) adj[i] |= (1ULL << j);
                    else adj[j] |= (1ULL << i);
                }
            }
            vector<u64> B, M2, in_adj;
            compute_B_M(n, adj, B, M2, in_adj);
            bool sf = true;
            for (int u = 0; u < n; ++u) if (in_adj[u] == 0) sf = false;
            if (!sf) continue;
            tested_a3++;
            for (int wt = 0; wt < 5; ++wt) {
                vector<double> w(n, 1.0);
                if (wt > 0) {
                    double s = 0;
                    for (int u = 0; u < n; ++u) { w[u] = (rng() % 5); s += w[u]; }
                    if (s == 0) w[0] = 1.0;
                }
                bool all_mis = false;
                double val = qk_norm_sampling_alpha3(n, adj, B, M2, w, all_mis);
                if (val < 0) continue;
                if (val < worst_a3_all) {
                    worst_a3_all = val;
                    witness_n = n; witness_adj = adj; witness_w = w;
                }
                if (all_mis && val < worst_a3_mis) worst_a3_mis = val;
                if (val < 0.5 - 1e-9) fails_a3++;
            }
        }
    }
    cout << "Tested " << tested_a3 << " sf alpha<=3 graphs: fails(<0.5)=" << fails_a3
         << ", worst_all=" << worst_a3_all << ", worst_when_all_MIS_QK=" << worst_a3_mis << "\n";
    if (worst_a3_all < 0.5) {
        cout << "ALPHA<=3 QK-NORM-SAMPLING BREAK WITNESS at n=" << witness_n << " (val=" << worst_a3_all << "):\n";
        for (int u = 0; u < witness_n; ++u) cout << "  adj[" << u << "]=" << witness_adj[u] << " w=" << witness_w[u] << "\n";
    }
    return 0;
}
