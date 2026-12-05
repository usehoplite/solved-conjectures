#include <bits/stdc++.h>
using namespace std;

inline int N1_closed(const int* adj, int mask) {
    int res = mask, m = mask;
    while (m) {
        int lsb = m & -m;
        res |= adj[__builtin_ctz(lsb)];
        m ^= lsb;
    }
    return res;
}

inline bool is_indep(const int* adj, int mask) {
    int m = mask;
    while (m) {
        int lsb = m & -m;
        if (adj[__builtin_ctz(lsb)] & mask) return false;
        m ^= lsb;
    }
    return true;
}

inline bool is_dag(const int* adj, int mask) {
    int rem = mask;
    while (rem) {
        int found = 0;
        int m = rem;
        while (m) {
            int lsb = m & -m;
            int u = __builtin_ctz(lsb);
            if ((adj[u] & rem) == 0) {
                found |= lsb;
            }
            m ^= lsb;
        }
        if (!found) return false;
        rem ^= found;
    }
    return true;
}

// Exhaustive check of ALL 2^18 = 262,144 digraphs on n=5 with T={0,1} a digon (0<->1)
void check_okp_c2_n5_exhaustive() {
    cout << "=== Exhaustive OKP T=(0<->1) on n=5 (262,144 digraphs) ===" << endl;
    vector<pair<int,int>> arcs;
    for (int u = 0; u < 5; ++u)
        for (int v = 0; v < 5; ++v)
            if (u != v && !(u < 2 && v < 2))
                arcs.push_back({u, v});
    // 20 - 2 = 18 arcs!
    int adj[5];
    int fails = 0;
    int full = 31;
    for (int bits = 0; bits < (1 << 18); ++bits) {
        adj[0] = 2; adj[1] = 1; adj[2] = 0; adj[3] = 0; adj[4] = 0;
        for (int i = 0; i < 18; ++i) {
            if ((bits >> i) & 1) adj[arcs[i].first] |= (1 << arcs[i].second);
        }
        bool ok = false;
        for (int m = 1; m <= full; ++m) {
            if (!is_indep(adj, m)) continue;
            int n1 = N1_closed(adj, m);
            if ((n1 & 3) != 3) continue;
            if (N1_closed(adj, n1) == full) { ok = true; break; }
        }
        if (!ok) {
            fails++;
            if (fails <= 3) {
                cout << "FAIL n=5 T=C2: adj=[";
                for (int i = 0; i < 5; ++i) cout << adj[i] << (i < 4 ? "," : "");
                cout << "]" << endl;
            }
        }
    }
    cout << "Exhaustive n=5 T=C2 fails = " << fails << endl;
}

// Targeted adversarial search for OKP T=C2 with D-T being C3, C5, T5, or C3+C3
void check_okp_targeted() {
    cout << "=== Targeted OKP T=C2 & T=C4 with non-OKP outside ===" << endl;
    mt19937_64 rng(273003);
    int fails = 0;
    // Try n=5 (T=C2, D-T=C3), n=7 (T=C2, D-T=C5 or T5), n=8 (T=C2, D-T=C3+C3), n=7 (T=C4, D-T=C3)
    struct Case { string name; int n; int T; };
    vector<Case> cases = {
        {"n=6 T=C2 D-T=C3+v", 6, 3},
        {"n=7 T=C2 D-T=C5", 7, 3},
        {"n=7 T=C4 D-T=C3", 7, 15},
        {"n=8 T=C2 D-T=C3+C3", 8, 3},
        {"n=8 T=C4 D-T=C3+v", 8, 15},
    };
    for (auto& c : cases) {
        int n = c.n, T = c.T, full = (1 << n) - 1;
        int tsz = __builtin_popcount(T);
        int local_fails = 0;
        for (int trial = 0; trial < 50000; ++trial) {
            int adj[10] = {0};
            if (tsz == 2) {
                adj[0] = 2; adj[1] = 1;
            } else {
                adj[0] = 2; adj[1] = 4; adj[2] = 8; adj[3] = 1;
            }
            // Put odd cycles on V\T
            if (n - tsz == 3) {
                int a = tsz;
                adj[a] |= (1 << (a+1)); adj[a+1] |= (1 << (a+2)); adj[a+2] |= (1 << a);
            } else if (n - tsz == 4) {
                int a = tsz;
                adj[a] |= (1 << (a+1)); adj[a+1] |= (1 << (a+2)); adj[a+2] |= (1 << a);
                // random arcs with a+3
                for (int u = a; u < a+3; ++u) {
                    if (rng() % 2) adj[u] |= (1 << (a+3));
                    if (rng() % 2) adj[a+3] |= (1 << u);
                }
            } else if (n - tsz == 5) {
                int a = tsz;
                for (int i = 0; i < 5; ++i) adj[a+i] |= (1 << (a + (i+1)%5));
                if (trial % 2 == 0) {
                    for (int i = 0; i < 5; ++i) adj[a+i] |= (1 << (a + (i+2)%5));
                }
            } else if (n - tsz == 6) {
                int a = tsz;
                adj[a] |= (1 << (a+1)); adj[a+1] |= (1 << (a+2)); adj[a+2] |= (1 << a);
                adj[a+3] |= (1 << (a+4)); adj[a+4] |= (1 << (a+5)); adj[a+5] |= (1 << (a+3));
                for (int u = a; u < a+3; ++u)
                    for (int v = a+3; v < a+6; ++v) {
                        if (rng() % 3 == 0) adj[u] |= (1 << v);
                        if (rng() % 3 == 0) adj[v] |= (1 << u);
                    }
            }
            // Random arcs between T and V\T (sparse to prevent easy 1-coverage of T from V\T)
            int p = (trial % 3 == 0) ? 25 : ((trial % 3 == 1) ? 40 : 60);
            for (int u = 0; u < tsz; ++u) {
                for (int v = tsz; v < n; ++v) {
                    if ((int)(rng() % 100) < p) adj[u] |= (1 << v);
                    if ((int)(rng() % 100) < p) adj[v] |= (1 << u);
                }
            }
            bool ok = false;
            for (int m = 1; m <= full; ++m) {
                if (!is_indep(adj, m)) continue;
                int n1 = N1_closed(adj, m);
                if ((n1 & T) != T) continue;
                if (N1_closed(adj, n1) == full) { ok = true; break; }
            }
            if (!ok) {
                local_fails++;
                fails++;
                if (local_fails <= 2) {
                    cout << "FAIL " << c.name << ": adj=[";
                    for (int i = 0; i < n; ++i) cout << adj[i] << (i < n-1 ? "," : "");
                    cout << "]" << endl;
                }
            }
        }
        cout << "  " << c.name << ": fails=" << local_fails << "/50000" << endl;
    }
}

// Fast LP feasibility check for 6-variable system:
// Minimize t subject to A_i . w + t >= rhs_i, sum w_j = 1, w_j >= 0.
// We want to know if there exists w > 0 with sum w_j = 1 satisfying all strict inequalities:
//   (1) for every nonempty indep S: w(N^+(S)) - w(S) > 0
//   (2) for every 1-step or 2-step acyclic-rem peel with bad set B: w(B) > 1/2
// Equivalently, maximize eps s.t.
//   sum w_j = 1, w_j >= eps,
//   w(N^+(S)) - w(S) >= eps,
//   2*w(B) - 1 >= eps.
// Wait: even faster! Use perceptron / multiplicative weights on the 6-simplex to test if feasible!
// Actually, exact 2-phase Simplex on <= 80 constraints x 7 variables is super fast if we only call it
// when a fast heuristic doesn't already prove infeasibility!
// Let's check: a 6-variable simplex in double precision with Bland's rule takes ~10 microseconds!
// Even better: first check fast necessary conditions (takes < 50 ns):
//   (a) Every vertex has d^+ >= 1.
//   (b) No 2-step peel has |B| == 0 (i.e. B = empty => 0 > 1/2 impossible).
//   (c) No two disjoint bad sets B1, B2 with B1 & B2 == 0 (since w(B1) + w(B2) <= 1 contradicts both > 1/2!).
//   (d) No 3 bad sets with every vertex in at most 1? (That's (c)). No 3 bad sets with every vertex in <= 1 is covered.
//       More generally: if there exist k bad sets such that max multiplicity <= k/2 (no, < k/2), impossible.
//   (e) Check if a quick projected subgradient / mirror descent finds w > 0; if not, run exact simplex!

struct Constraint {
    double a[6]; // sum a[j]*w[j] > 0  (since sum w_j = 1, w(B) > 1/2 is sum_{j in B} w_j - sum_{j not in B} w_j > 0!)
};
// WHOA!! Notice that!!
// Since sum_{j=0}^5 w_j = 1:
//   w(B) > 1/2  <==>  w(B) - w(V \ B) > 0 !!
//   w(N^+(S)) > w(S)  <==>  w(N^+(S)) - w(S) > 0 !!
//   w_j > 0  <==>  e_j . w > 0 !!
// EVERY SINGLE CONSTRAINT IS HOMOGENEOUS: c . w > 0 !!
// By Farkas' Lemma / Gordan's Theorem, there exists w > 0 with c_i . w > 0 for all i
// iff 0 is NOT in the convex hull of {c_i, e_0, ..., e_5}!
// We can test feasibility by simple multiplicative-weights / perceptron OR exact simplex!

bool test_feasible_6(const vector<array<int8_t, 6>>& cons) {
    // Fast multiplicative weights / perceptron to find w > 0 with c.w > 0 for all c in cons
    // Wait: we want ZERO false negatives (never miss a survivor!).
    // A Farkas certificate lambda_i >= 0 (not all 0) with sum lambda_i * c_i <= 0 (componentwise)
    // PROVES infeasibility with 100% certainty (since w > 0 => sum lambda_i (c_i . w) > 0, contradiction)!
    // Let's find either a feasible w > 0 (confirming survivor) OR a Farkas certificate lambda >= 0 with sum lambda_i c_i <= 0!
    // Using Frank-Wolfe / Wolfe-like / Perceptron on the dual (minimizing ||sum lambda_i c_i||^2 over simplex,
    // or rather minimizing ||max(0, sum lambda_i c_i)||^2):
    int m = (int)cons.size();
    // Maintain v = sum lambda_i c_i (as convex combination)
    // Actually, for m <= 60 and d = 6, we can run von Neumann / Frank-Wolfe for 150 steps:
    // At step t, let p_j = max(0, v_j). If sum p_j == 0, then v <= 0 => FARKAS CERTIFICATE FOUND (PROVEN INFEASIBLE)!
    // Otherwise, let w = p / sum(p). Check if c_i . w > 0 for all i!
    //   - If YES: w >= 0 satisfies c_i . w > 0 for all i! (Even if some w_j == 0, perturbing w_j += eps still satisfies c_i . w > 0!)
    //     Wait: YES!! Because c_i . w > 0 is a STRICT inequality, if there exists w >= 0 with c_i . w > 0 for all i,
    //     then w + eps * (1,1,1,1,1,1) > 0 ALSO satisfies c_i . w > 0 for all i!!
    //     SO w >= 0 with min_i (c_i . w) > 0 IS 100% EQUIVALENT TO STRICT FEASIBILITY!!
    //   - If NO: pick i* minimizing c_i . w (which is <= 0). Update v = (1 - alpha) * v + alpha * c_{i*}!
    //     By Gilbert's / Frank-Wolfe theorem, this minimizes 1/2 ||max(0, v)||^2!
    double v[6];
    for (int j = 0; j < 6; ++j) v[j] = cons[0][j];
    for (int iter = 0; iter < 400; ++iter) {
        double p[6], sp = 0.0;
        for (int j = 0; j < 6; ++j) {
            p[j] = (v[j] > 0.0) ? v[j] : 0.0;
            sp += p[j];
        }
        if (sp <= 1e-12) {
            // Proven infeasible (v <= 1e-12 everywhere; double-check exact <= 0 later if needed,
            // wait: with 1e-12 tolerance, let's check if v[j] <= 1e-9 is safe, or use exact check if close)
            return false; // infeasible!
        }
        // Test w = p / sp
        int best_i = -1;
        double min_dot = 1e18;
        for (int i = 0; i < m; ++i) {
            double dot = 0.0;
            for (int j = 0; j < 6; ++j) dot += cons[i][j] * p[j];
            if (dot < min_dot) {
                min_dot = dot;
                best_i = i;
            }
        }
        if (min_dot > 1e-9 * sp) {
            return true; // STRICTLY FEASIBLE!
        }
        // Exact line search for min_{alpha in [0,1]} ||max(0, (1-a)v + a c)||^2
        // Simple step size alpha = 2.0 / (iter + 2.0) or exact quadratic step on active coords
        double num = 0.0, den = 0.0;
        for (int j = 0; j < 6; ++j) {
            double d = cons[best_i][j] - v[j];
            num += p[j] * (-d);
            den += d * d;
        }
        double alpha = (den > 1e-15) ? (num / den) : (2.0 / (iter + 2.0));
        if (alpha < 0.0) alpha = 0.0;
        if (alpha > 1.0) alpha = 1.0;
        if (alpha < 1e-6) alpha = 2.0 / (iter + 2.0);
        for (int j = 0; j < 6; ++j) {
            v[j] = (1.0 - alpha) * v[j] + alpha * cons[best_i][j];
        }
    }
    // If didn't converge to v <= 0, treat conservatively as potential survivor so we inspect it!
    return true;
}

void check_all_6v_oriented() {
    cout << "\n=== Target 2A: Exhaustive ALL 3^15 = 14,348,907 6-vertex Oriented Supports ===" << endl;
    // Pairs (u, v) with 0 <= u < v < 6
    pair<int,int> pairs[15];
    int idx = 0;
    for (int u = 0; u < 6; ++u)
        for (int v = u + 1; v < 6; ++v)
            pairs[idx++] = {u, v};

    // Precompute powers of 3
    long long total = 14348907LL; // 3^15
    long long passed_deg = 0;
    long long passed_disj = 0;
    long long survivors_1step = 0;
    long long survivors_2step = 0;
    vector<array<int,6>> example_survivors;

    int adj[6];
    // Recursive enumeration over 15 pairs is faster than % 3 division!
    // Even simpler: iterative base-3 counter!
    int trits[15] = {0};
    memset(adj, 0, sizeof(adj));

    vector<array<int8_t, 6>> cons;
    cons.reserve(128);
    int isets[64];
    int bad1[64];

    for (long long g = 0; g < total; ++g) {
        // Check min out-degree >= 1
        bool ok_deg = true;
        for (int u = 0; u < 6; ++u) {
            if (adj[u] == 0) { ok_deg = false; break; }
        }
        if (ok_deg) {
            passed_deg++;
            // Collect all nonempty independent sets
            int n_is = 0;
            for (int m = 1; m < 64; ++m) {
                if (is_indep(adj, m)) isets[n_is++] = m;
            }
            // Quick check: collect all 1-step & 2-step acyclic-rem bad masks (minimal ones)
            // Use a 64-bit bitset of bad masks!
            uint64_t bad_seen = 0;
            bool trivial_kill = false;
            for (int i = 0; i < n_is; ++i) {
                int S1 = isets[i];
                int B1 = N1_closed(adj, S1) & ~S1;
                int H1 = 63 ^ (S1 | B1);
                if (is_dag(adj, H1)) {
                    if (B1 == 0) { trivial_kill = true; break; }
                    bad_seen |= (1ULL << B1);
                } else {
                    // 2-step: pick S2 subset H1
                    for (int j = 0; j < n_is; ++j) {
                        int S2 = isets[j];
                        if ((S2 & H1) != S2) continue;
                        int B2 = (N1_closed(adj, S2) & H1) & ~S2;
                        int H2 = H1 ^ (S2 | B2);
                        if (is_dag(adj, H2)) {
                            int B = B1 | B2;
                            if (B == 0) { trivial_kill = true; break; }
                            bad_seen |= (1ULL << B);
                        }
                    }
                    if (trivial_kill) break;
                }
            }
            if (!trivial_kill) {
                // Fast disjoint bad-set check: if B1 & B2 == 0, then w(B1) + w(B2) <= 1, kills!
                int nb = 0;
                uint64_t bm = bad_seen;
                while (bm) {
                    int b = __builtin_ctzll(bm);
                    bad1[nb++] = b;
                    bm &= bm - 1;
                }
                for (int i = 0; i < nb && !trivial_kill; ++i) {
                    for (int j = i + 1; j < nb; ++j) {
                        if ((bad1[i] & bad1[j]) == 0) {
                            trivial_kill = true;
                            break;
                        }
                    }
                }
            }
            if (!trivial_kill) {
                passed_disj++;
                cons.clear();
                // Add Thm 2.12 constraints: w(N^+(S)) - w(S) > 0
                for (int i = 0; i < n_is; ++i) {
                    int S = isets[i];
                    int B = N1_closed(adj, S) & ~S;
                    array<int8_t, 6> c = {0,0,0,0,0,0};
                    for (int v = 0; v < 6; ++v) {
                        if ((B >> v) & 1) c[v] = 1;
                        else if ((S >> v) & 1) c[v] = -1;
                    }
                    cons.push_back(c);
                }
                // Add 1-step & 2-step Thm 2.16 constraints: w(B) - w(V\B) > 0
                uint64_t bm = bad_seen;
                while (bm) {
                    int B = __builtin_ctzll(bm);
                    array<int8_t, 6> c;
                    for (int v = 0; v < 6; ++v) c[v] = ((B >> v) & 1) ? 1 : -1;
                    cons.push_back(c);
                    bm &= bm - 1;
                }
                if (test_feasible_6(cons)) {
                    survivors_2step++;
                    if (example_survivors.size() < 10) {
                        array<int,6> a;
                        for (int u = 0; u < 6; ++u) a[u] = adj[u];
                        example_survivors.push_back(a);
                    }
                }
            }
        }

        // Increment base-3 counter and update adj incrementally
        int pos = 0;
        while (pos < 15) {
            int u = pairs[pos].first, v = pairs[pos].second;
            if (trits[pos] == 0) {
                trits[pos] = 1;
                adj[u] |= (1 << v);
                break;
            } else if (trits[pos] == 1) {
                trits[pos] = 2;
                adj[u] &= ~(1 << v);
                adj[v] |= (1 << u);
                break;
            } else {
                trits[pos] = 0;
                adj[v] &= ~(1 << u);
                pos++;
            }
        }
    }

    cout << "Total 6v oriented digraphs: " << total << endl;
    cout << "Passed min_outdeg >= 1:     " << passed_deg << endl;
    cout << "Passed disjoint-bad filter: " << passed_disj << endl;
    cout << "2-step + Thm 2.12 survivors: " << survivors_2step << endl;
    for (auto& a : example_survivors) {
        cout << "  Survivor adj=[";
        for (int u = 0; u < 6; ++u) cout << a[u] << (u < 5 ? "," : "");
        cout << "]" << endl;
    }
}

int main() {
    check_okp_c2_n5_exhaustive();
    check_okp_targeted();
    check_all_6v_oriented();
    return 0;
}
