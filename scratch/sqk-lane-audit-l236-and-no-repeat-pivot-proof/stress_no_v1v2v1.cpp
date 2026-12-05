#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;
using u64 = uint64_t;

struct Digraph {
    int n;
    u32 out[32];
    u32 in[32];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
};

inline bool is_dag(const Digraph& g, u32 mask) {
    u32 rem = mask;
    while (rem) {
        u32 srcs = 0;
        u32 tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((g.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (!srcs) return false;
        rem &= ~srcs;
    }
    return true;
}

inline bool is_sf(const Digraph& g) {
    for (int i = 0; i < g.n; ++i)
        if (g.in[i] == 0) return false;
    return true;
}

inline u32 nplus(const Digraph& g, u32 S) {
    u32 res = 0;
    while (S) {
        int v = __builtin_ctz(S);
        S &= S - 1;
        res |= g.out[v];
    }
    return res;
}

inline bool is_cic(const Digraph& g, u32 V1, u32 V2) {
    return (V1 & ~nplus(g, V2)) == 0;
}

inline u32 source_kernel(const Digraph& g, u32 mask) {
    u32 rem = mask;
    u32 K = 0;
    while (rem) {
        u32 srcs = 0;
        u32 tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((g.in[v] & rem) == 0) srcs |= (1u << v);
        }
        K |= srcs;
        u32 killed = srcs | (nplus(g, srcs) & rem);
        rem &= ~killed;
    }
    return K;
}

inline u32 compute_B(const Digraph& g, u32 V1, u32 V2, bool require_srcX, u32* out_X = nullptr, u32* out_K2 = nullptr) {
    u32 K2 = source_kernel(g, V2);
    u32 X = V2 & ~nplus(g, V1);
    if (out_X) *out_X = X;
    if (out_K2) *out_K2 = K2;
    if (!require_srcX) return K2 & X;
    u32 srcX = 0;
    u32 tmp = X;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        if ((g.in[v] & X) == 0) srcX |= (1u << v);
    }
    return K2 & srcX;
}

inline u32 compute_S(const Digraph& g, u32 V1, u32 V2, u32 P) {
    u32 S = 0;
    u32 tmp = V1;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        if (((g.in[v] & V2) & ~P) == 0) S |= (1u << v);
    }
    return S;
}

Digraph random_cic_sf(int n, int k1, mt19937_64& rng, double p_in = 0.25, double p_cross = 0.20) {
    Digraph g(n);
    for (int i = 0; i < k1; ++i)
        for (int j = i + 1; j < k1; ++j)
            if ((rng() & 1023) < (u64)(p_in * 1024)) g.add_arc(i, j);
    for (int i = k1; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if ((rng() & 1023) < (u64)(p_in * 1024)) g.add_arc(i, j);
    for (int i = 0; i < k1; ++i)
        for (int j = k1; j < n; ++j) {
            if ((rng() & 1023) < (u64)(p_cross * 1024)) g.add_arc(i, j);
            if ((rng() & 1023) < (u64)(p_cross * 1024)) g.add_arc(j, i);
        }
    u32 V2 = ((1u << n) - 1u) ^ ((1u << k1) - 1u);
    for (int i = 0; i < k1; ++i) {
        if ((g.in[i] & V2) == 0) {
            int u = k1 + (rng() % (n - k1));
            g.add_arc(u, i);
        }
    }
    for (int i = k1; i < n; ++i) {
        if (g.in[i] == 0) {
            int u = (i == k1) ? (rng() % k1) : (rng() % i);
            g.add_arc(u, i);
        }
    }
    return g;
}

int main() {
    mt19937_64 rng(202612052371ULL);

    // Part 1: Stress-test No-(V1->V2->V1) and Strong-P endpoint on 2,000,000 random runs
    // using random nonempty subsets P subseteq B = K2 cap src(D[X])!
    u64 v1v2v1_fails = 0, retX_fails = 0, repPiv_fails = 0, sp_fails = 0;
    int max_steps = 0, max_v2v1v2 = 0;
    u64 total_runs = 2000000;

    for (u64 run = 0; run < total_runs; ++run) {
        int n = 5 + (run % 16); // n = 5..20
        int k1 = 1 + (rng() % (n - 2));
        u32 all = (1u << n) - 1u;
        u32 V1 = (1u << k1) - 1u;
        u32 V2 = all ^ V1;
        Digraph g = random_cic_sf(n, k1, rng, 0.25, 0.20);

        u32 moved_1to2 = 0;
        u32 pivoted = 0;
        int steps = 0;
        while (true) {
            u32 X = 0, K2 = 0;
            u32 B = compute_B(g, V1, V2, true, &X, &K2);
            if ((pivoted & V2) & X) retX_fails++;
            if (pivoted & B) repPiv_fails++;
            if (moved_1to2 & B) v1v2v1_fails++;
            if (!B) {
                // Verify 1-line Strong-P construction!
                u32 M = X & ~K2;
                u32 V1s = V1 | M;
                u32 V2s = V2 & ~M;
                u32 Q1 = K2;
                u32 Q2 = source_kernel(g, V1s);
                u32 cov1 = Q1 | nplus(g, Q1);
                u32 cov2 = Q2 | nplus(g, Q2);
                bool ok = is_dag(g, V1s) && is_dag(g, V2s) &&
                          ((V2s & ~nplus(g, V1s)) == 0) &&
                          ((Q1 & Q2) == 0) &&
                          ((cov1 | cov2) == all);
                if (!ok) sp_fails++;
                break;
            }
            // Choose random nonempty subset P of B (mode 0: single, mode 1: batch, mode 2: random subset)
            u32 P = 0;
            int mode = run % 3;
            if (mode == 0) P = 1u << __builtin_ctz(B);
            else if (mode == 1) P = B;
            else {
                P = B & (u32)rng();
                if (!P) P = 1u << __builtin_ctz(B);
            }
            u32 S = compute_S(g, V1, V2, P);
            pivoted |= P;
            moved_1to2 |= S;
            V1 = (V1 & ~S) | P;
            V2 = all ^ V1;
            steps++;
            if (steps > n) { sp_fails++; break; }
        }
        if (steps > max_steps) max_steps = steps;
        int osc = __builtin_popcount(pivoted & V2);
        if (osc > max_v2v1v2) max_v2v1v2 = osc;
    }
    cout << "PART 1 (2M arbitrary-subset runs, n=5..20): "
         << "v1v2v1_fails=" << v1v2v1_fails
         << " retX_fails=" << retX_fails
         << " repPiv_fails=" << repPiv_fails
         << " sp_fails=" << sp_fails
         << " max_steps=" << max_steps
         << " max_v2v1v2=" << max_v2v1v2 << "\n";

    // Part 2: Sharpness check — if we drop src(D[X]) and allow ANY s in K2 cap X,
    // does V1->V2->V1 happen? Find a minimal witness!
    bool found_sharp = false;
    for (int n = 6; n <= 12 && !found_sharp; ++n) {
        for (int trial = 0; trial < 200000 && !found_sharp; ++trial) {
            int k1 = 1 + (rng() % (n - 3));
            u32 all = (1u << n) - 1u;
            u32 V1_0 = (1u << k1) - 1u;
            Digraph g = random_cic_sf(n, k1, rng, 0.25, 0.20);
            u32 V1 = V1_0, V2 = all ^ V1;
            u32 moved_1to2 = 0, pivoted = 0;
            for (int step = 0; step < 20; ++step) {
                u32 X = 0, K2 = 0;
                u32 B = compute_B(g, V1, V2, false, &X, &K2); // K2 cap X WITHOUT src(D[X])!
                if (!B) break;
                if (moved_1to2 & B) {
                    found_sharp = true;
                    cout << "PART 2 SHARPNESS WITNESS (dropping src(D[X]) allows V1->V2->V1!): n=" << n
                         << " k1=" << k1 << " step=" << step << " v=" << __builtin_ctz(moved_1to2 & B) << "\n";
                    cout << "  V1_0 = [";
                    for (int i = 0; i < k1; ++i) cout << (i ? "," : "") << i;
                    cout << "]\n  Arcs = [";
                    bool f = true;
                    for (int u = 0; u < n; ++u)
                        for (int v = 0; v < n; ++v)
                            if (g.has_arc(u, v)) { if (!f) cout << ","; cout << "(" << u << "," << v << ")"; f = false; }
                    cout << "]\n";
                    break;
                }
                // Pick highest-bit vertex in K2 cap X (preferring non-srcX!)
                u32 B_src = compute_B(g, V1, V2, true);
                u32 pref = B & ~B_src;
                u32 P = pref ? (1u << __builtin_ctz(pref)) : (1u << __builtin_ctz(B));
                u32 S = compute_S(g, V1, V2, P);
                pivoted |= P;
                moved_1to2 |= S;
                V1 = (V1 & ~S) | P;
                V2 = all ^ V1;
            }
        }
    }
    if (!found_sharp) cout << "PART 2: no sharpness witness found\n";

    // Part 3: Find W5_Thm37_NoSP_SC (5-vertex SC oriented digraph with CIC (V1,V2), s in K2 cap X,
    // Disjoint-K2 holds: K2\{s} subseteq N^+(src(D[S(s)])), but (K2, K2') fails Axiom 4!)
    bool found_w5 = false;
    for (int trial = 0; trial < 500000 && !found_w5; ++trial) {
        int n = 5;
        int k1 = 1 + (rng() % 3);
        u32 all = (1u << n) - 1u;
        u32 V1 = (1u << k1) - 1u;
        u32 V2 = all ^ V1;
        Digraph g(n);
        // Oriented: no digons!
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                int r = rng() % 3;
                if (r == 1) g.add_arc(u, v);
                else if (r == 2) g.add_arc(v, u);
            }
        }
        if (!is_dag(g, V1) || !is_dag(g, V2) || !is_sf(g) || !is_cic(g, V1, V2)) continue;
        // Check strongly connected
        bool sc = true;
        for (int s = 0; s < n && sc; ++s) {
            u32 vis = 1u << s, q = 1u << s;
            while (q) {
                int u = __builtin_ctz(q); q &= q - 1;
                u32 nxt = g.out[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != all) sc = false;
        }
        if (!sc) continue;
        u32 X = 0, K2 = 0;
        u32 B = compute_B(g, V1, V2, false, &X, &K2);
        u32 tmp = B;
        while (tmp && !found_w5) {
            int s = __builtin_ctz(tmp); tmp &= tmp - 1;
            u32 P = 1u << s;
            u32 S = compute_S(g, V1, V2, P);
            if (!S) continue;
            u32 srcS = 0;
            u32 t2 = S;
            while (t2) {
                int v = __builtin_ctz(t2); t2 &= t2 - 1;
                if ((g.in[v] & S) == 0) srcS |= (1u << v);
            }
            if (((K2 & ~P) & ~nplus(g, srcS)) == 0) {
                // Disjoint-K2 holds! Compute K2'
                u32 V2p = (V2 & ~P) | S;
                u32 K2p = source_kernel(g, V2p);
                u32 cov = K2 | nplus(g, K2) | K2p | nplus(g, K2p);
                if ((K2 & K2p) == 0 && cov != all) {
                    found_w5 = true;
                    cout << "PART 3 W5_Thm37_NoSP_SC FOUND: k1=" << k1 << " s=" << s << "\n";
                    cout << "  V1 = [";
                    for (int i = 0; i < k1; ++i) cout << (i ? "," : "") << i;
                    cout << "]\n  Arcs = [";
                    bool f = true;
                    for (int u = 0; u < n; ++u)
                        for (int v = 0; v < n; ++v)
                            if (g.has_arc(u, v)) { if (!f) cout << ","; cout << "(" << u << "," << v << ")"; f = false; }
                    cout << "]\n";
                }
            }
        }
    }
    return 0;
}
