#include <bits/stdc++.h>
using namespace std;

using Mask = uint64_t;

struct Digraph {
    int n;
    Mask out[64], in[64];
};

Mask out_kernel_acyclic(const Digraph &D, Mask sub) {
    // In an acyclic induced subdigraph, peel sources iteratively
    Mask rem = sub, K = 0;
    while (rem) {
        Mask srcs = 0;
        for (Mask m = rem; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            if ((D.in[v] & rem) == 0) srcs |= (1ULL << v);
        }
        if (!srcs) return 0; // not acyclic (shouldn't happen)
        K |= srcs;
        Mask dom = srcs;
        for (Mask m = srcs; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            dom |= D.out[v];
        }
        rem &= ~dom;
    }
    return K;
}

// Block-Swap on SF 2-dicolorable D[W] (W = U0 | T0, both acyclic)
bool strong_p_2dicol(const Digraph &D, Mask U0, Mask T0, Mask &Q1, Mask &Q2) {
    Mask U = U0, T = T0, W = U0 | T0;
    // Sequential initialization: move u in U with no in-neighbor in T to T
    while (true) {
        int mv = -1;
        for (Mask m = U; m; m &= m - 1) {
            int u = __builtin_ctzll(m);
            if ((D.in[u] & T) == 0) { mv = u; break; }
        }
        if (mv == -1) break;
        U ^= (1ULL << mv);
        T |= (1ULL << mv);
    }
    for (int step = 0; step <= 64; ++step) {
        Mask nU = 0;
        for (Mask m = U; m; m &= m - 1) nU |= D.out[__builtin_ctzll(m)];
        Mask X = T & ~nU;
        Mask K2 = out_kernel_acyclic(D, T);
        Mask srcX = 0;
        for (Mask m = X; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            if ((D.in[x] & X) == 0) srcX |= (1ULL << x);
        }
        Mask P = K2 & srcX;
        if (!P) {
            // Termination: Q2 = K2, Q1 = K_X | K_Y
            Mask KX = out_kernel_acyclic(D, X & ~K2);
            Mask nKX = 0;
            for (Mask m = KX; m; m &= m - 1) nKX |= D.out[__builtin_ctzll(m)];
            Mask KY = out_kernel_acyclic(D, U & ~nKX);
            Q1 = KX | KY;
            Q2 = K2;
            return true;
        }
        U |= P;
        T &= ~P;
        // Sequential S
        while (true) {
            int mv = -1;
            for (Mask m = U; m; m &= m - 1) {
                int u = __builtin_ctzll(m);
                if ((D.in[u] & T) == 0) { mv = u; break; }
            }
            if (mv == -1) break;
            U ^= (1ULL << mv);
            T |= (1ULL << mv);
        }
    }
    return false;
}

Mask n1_mask(const Digraph &D, Mask S) {
    Mask r = S;
    for (Mask m = S; m; m &= m - 1) r |= D.out[__builtin_ctzll(m)];
    return r;
}
Mask n2_mask(const Digraph &D, Mask S) {
    return n1_mask(D, n1_mask(D, S));
}
bool is_indep(const Digraph &D, Mask S) {
    for (Mask m = S; m; m &= m - 1) {
        if (D.out[__builtin_ctzll(m)] & S) return false;
    }
    return true;
}

int main() {
    mt19937_64 rng(20261205);
    long long total_sf_w = 0;
    long long direct_ok = 0;
    long long both_blocked = 0;
    long long drop_ok = 0;
    long long drop_still_uncov = 0;
    long long drop_plus_iter_ok = 0;
    int min_esc_n = 100;
    Digraph min_D;
    Mask min_U = 0, min_V1 = 0, min_V2 = 0, min_Q1 = 0, min_Q2 = 0, min_M1 = 0, min_M2 = 0;

    int min_drop_fail_n = 100;
    Digraph min_DF;
    Mask min_DF_U = 0, min_DF_V1 = 0, min_DF_V2 = 0;

    for (int tr = 0; tr < 400000; ++tr) {
        int n = 6 + (rng() % 13); // n in 6..18
        int c1 = 1 + (rng() % (n - 2));
        int c2 = 1 + (rng() % (n - c1 - 1));
        int c3 = n - c1 - c2;
        if (c3 < 1) continue;
        Digraph D;
        D.n = n;
        memset(D.out, 0, sizeof(D.out));
        memset(D.in, 0, sizeof(D.in));
        auto add = [&](int u, int v) {
            if (u == v) return;
            D.out[u] |= (1ULL << v);
            D.in[v] |= (1ULL << u);
        };
        int p_in = 15 + (rng() % 40);
        int p_cross = 10 + (rng() % 35);
        Mask V1 = ((1ULL << c1) - 1);
        Mask V2 = ((1ULL << c2) - 1) << c1;
        Mask V3 = ((1ULL << c3) - 1) << (c1 + c2);
        // Acyclic inside each class
        for (int u = 0; u < c1; ++u)
            for (int v = u + 1; v < c1; ++v)
                if ((int)(rng() % 100) < p_in) add(u, v);
        for (int u = c1; u < c1 + c2; ++u)
            for (int v = u + 1; v < c1 + c2; ++v)
                if ((int)(rng() % 100) < p_in) add(u, v);
        for (int u = c1 + c2; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((int)(rng() % 100) < p_in) add(u, v);
        // Cross arcs (digons allowed!)
        for (int u = 0; u < n; ++u) {
            int cu = (u < c1) ? 0 : (u < c1 + c2 ? 1 : 2);
            for (int v = 0; v < n; ++v) {
                int cv = (v < c1) ? 0 : (v < c1 + c2 ? 1 : 2);
                if (cu != cv && (int)(rng() % 100) < p_cross) add(u, v);
            }
        }
        // Ensure SF
        Mask full = (1ULL << n) - 1;
        for (int v = 0; v < n; ++v) {
            if (D.in[v] == 0) {
                int u = rng() % n;
                while (u == v || ((u < c1 && v < c1) || (u >= c1 && u < c1+c2 && v >= c1 && v < c1+c2) || (u >= c1+c2 && v >= c1+c2)))
                    u = rng() % n;
                add(u, v);
            }
        }
        // Saturate U = V3 into W = V1 | V2 so U <= N+(W)
        Mask U = V3, W1 = V1, W2 = V2;
        while (true) {
            int mv = -1;
            for (Mask m = U; m; m &= m - 1) {
                int u = __builtin_ctzll(m);
                if ((D.in[u] & (W1 | W2)) == 0) { mv = u; break; }
            }
            if (mv == -1) break;
            U ^= (1ULL << mv);
            W1 |= (1ULL << mv);
        }
        Mask W = W1 | W2;
        if (!U) continue;
        // Check D[W] is SF
        bool w_sf = true;
        for (Mask m = W; m; m &= m - 1) {
            if ((D.in[__builtin_ctzll(m)] & W) == 0) { w_sf = false; break; }
        }
        if (!w_sf) continue;
        total_sf_w++;

        Mask Q1 = 0, Q2 = 0;
        strong_p_2dicol(D, W1, W2, Q1, Q2);
        Mask M1 = full & ~n2_mask(D, Q1);
        Mask M2 = full & ~n2_mask(D, Q2);
        assert((M1 & W) == 0 && (M2 & W) == 0 && (M1 & M2) == 0);
        Mask KM1 = out_kernel_acyclic(D, M1);
        Mask KM2 = out_kernel_acyclic(D, M2);

        bool ok1 = is_indep(D, Q1 | KM1) && (__builtin_popcountll(Q1 | KM1) * 2 <= n);
        bool ok2 = is_indep(D, Q2 | KM2) && (__builtin_popcountll(Q2 | KM2) * 2 <= n);
        if (ok1 || ok2) {
            direct_ok++;
            continue;
        }
        both_blocked++;
        if (n < min_esc_n) {
            min_esc_n = n;
            min_D = D; min_U = U; min_V1 = W1; min_V2 = W2;
            min_Q1 = Q1; min_Q2 = Q2; min_M1 = M1; min_M2 = M2;
        }
        // Test Repair A: drop blocked vertices of Q_W^(i)
        auto try_drop = [&](Mask QW, Mask KM) -> bool {
            Mask nKM = 0;
            for (Mask m = KM; m; m &= m - 1) nKM |= D.out[__builtin_ctzll(m)];
            Mask Qhat = (QW & ~nKM) | KM;
            return (n2_mask(D, Qhat) == full) && (__builtin_popcountll(Qhat) * 2 <= n);
        };
        if (try_drop(Q1, KM1) || try_drop(Q2, KM2)) {
            drop_ok++;
        } else {
            drop_still_uncov++;
            if (n < min_drop_fail_n) {
                min_drop_fail_n = n;
                min_DF = D; min_DF_U = U; min_DF_V1 = W1; min_DF_V2 = W2;
            }
            // Test Repair B: iterated drop + add QK of uncovered
            auto try_iter = [&](Mask QW, Mask KM) -> bool {
                Mask Q = QW;
                Mask curM = KM;
                for (int it = 0; it < 20; ++it) {
                    Mask ncur = 0;
                    for (Mask m = curM; m; m &= m - 1) ncur |= D.out[__builtin_ctzll(m)];
                    Q = (Q & ~ncur) | curM;
                    Mask uncov = full & ~n2_mask(D, Q);
                    if (!uncov) return is_indep(D, Q) && (__builtin_popcountll(Q) * 2 <= n);
                    // find QK of D[uncov] (greedy: take sources or any indep set)
                    // actually take out-kernel of uncov cap U, or just a QK of D[uncov]
                    Mask rem = uncov, qk = 0;
                    while (rem) {
                        int v = __builtin_ctzll(rem);
                        // pick vertex with min in-degree in rem
                        int best_v = v, best_d = 100;
                        for (Mask m = rem; m; m &= m - 1) {
                            int x = __builtin_ctzll(m);
                            int d = __builtin_popcountll(D.in[x] & rem);
                            if (d < best_d) { best_d = d; best_v = x; }
                        }
                        qk |= (1ULL << best_v);
                        rem &= ~((1ULL << best_v) | D.out[best_v] | D.in[best_v]);
                    }
                    curM = qk;
                }
                return false;
            };
            if (try_iter(Q1, KM1) || try_iter(Q2, KM2)) drop_plus_iter_ok++;
        }
    }
    cout << "total_sf_w=" << total_sf_w << " direct_ok=" << direct_ok
         << " both_blocked=" << both_blocked << endl;
    cout << "  among both_blocked: drop_ok=" << drop_ok
         << " drop_still_uncov=" << drop_still_uncov
         << " drop_plus_iter_ok=" << drop_plus_iter_ok << endl;
    if (min_esc_n < 100) {
        cout << "MIN ESCAPER n=" << min_esc_n << " |W1|=" << __builtin_popcountll(min_V1)
             << " |W2|=" << __builtin_popcountll(min_V2) << " |U|=" << __builtin_popcountll(min_U)
             << " Q1=" << min_Q1 << " M1=" << min_M1 << " Q2=" << min_Q2 << " M2=" << min_M2 << endl;
        cout << "  arcs:";
        for (int u = 0; u < min_D.n; ++u)
            for (int v = 0; v < min_D.n; ++v)
                if (min_D.out[u] & (1ULL << v)) cout << " " << u << "->" << v;
        cout << endl;
    }
    if (min_drop_fail_n < 100) {
        cout << "MIN DROP-FAIL n=" << min_drop_fail_n << endl;
    }
    return 0;
}
