#include <bits/stdc++.h>
using namespace std;

// Test:
// 1. Can ANY odd oriented SF Delta^- <= 6 digraph satisfy V0/V1 relaxation with STRICTLY POSITIVE sum,
//    OR satisfy V0/V1 relaxation WITHOUT sibling leaves?
// 2. Can ANY oriented SF Delta^+ <= 3 (or <= 4) digraph satisfy Theorem 2.1+?

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add(int u, int v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); }
    void rem(int u, int v) { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
};

// Compute V0/V1 relaxation deficit and full Thm 2.1+ deficit and Clean-Dom failures
struct EvalRes {
    int v0v1_def;     // sum_v max(0, d^+(v) + 2 + is_V1 - |S_v|)
    int v0v1_sum;     // sum_v (|S_v| - d^+(v) - 2 - is_V1)
    int thm21p_def;   // sum_v max(0, req - |S_iso|)
    int cdom_fails;   // number of v with N^+(v) subset N^+(S_iso(v))
    int sibling_pairs; // number of sibling leaf pairs (same parent, same single out-nbr)
};

EvalRes evaluate(const Digraph& D) {
    int n = D.n;
    int e = (n % 2 == 0) ? 1 : 0;
    uint64_t ALL = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    EvalRes res = {0, 0, 0, 0, 0};

    // Count sibling leaf pairs
    for (int u = 0; u < n; ++u) {
        if (__builtin_popcountll(D.in[u]) == 1 && __builtin_popcountll(D.out[u]) == 1) {
            for (int v = u + 1; v < n; ++v) {
                if (D.in[v] == D.in[u] && D.out[v] == D.out[u]) res.sibling_pairs++;
            }
        }
    }

    for (int v = 0; v < n; ++v) {
        uint64_t closed_out = D.out[v] | (1ULL << v);
        uint64_t H = ALL & ~closed_out;
        // Initial sources S_v of H
        uint64_t Sv = 0;
        for (int u = 0; u < n; ++u) {
            if (((H >> u) & 1) && (D.in[u] & H) == 0) Sv |= (1ULL << u);
        }
        // Greedy peeling of non-isolated sources in H
        uint64_t rem = H;
        int q0 = 0, r0 = 0;
        while (true) {
            int pick = -1;
            for (int u = 0; u < n; ++u) {
                if (((rem >> u) & 1) && (D.in[u] & rem) == 0 && (D.out[u] & rem) != 0) {
                    pick = u; break;
                }
            }
            if (pick == -1) break;
            q0++;
            uint64_t del = (rem & D.out[pick]) | (1ULL << pick);
            r0 += __builtin_popcountll(del);
            rem &= ~del;
        }
        // Isolated vertices remaining in rem
        uint64_t iso = 0;
        for (int u = 0; u < n; ++u) {
            if (((rem >> u) & 1) && (D.in[u] & rem) == 0 && (D.out[u] & rem) == 0) {
                iso |= (1ULL << u);
            }
        }
        uint64_t S_iso = iso & Sv;
        uint64_t I_cov = iso & ~Sv;
        int dp = __builtin_popcountll(D.out[v]);
        int sv_cnt = __builtin_popcountll(Sv);
        int is_V1 = (q0 > 0) ? 1 : 0;
        int margin_v0v1 = sv_cnt - dp - 2 - e - is_V1;
        res.v0v1_sum += margin_v0v1;
        if (margin_v0v1 < 0) res.v0v1_def += -margin_v0v1;

        int req_21p = dp + 2 + e + (r0 - 2 * q0) + __builtin_popcountll(I_cov);
        int m21p = __builtin_popcountll(S_iso) - req_21p;
        if (m21p < 0) res.thm21p_def += -m21p;

        // Clean-Dom check: N^+(v) subset N^+(S_iso)?
        uint64_t out_Siso = 0;
        uint64_t cur = S_iso;
        while (cur) {
            int u = __builtin_ctzll(cur); cur &= cur - 1;
            out_Siso |= D.out[u];
        }
        if ((D.out[v] & ~out_Siso) == 0) res.cdom_fails++;
    }
    return res;
}

int main() {
    mt19937 rng(42);
    // 1. Test oriented SF Delta^+ <= 3 (n = 15, 21, 25, 31) for Thm 2.1+ deficit
    cout << "=== SA Probe: Oriented SF Delta^+ <= 3 and <= 4 on Thm 2.1+ ===\n";
    for (int Dp : {3, 4}) {
        int best_def = 1e9;
        for (int n : {15, 21, 25, 31}) {
            for (int run = 0; run < 20; ++run) {
                Digraph D(n);
                // Random oriented SF with out-deg in [2, Dp]
                for (int u = 0; u < n; ++u) {
                    int target = 2 + (rng() % (Dp - 1));
                    for (int tries = 0; tries < 50 && __builtin_popcountll(D.out[u]) < target; ++tries) {
                        int v = rng() % n;
                        if (v != u && !((D.out[u] >> v) & 1) && !((D.out[v] >> u) & 1)) D.add(u, v);
                    }
                }
                // Ensure source-free
                for (int v = 0; v < n; ++v) {
                    if (D.in[v] == 0) {
                        for (int u = 0; u < n; ++u) {
                            if (u != v && !((D.out[v] >> u) & 1) && __builtin_popcountll(D.out[u]) < Dp) {
                                D.add(u, v); break;
                            }
                        }
                    }
                }
                auto cur = evaluate(D);
                int sc = cur.thm21p_def;
                for (int step = 0; step < 800; ++step) {
                    int u = rng() % n;
                    int od = __builtin_popcountll(D.out[u]);
                    int v_old = -1, v_new = -1;
                    // Replace one out-arc of u (preserving source-free and oriented)
                    int outs[64], oc = 0;
                    for (int v = 0; v < n; ++v) if ((D.out[u] >> v) & 1) outs[oc++] = v;
                    if (oc == 0) continue;
                    v_old = outs[rng() % oc];
                    if (__builtin_popcountll(D.in[v_old]) <= 1) continue;
                    int cands[64], cc = 0;
                    for (int v = 0; v < n; ++v)
                        if (v != u && !((D.out[u] >> v) & 1) && !((D.out[v] >> u) & 1)) cands[cc++] = v;
                    if (cc == 0) continue;
                    v_new = cands[rng() % cc];
                    D.rem(u, v_old); D.add(u, v_new);
                    auto nxt = evaluate(D);
                    int ns = nxt.thm21p_def;
                    double temp = max(0.2, 5.0 * (1.0 - (double)step / 800.0));
                    if (ns <= sc || ((double)(rng() % 10000) / 10000.0) < exp((sc - ns) / temp)) {
                        sc = ns;
                        best_def = min(best_def, sc);
                    } else {
                        D.rem(u, v_new); D.add(u, v_old);
                    }
                }
            }
        }
        cout << "  Delta^+ <= " << Dp << ": best Thm 2.1+ deficit = " << best_def << "\n";
    }

    // 2. Test C5_2_hub_4leaves_prev and check if ANY odd SF Delta^- <= 6 can get v0v1_sum > 0!
    Digraph C5(25);
    for (int i = 0; i < 5; ++i) {
        C5.add(i, (i + 1) % 5);
        C5.add(i, (i + 2) % 5);
        for (int j = 0; j < 4; ++j) {
            int leaf = 5 + 4 * i + j;
            C5.add(i, leaf);
            C5.add(leaf, (i + 4) % 5);
        }
    }
    auto rC5 = evaluate(C5);
    cout << "\nC5_2_hub_4leaves_prev (n=25, odd, Delta^-=6): v0v1_def=" << rC5.v0v1_def
         << " v0v1_sum=" << rC5.v0v1_sum << " thm21p_def=" << rC5.thm21p_def
         << " cdom_fails=" << rC5.cdom_fails << " sibling_pairs=" << rC5.sibling_pairs << "\n";
    return 0;
}
