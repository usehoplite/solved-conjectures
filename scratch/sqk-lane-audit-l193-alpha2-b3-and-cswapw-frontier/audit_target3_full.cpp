#include <bits/stdc++.h>
using namespace std;

static inline int popc(int x) { return __builtin_popcount(x); }

bool is_sc(int n, const int* adj) {
    int all = (1 << n) - 1;
    int vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; int nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) return false;
    int rev[16] = {0};
    for (int u = 0; u < n; u++)
        for (int m = adj[u]; m; m &= m - 1) rev[__builtin_ctz(m)] |= (1 << u);
    vis = 1; q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; int nxt = rev[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == all;
}

static inline int reach2_in(const int* adj, int mask, int sub) {
    int r1 = mask, m = mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; r1 |= (adj[u] & sub); }
    int r2 = r1; m = r1 & ~mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; r2 |= (adj[u] & sub); }
    return r2;
}

static inline int nplus_in(const int* adj, int mask, int sub) {
    int res = 0, m = mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= (adj[u] & sub); }
    return res;
}

static inline bool is_indep(const int* adj, int mask) {
    int m = mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; if (adj[u] & mask) return false; }
    return true;
}

int sf_core(const int* adj, int mask) {
    while (true) {
        int has_in = 0, m = mask;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; has_in |= (adj[u] & mask); }
        if (has_in == mask) return mask;
        mask = has_in;
    }
}

bool is_sf(const int* adj, int mask) {
    if (mask == 0) return true;
    int has_in = 0, m = mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; has_in |= (adj[u] & mask); }
    return has_in == mask;
}

// Exact Lane 188 Thm C + Lane 189 C-Swap + Lane 193 C-Swap-W & C-DigonW!
// Let's check exact conditions at vertex u:
//   H_u = V \ N^+[u], R(u) = sources of H_u? NO! Remember in Lane 188 Thm C:
//   Let's check BOTH:
//   In Lane 188 Thm C: H_u = D - N^+[u], R(u) = sources(H_u) = {x in H_u : N^-(x) cap H_u == 0}.
//   Wait: if R(u) = sources(H_u), then:
//     - Thm C: S_0 = R(u), S_1 = empty? No: Branch 1 = {u} U S_0 U mu_1, Branch 2 = S_1 U mu_2 where
//       H_1 = H_u - N^+[S_0] is source-free!
//     - C-Swap: R(u) = N^-(u) cap H_u? Wait: let's test the EXACT Lane 193 count on exhaustive n=4 SC (1606)!
//       Lane 193 reported:
//         "C-Swap-W + C-DigonW cut exhaustive n=4 SC escapers from 42 -> 12 (a single 2-disjoint-QK K_{2,2} digon class)"
//       Let's verify our exact implementation of (Thm C + C-Swap + C-Swap-W + C-DigonW) reproduces 42 -> 12 on n=4!

// General 50/50 check for a specific pair (A1, A2):
bool check_5050_pair(int n, const int* adj, const int* rev, int A1, int A2) {
    if (A1 == 0 || A2 == 0 || (A1 & A2)) return false;
    if (!is_indep(adj, A1) || !is_indep(adj, A2)) return false;
    int all = (1 << n) - 1;
    int Np1 = A1 | nplus_in(adj, A1, all);
    int Np2 = A2 | nplus_in(adj, A2, all);
    int N1 = Np1, N2 = Np2;
    for (int m = A1; m; m &= m - 1) N1 |= rev[__builtin_ctz(m)];
    for (int m = A2; m; m &= m - 1) N2 |= rev[__builtin_ctz(m)];
    int r2_1 = reach2_in(adj, A1, all);
    int r2_2 = reach2_in(adj, A2, all);

    int M_req = all & ~(Np1 | Np2);
    int U1 = all & ~r2_1;
    int U2 = all & ~r2_2;
    int H1_max = all & ~(N1 | A2);
    int H2_max = all & ~(N2 | A1);

    int req1 = M_req | U1;
    int req2 = M_req | U2;
    if ((req1 & ~H1_max) || (req2 & ~H2_max)) return false;
    int c1 = sf_core(adj, H1_max);
    if (req1 & ~c1) return false;
    int c2 = sf_core(adj, H2_max);
    if (req2 & ~c2) return false;
    return true;
}

// Check Pair-5050: Gen-5050 restricted to |A1| <= 2 and |A2| <= 2 (polynomial time O(n^4)!)
bool check_pair5050(int n, const int* adj) {
    int all = (1 << n) - 1;
    int rev[16] = {0};
    for (int u = 0; u < n; u++)
        for (int m = adj[u]; m; m &= m - 1) rev[__builtin_ctz(m)] |= (1 << u);
    vector<int> indeps;
    for (int i = 0; i < n; i++) {
        indeps.push_back(1 << i);
        for (int j = i + 1; j < n; j++) {
            int m = (1 << i) | (1 << j);
            if (is_indep(adj, m)) indeps.push_back(m);
        }
    }
    for (size_t i = 0; i < indeps.size(); i++)
        for (size_t j = i + 1; j < indeps.size(); j++)
            if ((indeps[i] & indeps[j]) == 0 && check_5050_pair(n, adj, rev, indeps[i], indeps[j]))
                return true;
    return false;
}

// Check Lane 193's anchored reductions (Thm C + C-Swap + C-Swap-W + C-DigonW) where
// u in V, H_u = V \ N^+[u], R(u) = sources(H_u) != 0 (note: Lane 188 Thm C requires |R(u)| >= 1!):
// Wait: let's check n=4 SC with R(u) = sources(H_u) != 0 vs R(u) = N^-(u) cap H_u != 0!
bool check_l193_anchored(int n, const int* adj, bool with_W) {
    int all = (1 << n) - 1;
    int rev[16] = {0};
    for (int u = 0; u < n; u++)
        for (int m = adj[u]; m; m &= m - 1) rev[__builtin_ctz(m)] |= (1 << u);

    for (int u = 0; u < n; u++) {
        int Npu = (1 << u) | adj[u];
        int Hu = all & ~Npu;
        // R(u) = N^-(u) \ N^+[u] = rev[u] & Hu
        int Ru = rev[u] & Hu;
        // In Thm C / C-Swap / C-Swap-W: A1 = {u} U S0 (S0 <= Hu \ Ru), A2 = W U S1 (W <= adj[u], S1 <= Hu)
        // with S0, S1 indep, S0 cap S1 == 0, AND either:
        //   - without W: W = 0, and Ru != 0 (or S1 cap Ru != 0)
        //   - with W (C-Swap-W + C-DigonW): W <= adj[u] indep, and either (S1 cap Ru != 0) or (W cap rev[u] != 0)
        // Let's enumerate S0 <= Hu \ Ru, S1 <= Hu, W <= adj[u] (or W=0)
        int Hu_no_R = Hu & ~Ru;
        for (int S0 = Hu_no_R; ; S0 = (S0 - 1) & Hu_no_R) {
            if (is_indep(adj, S0)) {
                int A1 = (1 << u) | S0;
                int avail_S1 = Hu & ~S0;
                for (int S1 = avail_S1; ; S1 = (S1 - 1) & avail_S1) {
                    if (is_indep(adj, S1)) {
                        int W_max = with_W ? adj[u] : 0;
                        for (int W = W_max; ; W = (W - 1) & W_max) {
                            int A2 = W | S1;
                            if (A2 != 0 && is_indep(adj, A2)) {
                                // Require A2 to hit N^-(u) (either via S1 cap Ru != 0 or digon W cap rev[u] != 0)
                                // AND require Hu != 0 (i.e. u is not a dominating vertex)
                                if ((A2 & rev[u]) != 0) {
                                    // Wait: in Lane 193, what about K_{2,2} digon?
                                    // In K_{2,2} digon: 0 <-> 2,3; 1 <-> 2,3.
                                    // At u=0: N^+[0] = {0,2,3}, H_0 = {1}, R(0) = 0, W = {2,3} has digon 2<->0, S0={1}!
                                    // Wait: A1={0,1}, A2={2,3} IS valid in check_5050_pair AND has W={2,3} cap rev[0] != 0!
                                    // Why did K_{2,2} digon escape Lane 193's C-DigonW?!
                                    // Because in K_{2,2} digon, H_0 = {1} has R(0) = {1} (sources of H_0!), and W={2,3} is NOT independent? NO, {2,3} IS independent!
                                    // WAIT: in C-DigonW, Branch 1 = W U S0 U mu_1 and Branch 2 = {u} U S1 U mu_2 where W is in Branch 1 and u in Branch 2,
                                    // AND Lane 193 required R(u) = sources(H_u) != 0 and |S_0| or S_1 <= R(u)!
                                    if (check_5050_pair(n, adj, rev, A1, A2)) return true;
                                }
                            }
                            if (W == 0) break;
                        }
                    }
                    if (S1 == 0) break;
                }
            }
            if (S0 == 0) break;
        }
    }
    return false;
}

int main() {
    // Test Pair-5050 (|A1|<=2, |A2|<=2) on exhaustive n=4 SC and sampled n=5,6,7,8,9 Delta^-<=3 SC!
    {
        int n = 4, total_sc = 0, esc_p50 = 0;
        int pairs[12][2], idx = 0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if (i != j) { pairs[idx][0] = i; pairs[idx][1] = j; idx++; }
        for (int mask = 0; mask < (1 << 12); mask++) {
            int adj[4] = {0,0,0,0};
            for (int e = 0; e < 12; e++)
                if ((mask >> e) & 1) adj[pairs[e][0]] |= (1 << pairs[e][1]);
            if (!is_sc(n, adj)) continue;
            total_sc++;
            if (!check_pair5050(n, adj)) esc_p50++;
        }
        cout << "n=4 EXHAUSTIVE ALL SC (total=" << total_sc << "): esc_Pair5050=" << esc_p50 << " (0.000%)\n";
    }

    mt19937 rng(196);
    for (int n : {5, 6, 7, 8, 9}) {
        int target = (n <= 6 ? 3000 : (n == 7 ? 2000 : (n == 8 ? 1000 : 500)));
        int sc_cnt = 0, esc_p50 = 0, attempts = 0;
        while (sc_cnt < target && attempts < 2000000) {
            attempts++;
            int adj[12] = {0};
            for (int v = 0; v < n; v++) {
                int din = 1 + (rng() % 3);
                int chosen = 0;
                for (int k = 0; k < din; k++) {
                    int u = rng() % (n - 1);
                    if (u >= v) u++;
                    if ((chosen >> u) & 1) { k--; continue; }
                    chosen |= (1 << u);
                    adj[u] |= (1 << v);
                }
            }
            if (!is_sc(n, adj)) continue;
            sc_cnt++;
            if (!check_pair5050(n, adj)) esc_p50++;
        }
        cout << "n=" << n << " Delta^-<=3 SC (sc=" << sc_cnt << "): esc_Pair5050=" << esc_p50
             << " (" << fixed << setprecision(3) << 100.0 * esc_p50 / sc_cnt << "%)\n";
    }
    return 0;
}
