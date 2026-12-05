#include <bits/stdc++.h>
using namespace std;

static inline int popc(int x) { return __builtin_popcount(x); }

bool is_sc(int n, const int* adj) {
    int all = (1 << n) - 1;
    int vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; int nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) return false;
    int rev[16] = {0};
    for (int u = 0; u < n; u++) {
        int m = adj[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; rev[v] |= (1 << u); }
    }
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

// Check General 50/50 Two-Branch Pushforward (with option require_nonempty_H to separate Strong P from strict inductive reduction)
bool check_5050_pair(int n, const int* adj, const int* rev, int A1, int A2, bool allow_both_empty) {
    if (A1 == 0 || A2 == 0 || (A1 & A2)) return false;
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
    if (!allow_both_empty && c1 == 0 && c2 == 0) return false;
    return true;
}

bool check_strong_p(int n, const int* adj) {
    int all = (1 << n) - 1;
    vector<int> qks;
    for (int m = 1; m <= all; m++)
        if (is_indep(adj, m) && reach2_in(adj, m, all) == all) qks.push_back(m);
    for (size_t i = 0; i < qks.size(); i++) {
        int np1 = qks[i] | nplus_in(adj, qks[i], all);
        for (size_t j = i + 1; j < qks.size(); j++) {
            if (qks[i] & qks[j]) continue;
            int np2 = qks[j] | nplus_in(adj, qks[j], all);
            if ((np1 | np2) == all) return true;
        }
    }
    return false;
}

bool check_gen5050(int n, const int* adj, bool allow_both_empty = true) {
    int all = (1 << n) - 1;
    int rev[16] = {0};
    for (int u = 0; u < n; u++)
        for (int m = adj[u]; m; m &= m - 1) rev[__builtin_ctz(m)] |= (1 << u);
    vector<int> indeps;
    for (int m = 1; m <= all; m++)
        if (is_indep(adj, m)) indeps.push_back(m);
    for (size_t i = 0; i < indeps.size(); i++)
        for (size_t j = i + 1; j < indeps.size(); j++)
            if ((indeps[i] & indeps[j]) == 0 && check_5050_pair(n, adj, rev, indeps[i], indeps[j], allow_both_empty))
                return true;
    return false;
}

// Check exact Lane 193 Thm C + C-Swap-W + C-DigonW:
// At vertex u: H_u = V \ N^+[u], R(u) = sources of H_u?
// Wait: let's check BOTH interpretations of R(u) in Lane 188 Thm C:
// In Lane 188 Thm C: "Source-Absorbed R(u) closure":
//   H_u = D - N^+[u], and R(u) = sources of H_u = {x in H_u : N^-(x) cap H_u == empty}!
//   WAIT A SECOND! In my earlier comment I wondered if R(u) was sources(H_u) or N^-(u) cap H_u!
//   Let's check BOTH!
//   If R(u) = sources(H_u):
//     - In Thm C: Branch 1 = {u} U S_0 U mu'_1, Branch 2 = S_1 U mu'_2 where S_0, S_1 partition R(u) (or S_0 U S_1 = R(u)),
//       and H_1 = H_u - N^+[S_0] is source-free? Wait: if S_0 <= R(u) and R(u) = sources(H_u), then S_1 <= R(u) \ S_0 IS still sources of H_u - N^+[S_0] UNLESS S_0 beats S_1 (impossible since R(u) has no in-neighbors in H_u!)!
//     - Whereas in C-Swap: "R(u) <= N^+_{H_u}(S_0), R(u) cap S_1 != empty, and S_0 <= reach_2(S_1)"!
//       If R(u) = sources(H_u), can R(u) <= N^+_{H_u}(S_0)? NO! Because sources of H_u have NO in-neighbors in H_u!
//       EXCEPT if R(u) = N^-(u) cap H_u! Wait: what if R(u) = sources(H_u) AND H_u = D - N[u] (not D - N^+[u])?!
//       YES!! Let's check! In Lane 184/188:
//       H_u = D - N^+[u] has vertices in N^-(u) \ N^+(u) (call them I_u = N^-(u) \ N^+(u))!
//       When you remove N[u] = N^+[u] U N^-(u) to make {u} U Q_1 independent, the residual is H_u - N^-(u) = D - N[u]!
//       Let's test C_4 (0->1->2->3->0), C_5(1,2), K_{2,2} digon, and P_7 on Gen-5050!

int main() {
    // Test specific benchmark digraphs on Gen-5050 and Strong-P:
    auto test_one = [&](const string& name, int n, vector<int> adj) {
        bool sp = check_strong_p(n, adj.data());
        bool g50 = check_gen5050(n, adj.data(), true);
        bool g50_strict = check_gen5050(n, adj.data(), false);
        cout << name << " (n=" << n << "): StrongP=" << sp
             << ", Gen5050=" << g50 << ", Gen5050(nonempty H)=" << g50_strict << "\n";
    };
    // C_4: 0->1->2->3->0
    test_one("C_4", 4, {1<<1, 1<<2, 1<<3, 1<<0});
    // C_5(1,2): i -> i+1, i+2 mod 5
    {
        vector<int> a(5, 0);
        for (int i = 0; i < 5; i++) a[i] = (1 << ((i+1)%5)) | (1 << ((i+2)%5));
        test_one("C_5(1,2)", 5, a);
    }
    // K_{2,2} digon: {0,1} <-> {2,3}
    test_one("K_{2,2} digon", 4, {(1<<2)|(1<<3), (1<<2)|(1<<3), (1<<0)|(1<<1), (1<<0)|(1<<1)});
    // P_7: Paley 7 (i -> i+1, i+2, i+4 mod 7)
    {
        vector<int> a(7, 0);
        for (int i = 0; i < 7; i++) a[i] = (1<<((i+1)%7)) | (1<<((i+2)%7)) | (1<<((i+4)%7));
        test_one("P_7 (Paley 7)", 7, a);
    }
    // C_7(1,2): i -> i+1, i+2 mod 7
    {
        vector<int> a(7, 0);
        for (int i = 0; i < 7; i++) a[i] = (1<<((i+1)%7)) | (1<<((i+2)%7));
        test_one("C_7(1,2)", 7, a);
    }

    // Now test n=8, 9, 10 Delta^- <= 3 SC digraphs on Gen-5050 AND Strong-P!
    mt19937 rng(2026);
    for (int n : {6, 7, 8, 9}) {
        int target = (n <= 7 ? 2000 : (n == 8 ? 1000 : 400));
        int sc_cnt = 0, esc_g50 = 0, esc_sp = 0, esc_g50_strict = 0;
        int attempts = 0;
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
            bool g50 = check_gen5050(n, adj, true);
            bool sp = check_strong_p(n, adj);
            if (!g50) esc_g50++;
            if (!sp) esc_sp++;
            if (!check_gen5050(n, adj, false)) esc_g50_strict++;
        }
        cout << "n=" << n << " Delta^-<=3 SC (sc=" << sc_cnt << "): "
             << "esc_Gen5050=" << esc_g50 << " (" << fixed << setprecision(3) << 100.0*esc_g50/sc_cnt << "%), "
             << "esc_StrongP=" << esc_sp << " (" << 100.0*esc_sp/sc_cnt << "%), "
             << "esc_Gen5050_nonemptyH=" << esc_g50_strict << " (" << 100.0*esc_g50_strict/sc_cnt << "%)\n";
    }
    return 0;
}
