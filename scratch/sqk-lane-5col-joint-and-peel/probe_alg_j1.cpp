#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{}, in[32]{};
    int col[32]{};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = 0; }
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 Np(u32 S) const {
        u32 res = 0, x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; res |= out[v]; }
        return res;
    }
    u32 Nm(u32 S) const {
        u32 res = 0, x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; res |= in[v]; }
        return res;
    }
    u32 Np_closed(u32 S) const { return S | Np(S); }
    u32 Npp_closed(u32 S) const { return Np_closed(Np_closed(S)); }
    bool is_indep(u32 S) const {
        u32 x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; if (out[v] & S) return false; }
        return true;
    }
    bool is_qk(u32 S) const {
        u32 all = (1u << n) - 1u;
        return is_indep(S) && (Npp_closed(S) == all);
    }
};

u32 find_ok(const Digraph& D, u32 S) {
    if (S == 0) return 0;
    u32 adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & S;
    u32 ans = 0;
    bool found = false;
    function<void(int, u32, u32)> dfs = [&](int idx, u32 cur, u32 avail) {
        if (found) return;
        if ((D.Np_closed(cur) & S) == S) { ans = cur; found = true; return; }
        u32 rem = avail & (~((1u << idx) - 1u));
        while (rem && !found) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(v + 1, cur | (1u << v), avail & ~adj[v] & ~(1u << v));
        }
    };
    dfs(0, 0, S);
    assert(found);
    return ans;
}

pair<u32, u32> lane104_2okp(const Digraph& D, u32 A1, u32 A2) {
    u32 H = A1 | A2;
    if (H == 0) return {0, 0};
    u32 X = A2 & ~D.Np(A1);
    u32 tA1 = A1 | X, tA2 = A2 & ~X;
    u32 U = tA1 & ~D.Np(tA2);
    u32 KU = find_ok(D, U);
    u32 Wp = tA2 & ~D.Np(KU);
    u32 KW = find_ok(D, Wp);
    u32 Q1 = KU | KW;
    u32 B1 = tA1 & ~KU, Y = tA2 & ~KW;
    u32 Y0 = Y & ~D.Np(B1);
    u32 KY0 = find_ok(D, Y0);
    u32 B1p = B1 & ~D.Np(KY0);
    u32 KB1p = find_ok(D, B1p);
    return {Q1, KY0 | KB1p};
}

// Lane 109 Q1* on a subdigraph Vsub = A1 u A2 u I
u32 lane109_Q1_sub(const Digraph& D, u32 A1, u32 A2, u32 I) {
    u32 X = A2 & ~D.Np(A1);
    u32 tA1 = A1 | X, tA2 = A2 & ~X;
    u32 U = tA1 & ~D.Np(tA2);
    u32 R1 = 0, x = I;
    while (x) {
        int r = __builtin_ctz(x); x &= x - 1;
        if ((D.in[r] & (U | tA2)) == 0) R1 |= (1u << r);
    }
    u32 KU = find_ok(D, U & ~D.Np(R1));
    u32 Wp = tA2 & ~(D.Np(R1) | D.Np(KU));
    u32 KW = find_ok(D, Wp);
    return R1 | KU | KW;
}

// Algorithm J1 on (A1, A2, I):
// Use R_seed = I (or I_S), build Q1 = (R_seed \ N+(K0 u P1)) u K0 u P1
// Then build Q2 = lane109_Q1_sub on (A1 \ Q1, A2 \ Q1, I \ Q1)
// Check both Q1_a (using P1) and Q1_b (using P2), and both (A1,A2) orders for Q2
pair<bool, bool> test_J1_choice(const Digraph& D, u32 A1, u32 A2, u32 I, bool use_full_I) {
    u32 all = (1u << D.n) - 1u;
    u32 H = A1 | A2;
    u32 SI = 0, x = H;
    while (x) { int v = __builtin_ctz(x); x &= x - 1; if ((D.in[v] & H) == 0) SI |= (1u << v); }
    u32 R_seed = use_full_I ? I : (D.Nm(SI) & I);
    if (R_seed == 0) R_seed = I;

    u32 Dp = all & ~D.Np_closed(R_seed);
    // Note: if R_seed != I, Dp might still contain I \ R_seed!
    // If use_full_I=true, Dp <= A1 u A2 is 2-OKP!
    u32 rem = Dp & H; // if use_full_I, Dp <= H
    u32 K0 = 0;
    while (true) {
        u32 srcs = 0, y = rem;
        while (y) { int v = __builtin_ctz(y); y &= y - 1; if ((D.in[v] & rem) == 0) srcs |= (1u << v); }
        if (srcs == 0) break;
        K0 |= srcs;
        rem &= ~(srcs | (D.Np(srcs) & rem));
    }
    auto [P1, P2] = lane104_2okp(D, A1 & rem, A2 & rem);
    u32 Q1s[2] = {
        (I & ~D.Np(K0 | P1)) | K0 | P1,
        (I & ~D.Np(K0 | P2)) | K0 | P2
    };
    bool ok_disj = false, ok_cov = false;
    for (int i = 0; i < 2; ++i) {
        u32 Q1 = Q1s[i];
        assert(D.is_qk(Q1));
        u32 Q2a = lane109_Q1_sub(D, A1 & ~Q1, A2 & ~Q1, I & ~Q1);
        u32 Q2b = lane109_Q1_sub(D, A2 & ~Q1, A1 & ~Q1, I & ~Q1);
        for (u32 Q2 : {Q2a, Q2b}) {
            if ((Q1 & Q2) == 0 && D.is_qk(Q2)) {
                ok_disj = true;
                if ((D.Np_closed(Q1) | D.Np_closed(Q2)) == all) ok_cov = true;
            }
        }
    }
    return {ok_disj, ok_cov};
}

int main() {
    mt19937_64 rng(555);
    int total = 0, single_disj_fail = 0, single_cov_fail = 0;
    int all15_disj_fail = 0, all15_cov_fail = 0;
    for (int n = 6; n <= 12; ++n) {
        for (int t = 0; t < 2000; ++t) {
            bool dig = (t % 2 == 1);
            Digraph D;
            while (true) {
                D.clear(n);
                for (int i = 0; i < n; ++i) D.col[i] = (i < 5) ? i : (int)(rng() % 5);
                double p = dig ? 0.25 : 0.45;
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (D.col[u] == D.col[v]) continue;
                        if (dig) {
                            if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(u, v);
                            if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(v, u);
                        } else if (uniform_real_distribution<double>(0,1)(rng) < p) {
                            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                        }
                    }
                if (D.source_free()) break;
            }
            total++;
            u32 C[5]{};
            for (int i = 0; i < n; ++i) C[D.col[i]] |= (1u << i);
            const int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
            bool any_d = false, any_c = false;
            for (int c = 0; c < 5; ++c) {
                int o[4], idx = 0;
                for (int k = 0; k < 5; ++k) if (k != c) o[idx++] = k;
                for (int p = 0; p < 3; ++p) {
                    auto [d, cv] = test_J1_choice(D, C[o[pairs[p][0]]] | C[o[pairs[p][1]]],
                                                  C[o[pairs[p][2]]] | C[o[pairs[p][3]]], C[c], true);
                    if (c == 4 && p == 0) {
                        if (!d) single_disj_fail++;
                        if (!cv) single_cov_fail++;
                    }
                    if (d) any_d = true;
                    if (cv) any_c = true;
                }
            }
            if (!any_d) all15_disj_fail++;
            if (!any_c) all15_cov_fail++;
        }
    }
    cout << "Algorithm J1 over " << total << " random 5-col digraphs (n=6..12, ori & digons):\n";
    cout << "  Single choice (C4): disj_fail=" << single_disj_fail << ", cov_fail=" << single_cov_fail << "\n";
    cout << "  Best of 15 choices: disj_fail=" << all15_disj_fail << ", cov_fail=" << all15_cov_fail << "\n";
    return 0;
}
