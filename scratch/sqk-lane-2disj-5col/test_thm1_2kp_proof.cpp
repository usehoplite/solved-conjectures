#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{};
    u32 in[32]{};
    void clear(int N) { n = N; for (int i = 0; i < 32; ++i) out[i] = in[i] = 0; }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 Nplus(u32 S) const {
        u32 r = 0;
        while (S) { int u = __builtin_ctz(S); S &= S - 1; r |= out[u]; }
        return r;
    }
    u32 Nplus_closed(u32 S) const { return S | Nplus(S); }
    bool is_indep(u32 S) const { return (S & Nplus(S)) == 0; }
    bool is_qk(u32 S) const {
        if (!is_indep(S)) return false;
        u32 d1 = Nplus_closed(S);
        u32 d2 = Nplus_closed(d1);
        return d2 == ((1u << n) - 1u);
    }
};

u32 find_out_kernel(const Digraph& D, u32 mask) {
    u32 res = 0xFFFFFFFFu;
    function<bool(u32, u32, u32)> dfs = [&](u32 undom, u32 avail, u32 cur) -> bool {
        if (undom == 0) { res = cur; return true; }
        int bv = -1, bd = 100;
        u32 t = undom;
        while (t) {
            int v = __builtin_ctz(t); t &= t - 1;
            u32 c = ((1u << v) | D.in[v]) & avail;
            int d = __builtin_popcount(c);
            if (d == 0) return false;
            if (d < bd) { bd = d; bv = v; if (d == 1) break; }
        }
        u32 c = ((1u << bv) | D.in[bv]) & avail;
        while (c) {
            int u = __builtin_ctz(c); c &= c - 1;
            if (dfs(undom & ~((1u << u) | D.out[u]), avail & ~((1u << u) | D.out[u] | D.in[u]), cur | (1u << u))) return true;
            avail &= ~(1u << u);
        }
        return false;
    };
    dfs(mask, mask, 0);
    return res;
}

bool is_okp(const Digraph& D, u32 mask) {
    for (u32 sub = mask; sub > 0; sub = (sub - 1) & mask)
        if (find_out_kernel(D, sub) == 0xFFFFFFFFu) return false;
    return true;
}

// Constructive algorithm from Theorem 1 (OKP Shift + Disjoint Pair-Covering)
bool construct_2kp_disj_pc(const Digraph& D, u32 A1, u32 A2, u32& Q1_out, u32& Q2_out) {
    u32 all = (1u << D.n) - 1u;
    // Step 1: OKP Shift
    u32 W1 = A2 & ~D.Nplus(A1);
    u32 tA1 = A1 | W1;
    u32 tA2 = A2 & ~W1;

    // Step 2: Q1 via Thm 2.3 on tA2
    u32 U = tA1 & ~D.Nplus(tA2);
    u32 KU = find_out_kernel(D, U);
    if (KU == 0xFFFFFFFFu) return false;
    u32 A2p = tA2 & ~D.Nplus(KU);
    u32 K2p = find_out_kernel(D, A2p);
    if (K2p == 0xFFFFFFFFu) return false;
    u32 Q1 = KU | K2p;

    // Step 3: Q2 disjoint from Q1
    u32 B1 = tA1 & ~KU;
    u32 Y = tA2 & ~D.Nplus(B1);
    u32 KY = find_out_kernel(D, Y);
    if (KY == 0xFFFFFFFFu) return false;
    u32 B1p = B1 & ~D.Nplus(KY);
    u32 KB1p = find_out_kernel(D, B1p);
    if (KB1p == 0xFFFFFFFFu) return false;
    u32 Q2 = KY | KB1p;

    Q1_out = Q1;
    Q2_out = Q2;
    if ((Q1 & Q2) != 0) return false;
    if (!D.is_qk(Q1) || !D.is_qk(Q2)) return false;
    if ((D.Nplus_closed(Q1) | D.Nplus_closed(Q2)) != all) return false;
    return true;
}

mt19937_64 rng(2026120499ULL);

int main() {
    uniform_real_distribution<double> U(0.0, 1.0);
    // 1. 2-acyclic (oriented & digons, n = 4..18)
    int tot_2a = 0, fail_2a = 0;
    for (int n : {4, 6, 8, 10, 12, 14, 16, 18}) {
        for (int t = 0; t < 3000; ++t) {
            int m = 1 + (rng() % (n - 1));
            bool dig = (t % 2 == 1);
            double p = (t % 3 == 0 ? 0.25 : (t % 3 == 1 ? 0.5 : 0.8));
            Digraph D; D.clear(n);
            for (int i = 0; i < m; ++i)
                for (int j = i + 1; j < m; ++j)
                    if (U(rng) < p) D.add_arc(i, j);
            for (int i = m; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (U(rng) < p) D.add_arc(i, j);
            for (int i = 0; i < m; ++i)
                for (int j = m; j < n; ++j) {
                    if (dig) {
                        if (U(rng) < p) D.add_arc(i, j);
                        if (U(rng) < p) D.add_arc(j, i);
                    } else if (U(rng) < p) {
                        if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
                }
            for (int v = 0; v < n; ++v) {
                if (D.in[v] == 0) {
                    int u = (v < m) ? (m + rng() % (n - m)) : (rng() % m);
                    if (!dig && D.has_arc(v, u)) D.rem_arc(v, u);
                    D.add_arc(u, v);
                }
            }
            if (!D.source_free()) continue;
            tot_2a++;
            u32 A1 = (1u << m) - 1u;
            u32 A2 = ((1u << n) - 1u) & ~A1;
            u32 q1, q2;
            if (!construct_2kp_disj_pc(D, A1, A2, q1, q2)) fail_2a++;
        }
    }
    cout << "[2-Acyclic] tested=" << tot_2a << " fails=" << fail_2a << "\n";

    // 2. 4-colorable (oriented & digons, n = 4..18)
    int tot_4c = 0, fail_4c = 0;
    for (int n : {4, 6, 8, 10, 12, 14, 16, 18}) {
        for (int t = 0; t < 3000; ++t) {
            bool dig = (t % 2 == 1);
            double p = (t % 3 == 0 ? 0.3 : (t % 3 == 1 ? 0.6 : 0.85));
            Digraph D; D.clear(n);
            vector<int> col(n);
            u32 A1 = 0, A2 = 0;
            for (int i = 0; i < n; ++i) {
                col[i] = i % 4;
                if (col[i] < 2) A1 |= (1u << i);
                else A2 |= (1u << i);
            }
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    if (col[i] == col[j]) continue;
                    if (dig) {
                        if (U(rng) < p) D.add_arc(i, j);
                        if (U(rng) < p) D.add_arc(j, i);
                    } else if (U(rng) < p) {
                        if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
                }
            for (int v = 0; v < n; ++v) {
                if (D.in[v] == 0) {
                    int u = (v + 1) % n;
                    if (!dig && D.has_arc(v, u)) D.rem_arc(v, u);
                    D.add_arc(u, v);
                }
            }
            if (!D.source_free()) continue;
            tot_4c++;
            u32 q1, q2;
            if (!construct_2kp_disj_pc(D, A1, A2, q1, q2)) fail_4c++;
        }
    }
    cout << "[4-Colorable] tested=" << tot_4c << " fails=" << fail_4c << "\n";

    // 3. General 2-KP (with digons, arbitrary OKP parts, n = 6..12)
    int tot_2kp = 0, fail_2kp = 0;
    for (int n : {6, 8, 10, 12}) {
        int m = n / 2;
        u32 A1 = (1u << m) - 1u;
        u32 A2 = ((1u << n) - 1u) & ~A1;
        for (int t = 0; t < 4000; ++t) {
            Digraph D; D.clear(n);
            for (int i = 0; i < m; ++i)
                for (int j = 0; j < m; ++j)
                    if (i != j && U(rng) < 0.45) D.add_arc(i, j);
            if (!is_okp(D, A1)) continue;
            for (int i = m; i < n; ++i)
                for (int j = m; j < n; ++j)
                    if (i != j && U(rng) < 0.45) D.add_arc(i, j);
            if (!is_okp(D, A2)) continue;
            for (int i = 0; i < m; ++i)
                for (int j = m; j < n; ++j) {
                    if (U(rng) < 0.5) D.add_arc(i, j);
                    if (U(rng) < 0.5) D.add_arc(j, i);
                }
            if (!D.source_free()) continue;
            tot_2kp++;
            u32 q1, q2;
            if (!construct_2kp_disj_pc(D, A1, A2, q1, q2)) fail_2kp++;
        }
    }
    cout << "[General 2-KP (digons)] tested=" << tot_2kp << " fails=" << fail_2kp << "\n";
    return 0;
}
