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
    bool sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }
    u32 Nplus(u32 S) const {
        u32 r = 0;
        while (S) { int u = __builtin_ctz(S); S &= S - 1; r |= out[u]; }
        return r;
    }
    u32 Nplus_closed(u32 S) const { return S | Nplus(S); }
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

bool has_partner(const Digraph& D, u32 Q1, bool require_cover) {
    u32 all = (1u << D.n) - 1u;
    u32 need_cov = require_cover ? (all & ~D.Nplus_closed(Q1)) : 0;
    u32 in2[32];
    for (int v = 0; v < D.n; ++v) {
        u32 m = (1u << v) | D.in[v];
        u32 t = D.in[v];
        while (t) { int u = __builtin_ctz(t); t &= t - 1; m |= D.in[u]; }
        in2[v] = m;
    }
    function<bool(u32, u32, u32, u32)> dfs = [&](u32 cur, u32 forb, u32 dom1, u32 dom2) -> bool {
        if (dom2 == all && (need_cov & ~dom1) == 0) return true;
        u32 uncov = need_cov & ~dom1;
        if (uncov) {
            int bd = 100; u32 best_c = 0;
            u32 t = uncov;
            while (t) {
                int v = __builtin_ctz(t); t &= t - 1;
                u32 c = ((1u << v) | D.in[v]) & ~forb;
                int d = __builtin_popcount(c);
                if (d == 0) return false;
                if (d < bd) { bd = d; best_c = c; if (d == 1) break; }
            }
            u32 c = best_c;
            while (c) {
                int u = __builtin_ctz(c); c &= c - 1;
                u32 nf = forb | (1u << u) | D.out[u] | D.in[u];
                u32 nd1 = dom1 | (1u << u) | D.out[u];
                u32 nd2 = dom2 | nd1;
                u32 add = nd1 & ~dom1;
                while (add) { int x = __builtin_ctz(add); add &= add - 1; nd2 |= D.out[x]; }
                if (dfs(cur | (1u << u), nf, nd1, nd2)) return true;
                forb |= (1u << u);
            }
            return false;
        }
        u32 undom = all & ~dom2;
        int bd = 100; u32 best_c = 0;
        u32 t = undom;
        while (t) {
            int v = __builtin_ctz(t); t &= t - 1;
            u32 c = in2[v] & ~forb;
            int d = __builtin_popcount(c);
            if (d == 0) return false;
            if (d < bd) { bd = d; best_c = c; if (d == 1) break; }
        }
        u32 c = best_c;
        while (c) {
            int u = __builtin_ctz(c); c &= c - 1;
            u32 nf = forb | (1u << u) | D.out[u] | D.in[u];
            u32 nd1 = dom1 | (1u << u) | D.out[u];
            u32 nd2 = dom2 | nd1;
            u32 add = nd1 & ~dom1;
            while (add) { int x = __builtin_ctz(add); add &= add - 1; nd2 |= D.out[x]; }
            if (dfs(cur | (1u << u), nf, nd1, nd2)) return true;
            forb |= (1u << u);
        }
        return false;
    };
    return dfs(0, Q1, 0, 0);
}

mt19937_64 rng(3141592653ULL);

Digraph gen_2acyc_sfsf(int n, int m, double p_in, double p_cross, bool digons) {
    Digraph D; D.clear(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if (U(rng) < p_in) D.add_arc(i, j);
    for (int i = m; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (U(rng) < p_in) D.add_arc(i, j);
    for (int i = 0; i < m; ++i)
        for (int j = m; j < n; ++j) {
            if (digons) {
                if (U(rng) < p_cross) D.add_arc(i, j);
                if (U(rng) < p_cross) D.add_arc(j, i);
            } else if (U(rng) < p_cross) {
                if (rng() & 1) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
    for (int v = 0; v < n; ++v) {
        if (D.in[v] == 0) {
            int u = (v < m) ? (m + rng() % (n - m)) : (rng() % m);
            if (!digons && D.has_arc(v, u)) D.rem_arc(v, u);
            D.add_arc(u, v);
        }
        if (D.out[v] == 0) {
            int u = (v < m) ? (m + rng() % (n - m)) : (rng() % m);
            if (!digons && D.has_arc(u, v)) D.rem_arc(u, v);
            D.add_arc(v, u);
        }
    }
    return D;
}

int main() {
    int tot = 0, fail_disj = 0, fail_cov = 0;
    for (int n : {6, 8, 10, 12, 14, 16}) {
        int m = n / 2;
        u32 A1 = (1u << m) - 1u;
        u32 all = (1u << n) - 1u;
        for (int t = 0; t < 4000; ++t) {
            double p = (t % 3 == 0) ? 0.3 : ((t % 3 == 1) ? 0.5 : 0.7);
            Digraph D = gen_2acyc_sfsf(n, m, p, p, (t % 2 == 1));
            if (!D.source_free() || !D.sink_free()) continue;
            tot++;
            u32 W = all & ~D.Nplus_closed(A1);
            u32 KW = find_out_kernel(D, W);
            u32 Kp = find_out_kernel(D, A1 & ~D.Nplus(KW));
            u32 Q1 = KW | Kp;
            bool d1 = has_partner(D, Q1, false);
            bool c1 = has_partner(D, Q1, true);
            if (!d1) {
                fail_disj++;
                if (fail_disj <= 2) {
                    cout << "SINK-FREE Thm2.3(A1) NO disj partner! n=" << n << " Q1=" << Q1 << " arcs=[";
                    bool f = true;
                    for (int u = 0; u < n; ++u)
                        for (int v = 0; v < n; ++v)
                            if (D.has_arc(u, v)) { if (!f) cout << ","; f = false; cout << "(" << u << "," << v << ")"; }
                    cout << "]\n";
                }
            }
            if (!c1) {
                fail_cov++;
                if (fail_cov <= 2) {
                    cout << "SINK-FREE Thm2.3(A1) NO cov partner! n=" << n << " Q1=" << Q1 << " arcs=[";
                    bool f = true;
                    for (int u = 0; u < n; ++u)
                        for (int v = 0; v < n; ++v)
                            if (D.has_arc(u, v)) { if (!f) cout << ","; f = false; cout << "(" << u << "," << v << ")"; }
                    cout << "]\n";
                }
            }
        }
    }
    cout << "Sink-free 2-acyclic tot=" << tot << " fail_disj=" << fail_disj << " fail_cov=" << fail_cov << "\n";
    return 0;
}
