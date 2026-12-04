#include <bits/stdc++.h>
using namespace std;

struct FastDigraph {
    int n;
    uint32_t out[32], in[32];
    FastDigraph(int n=0) : n(n) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; i++) if (out[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1u);
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == all;
    }
};

struct EvalRes {
    int delta, delta_plus;
    int szI, szNp, szS, szT, szSafe;
};

inline EvalRes eval_mask(const FastDigraph& D, uint32_t I) {
    int n = D.n;
    uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1u);
    uint32_t Np = 0, tmp = I;
    while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; Np |= D.out[u]; }
    Np &= ~I;
    uint32_t R = all & ~(I | Np);
    uint32_t S0 = 0, Sp = 0;
    tmp = R;
    while (tmp) {
        int v = __builtin_ctz(tmp); tmp &= tmp - 1;
        if ((D.in[v] & R) == 0) {
            if (D.out[v] & R) Sp |= (1u << v);
            else S0 |= (1u << v);
        }
    }
    uint32_t S = S0 | Sp, T = 0;
    tmp = Sp;
    while (tmp) { int s = __builtin_ctz(tmp); tmp &= tmp - 1; T |= (D.out[s] & R); }
    T &= ~S;
    uint32_t Yp = R & ~(S | T);

    auto fp = [&](bool incSp) {
        uint32_t A = S0;
        while (A) {
            uint32_t evictors = Yp | Sp | (S0 & ~A);
            uint32_t Isafe = 0, t = I;
            while (t) {
                int u = __builtin_ctz(t); t &= t - 1;
                if ((D.in[u] & evictors) == 0) Isafe |= (1u << u);
            }
            uint32_t dom1 = 0;
            t = Isafe;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; dom1 |= D.out[u]; }
            if (incSp) {
                t = Sp;
                while (t) { int s = __builtin_ctz(t); t &= t - 1; dom1 |= D.out[s]; }
            }
            uint32_t newA = 0;
            t = A;
            while (t) {
                int s = __builtin_ctz(t); t &= t - 1;
                if (D.in[s] & dom1) newA |= (1u << s);
            }
            if (newA == A) break;
            A = newA;
        }
        return __builtin_popcount(A);
    };
    int safe = fp(false), safe_p = fp(true);
    int szI = __builtin_popcount(I), szNp = __builtin_popcount(Np);
    int szS = __builtin_popcount(S), szT = __builtin_popcount(T);
    return {szI - szNp + szS - szT - 2 * safe,
            szI - szNp + szS - szT - 2 * safe_p,
            szI, szNp, szS, szT, safe};
}

// Exact ALL-IS evaluation for n <= 25 (with optional early exit if we only care about > thr)
void dfs_all_is(const FastDigraph& D, uint32_t cur, uint32_t allowed,
                int& min_d, int& min_dp, uint32_t& best_I, int& min_maxis,
                int& best_surp, int& min_d_surp, int& min_d_max_surp) {
    if (cur) {
        auto r = eval_mask(D, cur);
        if (r.delta < min_d) { min_d = r.delta; best_I = cur; }
        if (r.delta_plus < min_dp) min_dp = r.delta_plus;
        uint32_t all = (1u << D.n) - 1u;
        uint32_t blocked = cur, t = cur;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; blocked |= D.out[u] | D.in[u]; }
        bool is_max = (blocked == all);
        if (is_max && r.delta < min_maxis) min_maxis = r.delta;
        int surp = r.szNp - r.szI;
        if (surp > best_surp) {
            best_surp = surp;
            min_d_surp = r.delta;
            min_d_max_surp = is_max ? r.delta : (int)1e9;
        } else if (surp == best_surp) {
            min_d_surp = min(min_d_surp, r.delta);
            if (is_max) min_d_max_surp = min(min_d_max_surp, r.delta);
        }
    }
    uint32_t m = allowed;
    while (m) {
        int v = __builtin_ctz(m); m &= m - 1;
        dfs_all_is(D, cur | (1u << v), m & ~(D.out[v] | D.in[v]),
                   min_d, min_dp, best_I, min_maxis, best_surp, min_d_surp, min_d_max_surp);
    }
}

// Test P_7 + 2 leaves/v (n=21) with various sink-free leaf-routing maps!
void test_p7_leaf_routings() {
    cout << "=== Test 1: P_7 + 2 leaves/v (n=21, thr=0) with sink-free leaf routings ===\n";
    int p = 7, m = 2, n = 21;
    int qr[7] = {0, 1, 1, 0, 1, 0, 0};
    mt19937_64 rng(42);
    int best_min_d = -100, best_min_maxis = -100, best_min_surp = -100;
    int ce_all = 0, ce_maxis = 0, ce_surp = 0;

    for (int trial = 0; trial < 200; trial++) {
        FastDigraph D(n);
        for (int i = 0; i < p; i++)
            for (int j = 0; j < p; j++)
                if (i != j && qr[(j - i + p) % p]) D.add_arc(i, j);
        for (int i = 0; i < p; i++) {
            for (int k = 0; k < m; k++) {
                int z = p + i * m + k;
                D.add_arc(i, z);
                int target;
                if (trial == 0) target = 0; // all to hub 0
                else if (trial == 1) target = (i == 0 ? 1 : 0); // all to 0 except 0's leaves to 1
                else if (trial == 2) target = (k == 0 ? (i + 1) % p : (i + 2) % p);
                else if (trial == 3) target = (i + 3) % p;
                else if (trial < 100) {
                    // random hub target != i (oriented)
                    do { target = rng() % p; } while (target == i);
                } else {
                    // random target anywhere != i (could be another leaf!)
                    do { target = rng() % n; } while (target == i || target == z);
                }
                D.add_arc(z, target);
            }
        }
        if (!D.is_source_free() || !D.is_sink_free()) continue;
        int md = 1e9, mdp = 1e9, mmax = 1e9, bsurp = -1e9, mdsurp = 1e9, mdmsurp = 1e9;
        uint32_t best_I = 0;
        dfs_all_is(D, 0, (1u << n) - 1u, md, mdp, best_I, mmax, bsurp, mdsurp, mdmsurp);
        best_min_d = max(best_min_d, md);
        best_min_maxis = max(best_min_maxis, mmax);
        best_min_surp = max(best_min_surp, mdsurp);
        if (md > 0) ce_all++;
        if (mmax > 0) ce_maxis++;
        if (mdsurp > 0) {
            ce_surp++;
            if (ce_surp <= 3) {
                cout << "  [Seed1 CE on P_7+2leaves trial " << trial << "] min_all=" << md
                     << " min_maxis=" << mmax << " best_surp=" << bsurp
                     << " min_d_at_surp=" << mdsurp << " sc=" << D.is_sc() << "\n";
            }
        }
    }
    cout << "  P_7+2leaves (200 routings): best_min_all=" << best_min_d << " (CE=" << ce_all << ")"
         << " | best_min_maxis=" << best_min_maxis << " (CE=" << ce_maxis << ")"
         << " | best_min_surp=" << best_min_surp << " (CE=" << ce_surp << ")\n";
}

// Test C_3[K_2<->] + (2,2,2,2,2,1) leaves (n=17, thr=0) with sink-free routings!
// Remember this was the SMALLEST digon sink-bearing CE!
void test_c3k2_leaf_routings() {
    cout << "\n=== Test 2: C_3[K_2<->] + (2^5, 1) leaves (n=17, thr=0) with sink-free routings ===\n";
    int n = 17;
    int lcnt[6] = {2, 2, 2, 2, 2, 1};
    mt19937_64 rng(123);
    int best_md = -100, best_mmax = -100, best_msurp = -100;
    int ce_all = 0, ce_maxis = 0, ce_surp = 0;

    for (int trial = 0; trial < 500; trial++) {
        FastDigraph D(n);
        for (int b = 0; b < 3; b++) {
            int u = 2 * b, v = 2 * b + 1;
            D.add_arc(u, v); D.add_arc(v, u);
            int nb = (b + 1) % 3;
            int nu = 2 * nb, nv = 2 * nb + 1;
            D.add_arc(u, nu); D.add_arc(u, nv);
            D.add_arc(v, nu); D.add_arc(v, nv);
        }
        int cur = 6;
        for (int h = 0; h < 6; h++) {
            for (int k = 0; k < lcnt[h]; k++) {
                int z = cur++;
                D.add_arc(h, z);
                int target;
                if (trial == 0) target = h; // digon back to parent
                else if (trial == 1) target = 0; // all to hub 0
                else if (trial == 2) target = (h == 0 ? 1 : 0);
                else if (trial < 250) target = rng() % 6; // random hub (digons allowed)
                else { do { target = rng() % n; } while (target == z); }
                D.add_arc(z, target);
            }
        }
        int md = 1e9, mdp = 1e9, mmax = 1e9, bsurp = -1e9, mdsurp = 1e9, mdmsurp = 1e9;
        uint32_t best_I = 0;
        dfs_all_is(D, 0, (1u << n) - 1u, md, mdp, best_I, mmax, bsurp, mdsurp, mdmsurp);
        best_md = max(best_md, md);
        best_mmax = max(best_mmax, mmax);
        best_msurp = max(best_msurp, mdsurp);
        if (md > 0) {
            ce_all++;
            cout << "  *** ALL-IS CE FOUND ON C3[K2]+leaves trial " << trial << " md=" << md << " mdp=" << mdp << " ***\n";
        }
        if (mmax > 0) ce_maxis++;
        if (mdsurp > 0) ce_surp++;
    }
    cout << "  C3[K2]+(2^5,1) (500 routings): best_min_all=" << best_md << " (CE=" << ce_all << ")"
         << " | best_min_maxis=" << best_mmax << " (CE=" << ce_maxis << ")"
         << " | best_min_surp=" << best_msurp << " (CE=" << ce_surp << ")\n";
}

// Test 3: P_7 + 2 leaves/v + C_3 drain (n=24) or K_2<-> drain (n=23, ODD, thr=0!)
// Wait: in n=23 with K_2<-> drain {d0 <-> d1}:
// All 14 leaves of P_7 point to d0, d1 -> h0 (hub 0).
// Wait: what if d0 also has 2 leaves pointing to d1? (n=25, ODD!)
void test_drain_gadgets() {
    cout << "\n=== Test 3: P_7 + 2 leaves/v + Sink-Free Drain Gadgets ===\n";
    int qr[7] = {0, 1, 1, 0, 1, 0, 0};
    // Variant A: P_7 (0..6) + 14 leaves (7..20) -> d0 (21) <-> d1 (22) -> 0. (n=23, odd, thr=0)
    {
        int n = 23;
        FastDigraph D(n);
        for (int i = 0; i < 7; i++)
            for (int j = 0; j < 7; j++)
                if (i != j && qr[(j - i + 7) % 7]) D.add_arc(i, j);
        for (int i = 0; i < 7; i++) {
            for (int k = 0; k < 2; k++) {
                int z = 7 + 2 * i + k;
                D.add_arc(i, z);
                D.add_arc(z, 21);
            }
        }
        D.add_arc(21, 22); D.add_arc(22, 21); D.add_arc(22, 0);
        int md = 1e9, mdp = 1e9, mmax = 1e9, bsurp = -1e9, mdsurp = 1e9, mdmsurp = 1e9;
        uint32_t best_I = 0;
        dfs_all_is(D, 0, (1u << n) - 1u, md, mdp, best_I, mmax, bsurp, mdsurp, mdmsurp);
        cout << "  Variant A (P_7+14 leaves -> K2<->, n=23, thr=0, sc=" << D.is_sc()
             << "): min_all=" << md << " min_all+=" << mdp << " best_I_pop=" << __builtin_popcount(best_I)
             << " min_maxis=" << mmax << " min_d_surp=" << mdsurp << "\n";
    }
    // Variant B: P_7 (0..6) + 14 leaves (7..20) -> d0 (21) -> d1 (22) -> d2 (23) -> d0, d2 -> 0 (n=24, oriented)
    {
        int n = 24;
        FastDigraph D(n);
        for (int i = 0; i < 7; i++)
            for (int j = 0; j < 7; j++)
                if (i != j && qr[(j - i + 7) % 7]) D.add_arc(i, j);
        for (int i = 0; i < 7; i++) {
            for (int k = 0; k < 2; k++) {
                int z = 7 + 2 * i + k;
                D.add_arc(i, z);
                D.add_arc(z, 21);
            }
        }
        D.add_arc(21, 22); D.add_arc(22, 23); D.add_arc(23, 21); D.add_arc(23, 0);
        int md = 1e9, mdp = 1e9, mmax = 1e9, bsurp = -1e9, mdsurp = 1e9, mdmsurp = 1e9;
        uint32_t best_I = 0;
        dfs_all_is(D, 0, (1u << n) - 1u, md, mdp, best_I, mmax, bsurp, mdsurp, mdmsurp);
        cout << "  Variant B (P_7+14 leaves -> C3, n=24, thr=1, sc=" << D.is_sc()
             << "): min_all=" << md << " min_all+=" << mdp << " best_I_pop=" << __builtin_popcount(best_I)
             << " min_maxis=" << mmax << " min_d_surp=" << mdsurp << "\n";
    }
    // Variant C: C_3[K_2<->] + (2^5, 1) leaves -> K_2<-> drain (n=19, ODD, thr=0!)
    {
        int n = 19;
        FastDigraph D(n);
        for (int b = 0; b < 3; b++) {
            int u = 2 * b, v = 2 * b + 1;
            D.add_arc(u, v); D.add_arc(v, u);
            int nb = (b + 1) % 3;
            D.add_arc(u, 2*nb); D.add_arc(u, 2*nb+1);
            D.add_arc(v, 2*nb); D.add_arc(v, 2*nb+1);
        }
        int lcnt[6] = {2, 2, 2, 2, 2, 1}, cur = 6;
        for (int h = 0; h < 6; h++)
            for (int k = 0; k < lcnt[h]; k++) {
                int z = cur++;
                D.add_arc(h, z);
                D.add_arc(z, 17);
            }
        D.add_arc(17, 18); D.add_arc(18, 17); D.add_arc(18, 0);
        int md = 1e9, mdp = 1e9, mmax = 1e9, bsurp = -1e9, mdsurp = 1e9, mdmsurp = 1e9;
        uint32_t best_I = 0;
        dfs_all_is(D, 0, (1u << n) - 1u, md, mdp, best_I, mmax, bsurp, mdsurp, mdmsurp);
        cout << "  Variant C (C3[K2]+11 leaves -> K2<->, n=19, thr=0, sc=" << D.is_sc()
             << "): min_all=" << md << " min_all+=" << mdp << " best_I=" << best_I
             << " min_maxis=" << mmax << " min_d_surp=" << mdsurp << "\n";
    }
}

int main() {
    test_p7_leaf_routings();
    test_c3k2_leaf_routings();
    test_drain_gadgets();
    return 0;
}
