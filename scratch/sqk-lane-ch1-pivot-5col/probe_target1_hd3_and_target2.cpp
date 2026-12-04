#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir;
    vector<int> col;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0), col(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
        undir[u] |= (1ULL << v);
        undir[v] |= (1ULL << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (inn[i] == 0) return false;
        return true;
    }
};

// Compute Hd3 deficiency AND return a Hall-violating subset A subseteq Q (if def > 0)
// via Konig's theorem / alternating tree from unmatched Q-vertices!
pair<int, u64> eval_hd3_with_violator(const Digraph &D, u64 Q) {
    int n = D.n;
    u64 all_m = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    u64 vmq = all_m & ~Q;
    vector<u64> nb(n, 0);
    u64 tq = Q;
    while (tq) {
        int i = __builtin_ctzll(tq); tq &= tq - 1;
        u64 d1 = D.undir[i], d2 = d1, t = d1;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; d2 |= D.undir[j]; }
        u64 d3 = d2; t = d2;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; d3 |= D.undir[j]; }
        nb[i] = d3 & vmq;
    }
    vector<int> ml(n, -1), mr(n, -1);
    auto aug = [&](auto &&self, int u, u64 &vis) -> bool {
        u64 cand = nb[u] & ~vis;
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= cand - 1;
            vis |= (1ULL << v);
            if (mr[v] == -1 || self(self, mr[v], vis)) { mr[v] = u; ml[u] = v; return true; }
        }
        return false;
    };
    int m = 0; tq = Q;
    while (tq) { int u = __builtin_ctzll(tq); tq &= tq - 1; u64 vis = 0; if (aug(aug, u, vis)) m++; }
    int def = __builtin_popcountll(Q) - m;
    if (def == 0) return {0, 0};
    // BFS from unmatched Q vertices to find alternating-reachable Q vertices (strict Hall violator A!)
    u64 reachL = 0, reachR = 0;
    queue<int> q;
    tq = Q;
    while (tq) {
        int u = __builtin_ctzll(tq); tq &= tq - 1;
        if (ml[u] == -1) { reachL |= (1ULL << u); q.push(u); }
    }
    while (!q.empty()) {
        int u = q.front(); q.pop();
        u64 cand = nb[u] & ~reachR;
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= cand - 1;
            reachR |= (1ULL << v);
            if (mr[v] != -1 && !((reachL >> mr[v]) & 1)) {
                reachL |= (1ULL << mr[v]);
                q.push(mr[v]);
            }
        }
    }
    return {def, reachL};
}

// Build a QK of D[sub] greedily (CL algorithm)
u64 find_any_qk_sub(const Digraph &D, u64 sub) {
    if (sub == 0) return 0;
    // Pick a vertex of max out-degree in sub
    int best_u = -1, best_d = -1;
    u64 t = sub;
    while (t) {
        int u = __builtin_ctzll(t); t &= t - 1;
        int d = __builtin_popcountll(D.out[u] & sub);
        if (d > best_d) { best_d = d; best_u = u; }
    }
    u64 rem = sub & ~((1ULL << best_u) | D.out[best_u]);
    u64 q_rem = find_any_qk_sub(D, rem);
    if (D.inn[best_u] & q_rem) return q_rem;
    return q_rem | (1ULL << best_u);
}

// Deficient-Set Pivot for Hd3:
// Given Q with Hd3 violator A subseteq Q (|N^{<=3}(A) \ Q| < |A|):
// Replace A by a vertex b in B_1(A) (or QK of D[B_1(A)]), evict conflicts in Q\A, and CL-repair uncovered!
bool pivot_to_hd3(const Digraph &D, u64 Q_init, int max_steps, int &steps_taken) {
    int n = D.n;
    u64 all_m = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> r2(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i];
        u64 o = D.out[i];
        while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
    }
    u64 Q = Q_init;
    set<u64> seen;
    for (int st = 0; st < max_steps; ++st) {
        auto [def, A] = eval_hd3_with_violator(D, Q);
        if (def == 0) { steps_taken = st; return true; }
        if (seen.count(Q)) { steps_taken = st; return false; }
        seen.insert(Q);
        // Compute B1(A) = N_undir(A) \ Q
        u64 b1 = 0, t = A;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; b1 |= D.undir[u]; }
        b1 &= ~Q;
        // Try swapping A out for a single vertex b in B1(A) (or QK of D[B1(A)]) and CL-repairing
        u64 best_next = 0;
        int best_next_def = 1e9;
        // Candidate 1: each b in B1(A)
        u64 tb = b1;
        while (tb) {
            int b = __builtin_ctzll(tb); tb &= tb - 1;
            // Keep (Q \ A) \ N_undir[b], add b
            u64 base = ((Q & ~A) & ~((1ULL << b) | D.undir[b])) | (1ULL << b);
            // Repair uncovered vertices via CL lift: R = V \ N^+[base]
            u64 nplus = base, x = base;
            while (x) { int u = __builtin_ctzll(x); x &= x - 1; nplus |= D.out[u]; }
            u64 R = all_m & ~nplus;
            // Check if base already 2-doms everything
            u64 cov = 0; x = base;
            while (x) { int u = __builtin_ctzll(x); x &= x - 1; cov |= r2[u]; }
            u64 candQ;
            if (cov == all_m) {
                candQ = base;
            } else {
                u64 qR = find_any_qk_sub(D, R);
                u64 outQR = 0; x = qR;
                while (x) { int u = __builtin_ctzll(x); x &= x - 1; outQR |= D.out[u]; }
                candQ = qR | (base & ~outQR);
            }
            if (seen.count(candQ)) continue;
            int nd = eval_hd3_with_violator(D, candQ).first;
            if (nd < best_next_def) { best_next_def = nd; best_next = candQ; }
        }
        if (best_next == 0) { steps_taken = st; return false; }
        Q = best_next;
    }
    steps_taken = max_steps;
    return false;
}

// Build Petal_Hd3(k, m):
// C3 = {0,1,2}, each i has k "stems" s_{i,j} (i -> s), each stem has m "petals" p (s -> p)
Digraph make_petal_hd3(int k, int m) {
    // Actually in Lane 54: C3 = {0,1,2} -> k stems on 2 (or all 3) -> m leaves on each stem.
    // Let's build symmetric C3 with k stems on vertex 2, m leaves on each stem, plus k leaves on 0 and 1?
    // Wait: if 0 in Q, 0 covers 0,1,2, and stems of 0,1; stems of 2 are at dist 3 from 0 -> stems of 2 in Q!
    // Wait: if stems of 2 are in Q, they cover their own leaves. To force leaves of 2 into Q, stems of 2 must be at dist 2 from 0,
    // i.e. 1 -> stems of 1 -> leaves of 1! Then 0 -> 1 -> stems -> leaves (dist 3 from 0!).
    int n = 3 + 3 * k + 3 * k * m;
    if (n > 60) return Digraph(0);
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    int off_s = 3;
    int off_p = 3 + 3 * k;
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < k; ++j) {
            int s = off_s + i * k + j;
            D.add_arc(i, s);
            for (int r = 0; r < m; ++r) {
                int p = off_p + (i * k + j) * m + r;
                D.add_arc(s, p);
            }
        }
    }
    return D;
}

// Build SC_Bridge_Tk(k)
Digraph make_SC_Bridge_Tk(int k) {
    int n = 3 + 3 * k + 4;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    int x = 3 + 3 * k, y = x + 1, z = x + 2, b = x + 3;
    D.add_arc(x, y); D.add_arc(y, z); D.add_arc(z, x);
    D.add_arc(z, b); D.add_arc(b, 0); D.add_arc(1, b); D.add_arc(2, b);
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < k; ++j) {
            int v = 3 + i * k + j;
            D.add_arc(i, v); D.add_arc(v, x);
        }
    return D;
}

// Build CH1_ANY_CE(a, m1, m2)
Digraph make_ch1_any_ce(int a_sz, int m1, int m2) {
    int n = 3 + a_sz + m1 + m2;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    for (int i = 0; i < a_sz; ++i) {
        int a = 3 + i;
        D.add_arc(0, a); D.add_arc(a, 1); D.add_arc(a, 2);
    }
    int off1 = 3 + a_sz, off2 = off1 + m1;
    for (int i = 0; i < m1; ++i) D.add_arc(1, off1 + i);
    for (int i = 0; i < m2; ++i) D.add_arc(2, off2 + i);
    return D;
}

// 4-col P2 SA test (oriented & digons)
int count_p2(const Digraph &D) {
    int n = D.n;
    u64 all_m = (1ULL << n) - 1;
    vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i];
        u64 o = D.out[i];
        while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
        adj[i] = (1ULL << i) | D.undir[i];
    }
    int p2 = 0, total = 0;
    auto dfs = [&](auto &&self, int v, u64 cur, u64 cov, u64 avail) -> void {
        if (total >= 8000 || p2 > 0) return; // early exit if p2 > 0? No, for SA we want count up to 100
        if (cov == all_m) {
            total++;
            u64 cov1 = cur, t = cur;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; cov1 |= D.out[u]; }
            u64 rem = all_m & ~cov1;
            int cmask = 0; t = rem;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; cmask |= (1 << D.col[u]); }
            if (__builtin_popcount(cmask) <= 2) p2++;
        }
        if (v >= n) return;
        u64 rem = avail & (~((1ULL << v) - 1));
        if (cov != all_m) {
            u64 mc = cov, t = rem;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= r2[u]; }
            if (mc != all_m) return;
        }
        if (!rem) return;
        int u = __builtin_ctzll(rem);
        self(self, u + 1, cur | (1ULL << u), cov | r2[u], avail & ~adj[u]);
        self(self, u + 1, cur, cov, avail & ~(1ULL << u));
    };
    // Actually let's count up to 50 for SA gradient
    auto dfs2 = [&](auto &&self, int v, u64 cur, u64 cov, u64 avail) -> void {
        if (total >= 5000 || p2 >= 50) return;
        if (cov == all_m) {
            total++;
            u64 cov1 = cur, t = cur;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; cov1 |= D.out[u]; }
            u64 rem = all_m & ~cov1;
            int cmask = 0; t = rem;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; cmask |= (1 << D.col[u]); }
            if (__builtin_popcount(cmask) <= 2) p2++;
        }
        if (v >= n) return;
        u64 rem = avail & (~((1ULL << v) - 1));
        if (cov != all_m) {
            u64 mc = cov, t = rem;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= r2[u]; }
            if (mc != all_m) return;
        }
        if (!rem) return;
        int u = __builtin_ctzll(rem);
        self(self, u + 1, cur | (1ULL << u), cov | r2[u], avail & ~adj[u]);
        self(self, u + 1, cur, cov, avail & ~(1ULL << u));
    };
    dfs2(dfs2, 0, 0, 0, all_m);
    if (total >= 5000 && p2 == 0) return 50; // capped, don't treat as 0
    return p2;
}

void sa_4col_p2(int n, bool allow_digons, int restarts, int steps, int seed) {
    mt19937_64 rng(seed);
    int best = 1e9;
    Digraph bestD;
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.col[i] = i % 4;
        double p = 0.25 + 0.15 * (r % 3);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (D.col[i] != D.col[j] && (allow_digons || !((D.out[j] >> i) & 1)) && uniform_real_distribution<double>(0,1)(rng) < p)
                    D.add_arc(i, j);
        int cur = count_p2(D);
        double temp = 2.0;
        for (int st = 0; st < steps; ++st) {
            int u = rng() % n, v = rng() % n;
            if (D.col[u] == D.col[v]) continue;
            Digraph G = D;
            if ((G.out[u] >> v) & 1) {
                G.out[u] &= ~(1ULL << v); G.inn[v] &= ~(1ULL << u);
                if (!((G.out[v] >> u) & 1)) { G.undir[u] &= ~(1ULL << v); G.undir[v] &= ~(1ULL << u); }
            } else {
                if (!allow_digons && ((G.out[v] >> u) & 1)) { G.out[v] &= ~(1ULL << u); G.inn[u] &= ~(1ULL << v); }
                G.add_arc(u, v);
            }
            int nxt = count_p2(G);
            if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp(-(nxt - cur) / temp)) {
                D = G; cur = nxt;
                if (cur < best) {
                    best = cur; bestD = D;
                    if (best == 0) {
                        cout << "REFUTED 4-col P2 at n=" << n << " digons=" << allow_digons << "!\n";
                        cout << "col: "; for (int i = 0; i < n; ++i) cout << bestD.col[i] << (i+1==n?"\n":",");
                        cout << "out: "; for (int i = 0; i < n; ++i) cout << bestD.out[i] << (i+1==n?"\n":",");
                        return;
                    }
                }
            }
            temp *= 0.996;
        }
    }
    cout << "SURVIVED 4-col P2 n=" << n << " digons=" << allow_digons << ": best=" << best << "\n";
}

int main() {
    // 1. Test Hd3 Deficient-Set Pivoting on Petal, SC_Bridge, CH1_ANY_CE
    {
        auto Dp = make_petal_hd3(2, 4); // n = 3 + 6 + 24 = 33
        // Start from Q = {0} U {petals of 1} U {stems of 2} -> def > 0!
        u64 q_bad = (1ULL << 0);
        // stems of 2: 3 + 2*2 + 0,1 = 7, 8
        q_bad |= (1ULL << 7) | (1ULL << 8);
        // petals of 1: off_p = 9, i=1 => j=0,1 => 9 + (2+0)*4..9+(2+1)*4+3 = 17..24
        for (int p = 17; p <= 24; ++p) q_bad |= (1ULL << p);
        int d0 = eval_hd3_with_violator(Dp, q_bad).first;
        int steps = 0;
        bool ok = pivot_to_hd3(Dp, q_bad, 30, steps);
        cout << "Pivot Hd3 on Petal(2,4) n=" << Dp.n << " init_def=" << d0
             << " ok=" << ok << " steps=" << steps << "\n";
    }
    {
        auto Dc = make_ch1_any_ce(4, 12, 6); // n = 25
        // Start from Q = {2} U T1 (def for Hd3? check!)
        u64 q_bad = (1ULL << 2);
        for (int i = 7; i < 19; ++i) q_bad |= (1ULL << i);
        int d0 = eval_hd3_with_violator(Dc, q_bad).first;
        int steps = 0;
        bool ok = pivot_to_hd3(Dc, q_bad, 30, steps);
        cout << "Pivot Hd3 on CH1_ANY_CE(4,12,6) n=" << Dc.n << " init_def=" << d0
             << " ok=" << ok << " steps=" << steps << "\n";
    }
    {
        auto Ds = make_SC_Bridge_Tk(4); // n = 19
        u64 q_bad = (1ULL << 0) | (1ULL << 16); // {0, y} U leaves of 2
        for (int j = 0; j < 4; ++j) q_bad |= (1ULL << (3 + 8 + j));
        int d0 = eval_hd3_with_violator(Ds, q_bad).first;
        int steps = 0;
        bool ok = pivot_to_hd3(Ds, q_bad, 30, steps);
        cout << "Pivot Hd3 on SC_Bridge_T4 n=" << Ds.n << " init_def=" << d0
             << " ok=" << ok << " steps=" << steps << "\n";
    }
    // 2. Stress test 4-col P2
    for (int n : {12, 14, 16}) {
        sa_4col_p2(n, false, 15, 2000, 700 + n);
        sa_4col_p2(n, true, 10, 1500, 800 + n);
    }
    return 0;
}
