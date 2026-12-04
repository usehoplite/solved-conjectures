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
    bool is_sc() const {
        u64 all_m = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        for (int dir = 0; dir < 2; ++dir) {
            const auto &adj = (dir == 0 ? out : inn);
            u64 vis = 1, q = 1;
            while (q) {
                int u = __builtin_ctzll(q); q &= q - 1;
                u64 nxt = adj[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != all_m) return false;
        }
        return true;
    }
};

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

u64 find_any_qk_sub(const Digraph &D, u64 sub) {
    if (sub == 0) return 0;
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

// Cluster-QK Pivot for Hd3: replace violator A by S = QK(D[B1(A)]), evict conflicts, CL-repair!
bool cluster_qk_pivot_hd3(const Digraph &D, u64 Q_init, int max_steps, int &steps_taken) {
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
        u64 b1 = 0, t = A;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; b1 |= D.undir[u]; }
        b1 &= ~Q;
        u64 S = find_any_qk_sub(D, b1);
        // Keep (Q \ A) \ N_undir[S], add S
        u64 adjS = S; t = S;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; adjS |= D.undir[u]; }
        u64 base = ((Q & ~A) & ~adjS) | S;
        u64 cov = 0; t = base;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; cov |= r2[u]; }
        if (cov == all_m) {
            Q = base;
        } else {
            u64 nplus = base; t = base;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; nplus |= D.out[u]; }
            u64 qR = find_any_qk_sub(D, all_m & ~nplus);
            u64 outQR = 0; t = qR;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; outQR |= D.out[u]; }
            Q = qR | (base & ~outQR);
        }
    }
    steps_taken = max_steps;
    return false;
}

Digraph make_petal_hd3(int k, int m) {
    int n = 3 + 3 * k + 3 * k * m;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    int off_s = 3, off_p = 3 + 3 * k;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < k; ++j) {
            int s = off_s + i * k + j;
            D.add_arc(i, s);
            for (int r = 0; r < m; ++r) D.add_arc(s, off_p + (i * k + j) * m + r);
        }
    return D;
}

Digraph make_sc_abr(int a_sz, int m1, int m2) {
    int x = 3 + a_sz, y = x + 1, z = x + 2, br = x + 3;
    int off1 = br + 1, off2 = off1 + m1;
    int n = off2 + m2;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    for (int i = 0; i < a_sz; ++i) {
        int a = 3 + i;
        D.add_arc(0, a); D.add_arc(a, 1); D.add_arc(a, 2); D.add_arc(a, br);
    }
    D.add_arc(x, y); D.add_arc(y, z); D.add_arc(z, x);
    D.add_arc(z, br); D.add_arc(br, 0); D.add_arc(1, br); D.add_arc(2, br);
    for (int i = 0; i < m1; ++i) { D.add_arc(1, off1 + i); D.add_arc(off1 + i, x); }
    for (int i = 0; i < m2; ++i) { D.add_arc(2, off2 + i); D.add_arc(off2 + i, x); }
    return D;
}

// Test: in a 4-colorable digraph H, does there ALWAYS exist a QK S1 with C0 U C1 subseteq N^+[S1]?
void test_4col_fixed_pair(int n, int trials, int seed) {
    mt19937_64 rng(seed);
    int fails = 0;
    for (int tr = 0; tr < trials; ++tr) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.col[i] = i % 4;
        double p = 0.35;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (D.col[i] != D.col[j] && !((D.out[j] >> i) & 1) && uniform_real_distribution<double>(0,1)(rng) < p)
                    D.add_arc(i, j);
        // Check if ANY QK 1-dominates C0 U C1
        u64 all_m = (1ULL << n) - 1;
        u64 c01 = 0;
        for (int i = 0; i < n; ++i) if (D.col[i] <= 1) c01 |= (1ULL << i);
        vector<u64> r2(n, 0), adj(n, 0);
        for (int i = 0; i < n; ++i) {
            u64 r = (1ULL << i) | D.out[i], o = D.out[i];
            while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= D.out[j]; }
            r2[i] = r; adj[i] = (1ULL << i) | D.undir[i];
        }
        bool ok = false;
        auto dfs = [&](auto &&self, int v, u64 cur, u64 cov, u64 avail) -> void {
            if (ok) return;
            if (cov == all_m) {
                u64 cov1 = cur, t = cur;
                while (t) { int u = __builtin_ctzll(t); t &= t - 1; cov1 |= D.out[u]; }
                if ((cov1 & c01) == c01) { ok = true; return; }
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
            if (!ok) self(self, u + 1, cur, cov, avail & ~(1ULL << u));
        };
        dfs(dfs, 0, 0, 0, all_m);
        if (!ok) {
            fails++;
            if (fails == 1) {
                cout << "4-col FIXED PAIR C0 U C1 FAIL at n=" << n << "!\n";
                cout << "col: "; for (int i = 0; i < n; ++i) cout << D.col[i] << (i+1==n?"\n":",");
                cout << "out: "; for (int i = 0; i < n; ++i) cout << D.out[i] << (i+1==n?"\n":",");
            }
        }
    }
    cout << "4-col fixed pair n=" << n << ": fails=" << fails << "/" << trials << "\n";
}

bool is_bipartite_sub(const Digraph &D, u64 sub) {
    vector<int> c(D.n, -1);
    for (int i = 0; i < D.n; ++i) {
        if (!((sub >> i) & 1) || c[i] != -1) continue;
        c[i] = 0; queue<int> q; q.push(i);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            u64 nb = D.undir[u] & sub;
            while (nb) {
                int v = __builtin_ctzll(nb); nb &= nb - 1;
                if (c[v] == -1) { c[v] = 1 - c[u]; q.push(v); }
                else if (c[v] == c[u]) return false;
            }
        }
    }
    return true;
}

bool has_bip_rem_qk(const Digraph &D) {
    int n = D.n;
    u64 all_m = (1ULL << n) - 1;
    vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i], o = D.out[i];
        while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r; adj[i] = (1ULL << i) | D.undir[i];
    }
    bool ok = false;
    auto dfs = [&](auto &&self, int v, u64 cur, u64 cov, u64 avail) -> void {
        if (ok) return;
        if (cov == all_m) {
            u64 cov1 = cur, t = cur;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; cov1 |= D.out[u]; }
            if (is_bipartite_sub(D, all_m & ~cov1)) { ok = true; return; }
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
        if (!ok) self(self, u + 1, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, all_m);
    return ok;
}

int main() {
    // 1. Cluster-QK Hd3 Pivot on Petal(2,4) & SC_Abr(6,20,10)
    {
        auto Dp = make_petal_hd3(2, 4);
        u64 q_bad = (1ULL << 0) | (1ULL << 7) | (1ULL << 8);
        for (int p = 17; p <= 24; ++p) q_bad |= (1ULL << p);
        int st = 0;
        bool ok = cluster_qk_pivot_hd3(Dp, q_bad, 30, st);
        cout << "Cluster-QK Hd3 Pivot on Petal(2,4) n=" << Dp.n << ": ok=" << ok << " steps=" << st << "\n";
    }
    {
        auto Ds = make_sc_abr(6, 20, 10);
        cout << "SC_Abr(6,20,10) n=" << Ds.n << " sf=" << Ds.is_source_free() << " sc=" << Ds.is_sc() << "\n";
        // Check Hd3 on Q = A U {y} (3..8 and 10)
        u64 q_ay = (1ULL << 10);
        for (int a = 3; a <= 8; ++a) q_ay |= (1ULL << a);
        cout << "  SC_Abr Q=A U {y} hd3_def=" << eval_hd3_with_violator(Ds, q_ay).first << "\n";
        // Check Cluster-QK Hd3 Pivot starting from Q = {2, y} U T1 (size 22!)
        u64 q_bad = (1ULL << 2) | (1ULL << 10);
        for (int i = 13; i < 33; ++i) q_bad |= (1ULL << i);
        int d0 = eval_hd3_with_violator(Ds, q_bad).first;
        int st = 0;
        bool ok = cluster_qk_pivot_hd3(Ds, q_bad, 30, st);
        cout << "  Cluster-QK Hd3 Pivot on SC_Abr(6,20,10) init_def=" << d0 << ": ok=" << ok << " steps=" << st << "\n";
    }
    // 2. Test Cluster-QK Hd3 Pivot on 1000 random source-free digraphs n=12
    {
        mt19937_64 rng(999);
        int tested = 0, pivoted = 0, failed = 0;
        for (int tr = 0; tr < 1000; ++tr) {
            int n = 12;
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j)
                    if (i != j && !((D.out[j] >> i) & 1) && (rng() % 100) < 18) D.add_arc(i, j);
            u64 q0 = find_any_qk_sub(D, (1ULL << n) - 1);
            int st = 0;
            bool ok = cluster_qk_pivot_hd3(D, q0, 30, st);
            tested++;
            if (st > 0 && ok) pivoted++;
            if (!ok) failed++;
        }
        cout << "Random sf n=12 Cluster-QK Hd3 Pivot: tested=" << tested << " pivoted=" << pivoted << " failed=" << failed << "\n";
    }
    // 3. Test 4-col fixed pair C0 U C1
    for (int n : {6, 8, 10}) test_4col_fixed_pair(n, 300, 1234 + n);
    // 4. Test KG(7,2) (n=21, chi=5, triangle-free!) random orientations for Bipartite Remainder
    {
        vector<pair<int,int>> verts;
        for (int i = 0; i < 7; ++i) for (int j = i + 1; j < 7; ++j) verts.push_back({i, j});
        mt19937_64 rng(2026);
        int fails = 0;
        for (int tr = 0; tr < 30; ++tr) {
            Digraph D(21);
            for (int i = 0; i < 21; ++i)
                for (int j = i + 1; j < 21; ++j) {
                    auto [a,b] = verts[i]; auto [c,d] = verts[j];
                    if (a != c && a != d && b != c && b != d) {
                        if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                    }
                }
            if (!has_bip_rem_qk(D)) fails++;
        }
        cout << "KG(7,2) (n=21, chi=5) 30 random orientations Bipartite Remainder fails=" << fails << "/30\n";
    }
    return 0;
}
