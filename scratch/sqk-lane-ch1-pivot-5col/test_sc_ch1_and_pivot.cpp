#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0) {}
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
    bool is_oriented() const {
        for (int i = 0; i < n; ++i) if (out[i] & inn[i]) return false;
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

int eval_ch1_max_def(const Digraph &D, u64 Q) {
    int max_def = -1000;
    u64 rem = Q;
    while (rem) {
        int s = __builtin_ctzll(rem);
        u64 comp = (1ULL << s), front = comp;
        rem &= ~comp;
        while (front) {
            u64 b1 = 0, t = front;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; b1 |= D.undir[u]; }
            u64 nxt = 0, r = rem;
            while (r) {
                int v = __builtin_ctzll(r); r &= r - 1;
                if (D.undir[v] & b1) nxt |= (1ULL << v);
            }
            comp |= nxt; rem &= ~nxt; front = nxt;
        }
        u64 b1 = 0, t = comp;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; b1 |= D.undir[u]; }
        b1 &= ~comp;
        int def = __builtin_popcountll(comp) - __builtin_popcountll(b1);
        if (def > max_def) max_def = def;
    }
    return max_def;
}

int eval_hd3_def(const Digraph &D, u64 Q) {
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
    vector<int> mr(n, -1);
    auto aug = [&](auto &&self, int u, u64 &vis) -> bool {
        u64 cand = nb[u] & ~vis;
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= cand - 1;
            vis |= (1ULL << v);
            if (mr[v] == -1 || self(self, mr[v], vis)) { mr[v] = u; return true; }
        }
        return false;
    };
    int m = 0; tq = Q;
    while (tq) { int u = __builtin_ctzll(tq); tq &= tq - 1; u64 vis = 0; if (aug(aug, u, vis)) m++; }
    return __builtin_popcountll(Q) - m;
}

// Fast early-exit check: does D have ANY QK satisfying C_H1?
// Also compute min_ch1_def across ALL QKs if early_exit=false.
struct CheckRes {
    long long total_qks = 0;
    long long ch1_ok = 0;
    int min_ch1_def = 1e9;
    u64 best_ch1_q = 0;
    bool has_hd3 = false;
    bool capped = false;
};

CheckRes check_qks(const Digraph &D, bool early_exit_ch1 = false, long long cap = 50000000LL) {
    int n = D.n;
    u64 all_m = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i];
        u64 o = D.out[i];
        while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
        adj[i] = (1ULL << i) | D.undir[i];
    }
    CheckRes res;
    auto dfs = [&](auto &&self, int v, u64 cur, u64 cov, u64 avail) -> void {
        if (res.capped) return;
        if (early_exit_ch1 && res.ch1_ok > 0) return;
        if (cov == all_m) {
            res.total_qks++;
            if (res.total_qks > cap) { res.capped = true; return; }
            int d1 = eval_ch1_max_def(D, cur);
            if (d1 < res.min_ch1_def) { res.min_ch1_def = d1; res.best_ch1_q = cur; }
            if (d1 <= 0) {
                res.ch1_ok++;
                if (early_exit_ch1) return;
            }
            if (!res.has_hd3 && eval_hd3_def(D, cur) == 0) res.has_hd3 = true;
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
    dfs(dfs, 0, 0, 0, all_m);
    return res;
}

// Strongly connected CH1_ANY_CE with sp = 0:
// 0=b0, 1=b1, 2=b2 (0->1->2->0)
// A = 3..3+a-1: 0->a, a->1, a->2 (ALL a in A!)
// T1 (m1): 1->T1->x
// T2 (m2): 2->T2->x
// Return: x->y->z->x, z->br->0, 1->br, 2->br, AND x->br? Wait: check which QKs survive!
// Wait: even simpler! To make T1, T2 return to {0,1,2} without letting x,y,z help:
// What if T1->x, T2->x, x->y->z->x, and z->0, 1->z, 2->z?
// No, if z->0 then z covers 0,1,A! That's why we put z->br->0 (2 steps to 0, 3 steps to A)!
Digraph make_sc_ch1_any_ce(int a_sz, int m1, int m2) {
    int n = 3 + a_sz + m1 + m2 + 4;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    for (int i = 0; i < a_sz; ++i) {
        int a = 3 + i;
        D.add_arc(0, a);
        D.add_arc(a, 1);
        D.add_arc(a, 2);
    }
    int off1 = 3 + a_sz;
    int off2 = off1 + m1;
    int x = off2 + m2, y = x + 1, z = x + 2, br = x + 3;
    D.add_arc(x, y); D.add_arc(y, z); D.add_arc(z, x);
    D.add_arc(z, br); D.add_arc(br, 0); D.add_arc(1, br); D.add_arc(2, br);
    for (int i = 0; i < m1; ++i) { D.add_arc(1, off1 + i); D.add_arc(off1 + i, x); }
    for (int i = 0; i < m2; ++i) { D.add_arc(2, off2 + i); D.add_arc(off2 + i, x); }
    return D;
}

// Fixed-objective SA for C_H1_any: MAXIMIZE min_{Q} max_def(Q) (so >= 1 means REFUTATION!)
void sa_ch1_any_fixed(int n, bool allow_digons, int restarts, int steps, int seed) {
    mt19937_64 rng(seed);
    int best_min_def = -1000;
    Digraph bestD;
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        double p = 0.08 + 0.08 * (r % 3);
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                if (i == j) continue;
                if (!allow_digons && ((D.out[j] >> i) & 1)) continue;
                if (uniform_real_distribution<double>(0, 1)(rng) < p) D.add_arc(i, j);
            }
        }
        auto eval_D = [&](const Digraph &G) -> int {
            auto cr = check_qks(G, false, 8000);
            if (cr.capped) return -100;
            return cr.min_ch1_def;
        };
        int cur = eval_D(D);
        double temp = 1.5;
        for (int st = 0; st < steps; ++st) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            Digraph G = D;
            bool has = (G.out[u] >> v) & 1;
            if (has) {
                G.out[u] &= ~(1ULL << v);
                G.inn[v] &= ~(1ULL << u);
                if (!((G.out[v] >> u) & 1)) {
                    G.undir[u] &= ~(1ULL << v);
                    G.undir[v] &= ~(1ULL << u);
                }
            } else {
                if (!allow_digons && ((G.out[v] >> u) & 1)) {
                    G.out[v] &= ~(1ULL << u);
                    G.inn[u] &= ~(1ULL << v);
                }
                G.add_arc(u, v);
            }
            if (!G.is_source_free()) continue;
            int nxt = eval_D(G);
            int diff = nxt - cur; // maximize!
            if (diff >= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(diff / temp)) {
                D = G;
                cur = nxt;
                if (cur > best_min_def) {
                    best_min_def = cur;
                    bestD = D;
                    if (best_min_def >= 1) {
                        cout << "!!! SA C_H1_any CE at n=" << n << " digons=" << allow_digons
                             << " min_ch1_def=" << best_min_def << " !!!\n";
                        for (int i = 0; i < n; ++i) cout << bestD.out[i] << (i + 1 == n ? "\n" : ",");
                        return;
                    }
                }
            }
            temp *= 0.997;
        }
    }
    cout << "SA-fixed C_H1_any n=" << n << " digons=" << allow_digons
         << ": best_min_ch1_def=" << best_min_def << "\n";
}

int main() {
    // 1. Test SC_CH1_ANY_CE with sp = 0!
    for (auto [a, m1, m2] : vector<tuple<int,int,int>>{
        {4, 12, 6}, {4, 14, 7}, {4, 15, 8}
    }) {
        auto D = make_sc_ch1_any_ce(a, m1, m2);
        auto cr = check_qks(D, true, 100000000LL);
        cout << "SC_CH1_ANY_CE(a=" << a << ", m1=" << m1 << ", m2=" << m2 << ") n=" << D.n
             << " sf=" << D.is_source_free() << " ori=" << D.is_oriented() << " sc=" << D.is_sc()
             << " ch1_ok=" << cr.ch1_ok << " total_checked=" << cr.total_qks
             << " min_ch1_def=" << cr.min_ch1_def << " has_hd3=" << cr.has_hd3 << "\n";
        if (cr.ch1_ok > 0) {
            cout << "  witness QK passing C_H1:";
            for (int i = 0; i < D.n; ++i) if ((cr.best_ch1_q >> i) & 1) cout << " " << i;
            cout << "\n";
        }
    }
    // 2. Fixed-objective SA for smaller C_H1_any CE
    for (int n : {10, 12, 14, 16, 18}) {
        sa_ch1_any_fixed(n, false, 15, 2000, 500 + n);
    }
    return 0;
}
