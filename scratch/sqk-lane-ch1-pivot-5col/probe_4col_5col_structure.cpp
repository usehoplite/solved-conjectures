#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir;
    vector<int> col;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0), col(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v || col[u] == col[v]) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
        undir[u] |= (1ULL << v);
        undir[v] |= (1ULL << u);
    }
};

bool is_bipartite_sub(const Digraph &D, u64 sub) {
    int n = D.n;
    vector<int> c(n, -1);
    for (int i = 0; i < n; ++i) {
        if (!((sub >> i) & 1) || c[i] != -1) continue;
        c[i] = 0;
        queue<int> q; q.push(i);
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

bool has_out_kernel(const Digraph &D, u64 sub) {
    if (sub == 0) return true;
    bool found = false;
    auto dfs = [&](auto &&self, u64 cov, u64 avail) -> void {
        if (found) return;
        if (cov == sub) { found = true; return; }
        if (!avail) return;
        u64 mc = cov, t = avail;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= ((1ULL << u) | D.out[u]) & sub; }
        if (mc != sub) return;
        int u = __builtin_ctzll(avail);
        self(self, cov | (((1ULL << u) | D.out[u]) & sub), avail & ~((1ULL << u) | D.undir[u]));
        if (!found) self(self, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, sub);
    return found;
}

vector<u64> enum_qks_sub(const Digraph &D, u64 sub, int cap = 10000) {
    int n = D.n;
    vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        if (!((sub >> i) & 1)) continue;
        u64 r = ((1ULL << i) | D.out[i]) & sub;
        u64 o = D.out[i] & sub;
        while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= (D.out[j] & sub); }
        r2[i] = r;
        adj[i] = ((1ULL << i) | D.undir[i]) & sub;
    }
    vector<u64> qks;
    auto dfs = [&](auto &&self, int v, u64 cur, u64 cov, u64 avail) -> void {
        if ((int)qks.size() >= cap) return;
        if (cov == sub) qks.push_back(cur);
        if (v >= n) return;
        u64 rem = avail & (~((1ULL << v) - 1));
        if (cov != sub) {
            u64 mc = cov, t = rem;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= r2[u]; }
            if (mc != sub) return;
        }
        if (!rem) return;
        int u = __builtin_ctzll(rem);
        self(self, u + 1, cur | (1ULL << u), cov | r2[u], avail & ~adj[u]);
        self(self, u + 1, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, sub);
    return qks;
}

// Test (P2): exists QK S1 such that H - N^+[S1] uses <= 2 of the GIVEN color classes!
int count_p2(const Digraph &D, int k_col) {
    u64 all_m = (1ULL << D.n) - 1;
    auto qks = enum_qks_sub(D, all_m, 5000);
    if ((int)qks.size() >= 5000) return 5000;
    int p2 = 0;
    for (u64 q : qks) {
        u64 cov1 = q, t = q;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; cov1 |= D.out[u]; }
        u64 rem = all_m & ~cov1;
        int cmask = 0;
        t = rem;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; cmask |= (1 << D.col[u]); }
        if (__builtin_popcount(cmask) <= 2) p2++;
    }
    return p2;
}

// Test: in 4-col or 5-col H, does there ALWAYS exist a color class C_i and a QK K of H - N^+[C_i]
// such that S1 = K U (C_i \ N^+(K)) has bipartite / out-kernel remainder?
pair<int, int> count_ci_lift_good(const Digraph &D, int k_col) {
    u64 all_m = (1ULL << D.n) - 1;
    int good_bip = 0, good_ok = 0;
    for (int c = 0; c < k_col; ++c) {
        u64 Ci = 0;
        for (int i = 0; i < D.n; ++i) if (D.col[i] == c) Ci |= (1ULL << i);
        u64 nplus = Ci, t = Ci;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; nplus |= D.out[u]; }
        u64 R = all_m & ~nplus;
        auto qks = enum_qks_sub(D, R, 2000);
        for (u64 K : qks) {
            u64 outK = 0; t = K;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; outK |= D.out[u]; }
            u64 S1 = K | (Ci & ~outK);
            u64 cov1 = S1; t = S1;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; cov1 |= D.out[u]; }
            u64 rem = all_m & ~cov1;
            if (is_bipartite_sub(D, rem)) good_bip++;
            if (has_out_kernel(D, rem)) good_ok++;
        }
    }
    return {good_bip, good_ok};
}

void test_sa(int k_col, int n, int mode, int restarts, int steps, int seed) {
    // mode 0: test P2 (rem uses <= 2 given colors)
    // mode 1: test C_i-lift bipartite remainder
    // mode 2: test C_i-lift out-kernel remainder
    mt19937_64 rng(seed);
    int best = 1e9;
    Digraph bestD;
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.col[i] = i % k_col;
        double p = 0.25 + 0.15 * (r % 3);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (D.col[i] != D.col[j] && !((D.out[j] >> i) & 1) && uniform_real_distribution<double>(0,1)(rng) < p)
                    D.add_arc(i, j);
        auto eval = [&](const Digraph &G) -> int {
            if (mode == 0) return count_p2(G, k_col);
            auto pr = count_ci_lift_good(G, k_col);
            return (mode == 1 ? pr.first : pr.second);
        };
        int cur = eval(D);
        double temp = 2.0;
        for (int st = 0; st < steps; ++st) {
            int u = rng() % n, v = rng() % n;
            if (D.col[u] == D.col[v]) continue;
            Digraph G = D;
            if ((G.out[u] >> v) & 1) {
                G.out[u] &= ~(1ULL << v); G.inn[v] &= ~(1ULL << u);
                G.undir[u] &= ~(1ULL << v); G.undir[v] &= ~(1ULL << u);
            } else {
                if ((G.out[v] >> u) & 1) { G.out[v] &= ~(1ULL << u); G.inn[u] &= ~(1ULL << v); }
                G.add_arc(u, v);
            }
            int nxt = eval(G);
            if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp(-(nxt - cur) / temp)) {
                D = G; cur = nxt;
                if (cur < best) {
                    best = cur; bestD = D;
                    if (best == 0) {
                        cout << "REFUTED mode=" << mode << " " << k_col << "-col at n=" << n << "!\n";
                        cout << "col: "; for (int i = 0; i < n; ++i) cout << bestD.col[i] << (i+1==n?"\n":",");
                        cout << "out: "; for (int i = 0; i < n; ++i) cout << bestD.out[i] << (i+1==n?"\n":",");
                        return;
                    }
                }
            }
            temp *= 0.996;
        }
    }
    cout << "SURVIVED mode=" << mode << " " << k_col << "-col n=" << n << ": best=" << best << "\n";
}

int main() {
    for (int k : {4, 5}) {
        for (int mode : {0, 1, 2}) {
            for (int n : {10, 12, 15}) {
                test_sa(k, n, mode, 10, 1200, 10000*k + 1000*mode + n);
            }
        }
    }
    return 0;
}
