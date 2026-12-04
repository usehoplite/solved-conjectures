#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

static inline void compute_B_M(int n, const vector<u64>& adj, vector<u64>& B, vector<u64>& M, vector<u64>& in_adj) {
    u64 full = (1ULL << n) - 1;
    B.assign(n, 0); in_adj.assign(n, 0); M.assign(n, 0);
    for (int u = 0; u < n; ++u) {
        u64 m = adj[u], r = (1ULL << u) | m;
        while (m) { int w = __builtin_ctzll(m); in_adj[w] |= (1ULL << u); r |= adj[w]; m &= m - 1; }
        B[u] = full ^ r;
    }
    for (int u = 0; u < n; ++u) M[u] = full & ~((1ULL << u) | adj[u] | in_adj[u]);
}

static inline bool has_indep3(int n, const vector<u64>& M) {
    for (int u = 0; u < n; ++u) {
        u64 mu = M[u], m = mu & ~((1ULL << (u + 1)) - 1);
        while (m) { int v = __builtin_ctzll(m); if ((mu & M[v]) & ~((1ULL << (v + 1)) - 1)) return true; m &= m - 1; }
    }
    return false;
}

// Exact StrongSim check via dual MWU: returns min_{a,b} max_Q (a(N+[Q]) + b(V\Q))
double eval_strongsim_dual(int n, const vector<u64>& adj, int iters = 800) {
    vector<u64> B, M, in_adj;
    compute_B_M(n, adj, B, M, in_adj);
    vector<u64> qm, cm;
    for (int u = 0; u < n; ++u) if (B[u] == 0) { qm.push_back(1ULL << u); cm.push_back((1ULL << u) | adj[u]); }
    for (int u = 0; u < n; ++u) {
        u64 m = M[u] & ~((1ULL << (u + 1)) - 1);
        while (m) {
            int v = __builtin_ctzll(m);
            if ((B[u] & B[v]) == 0) {
                qm.push_back((1ULL << u) | (1ULL << v));
                cm.push_back((1ULL << u) | (1ULL << v) | adj[u] | adj[v]);
            }
            m &= m - 1;
        }
    }
    int k = (int)qm.size();
    vector<double> a(n, 0.5 / n), b(n, 0.5 / n);
    double min_best = 1.0, eta = 0.25;
    for (int t = 1; t <= iters; ++t) {
        double sumb = 0.0; for (double x : b) sumb += x;
        double best = -1.0; int bi = 0;
        for (int i = 0; i < k; ++i) {
            double val = sumb;
            u64 m1 = cm[i]; while (m1) { val += a[__builtin_ctzll(m1)]; m1 &= m1 - 1; }
            u64 m2 = qm[i]; while (m2) { val -= b[__builtin_ctzll(m2)]; m2 &= m2 - 1; }
            if (val > best) { best = val; bi = i; }
        }
        if (best < min_best) min_best = best;
        double tot = 0.0;
        for (int v = 0; v < n; ++v) {
            if ((cm[bi] >> v) & 1) a[v] *= (1.0 - eta);
            if (!((qm[bi] >> v) & 1)) b[v] *= (1.0 - eta);
            tot += a[v] + b[v];
        }
        for (int v = 0; v < n; ++v) { a[v] /= tot; b[v] /= tot; }
        if (t % 250 == 0) eta *= 0.5;
    }
    return min_best;
}

int main() {
    // 1. Exhaustive n=4 over ALL 4^6 = 4096 labeled digraphs!
    int n4_sf_a2 = 0, n4_fail = 0;
    double n4_min = 1.0;
    vector<u64> n4_worst;
    for (int code = 0; code < 4096; ++code) {
        vector<u64> adj(4, 0);
        int tmp = code;
        for (int i = 0; i < 4; ++i) {
            for (int j = i + 1; j < 4; ++j) {
                int st = tmp & 3; tmp >>= 2;
                if (st == 1) adj[i] |= (1ULL << j);
                else if (st == 2) adj[j] |= (1ULL << i);
                else if (st == 3) { adj[i] |= (1ULL << j); adj[j] |= (1ULL << i); }
            }
        }
        vector<u64> B, M, in_adj;
        compute_B_M(4, adj, B, M, in_adj);
        if (has_indep3(4, M)) continue;
        bool sf = true;
        for (int u = 0; u < 4; ++u) if (in_adj[u] == 0) sf = false;
        if (!sf) continue;
        n4_sf_a2++;
        double val = eval_strongsim_dual(4, adj, 400);
        if (val < n4_min) { n4_min = val; n4_worst = adj; }
        if (val < 0.499) n4_fail++;
    }
    cout << "EXHAUSTIVE n=4 (all 4096 labeled digraphs): sf_alpha<=2=" << n4_sf_a2
         << ", fails(<0.499)=" << n4_fail << ", min_dual=" << fixed << setprecision(6) << n4_min << "\n";
    if (n4_min < 0.499) {
        cout << "  n=4 WITNESS:\n";
        for (int u = 0; u < 4; ++u) cout << "    adj[" << u << "]=" << n4_worst[u] << "\n";
    }

    // 2. Targeted SA on n=5, 6, 7, 8 minimizing eval_strongsim_dual!
    mt19937_64 rng(777777);
    for (int n : {5, 6, 7, 8}) {
        double best_val = 1.0;
        vector<u64> best_adj;
        for (int rep = 0; rep < 15; ++rep) {
            vector<u64> adj(n, 0);
            for (int i = 0; i < n; ++i) adj[i] |= (1ULL << ((i + 1) % n));
            for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j)
                if (!((adj[i] >> j) & 1) && !((adj[j] >> i) & 1)) adj[i] |= (1ULL << j);
            double cur = eval_strongsim_dual(n, adj, 300);
            for (int step = 0; step < 2000; ++step) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                u64 ou = adj[u], ov = adj[v];
                adj[u] &= ~(1ULL << v); adj[v] &= ~(1ULL << u);
                int st = rng() % 4;
                if (st == 1) adj[u] |= (1ULL << v);
                else if (st == 2) adj[v] |= (1ULL << u);
                else if (st == 3) { adj[u] |= (1ULL << v); adj[v] |= (1ULL << u); }
                vector<u64> B, M, in_adj;
                compute_B_M(n, adj, B, M, in_adj);
                bool ok = !has_indep3(n, M);
                for (int x = 0; x < n; ++x) if (in_adj[x] == 0) ok = false;
                if (!ok) { adj[u] = ou; adj[v] = ov; continue; }
                double nxt = eval_strongsim_dual(n, adj, 300);
                double T = 0.02 * pow(0.01, (double)step / 2000.0);
                if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / T)) {
                    cur = nxt;
                } else {
                    adj[u] = ou; adj[v] = ov;
                }
                if (cur < best_val) { best_val = cur; best_adj = adj; }
            }
        }
        cout << "SA n=" << n << ": best_strongsim_dual=" << best_val << "\n";
        if (best_val < 0.499) {
            cout << "  STRONGSIM COUNTEREXAMPLE at n=" << n << " (val=" << best_val << ")!\n";
            for (int u = 0; u < n; ++u) cout << "    adj[" << u << "]=" << best_adj[u] << "\n";
        }
    }
    return 0;
}
