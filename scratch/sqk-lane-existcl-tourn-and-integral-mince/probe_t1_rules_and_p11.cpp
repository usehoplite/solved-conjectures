#include <bits/stdc++.h>
using namespace std;

inline uint64_t compute_kings(int n, const uint64_t* adj, uint64_t M) {
    uint64_t kings = 0;
    uint64_t tmp = M;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint64_t reach = (1ULL << u) | (adj[u] & M);
        uint64_t out1 = adj[u] & M;
        while (out1) {
            int y = __builtin_ctzll(out1);
            out1 &= out1 - 1;
            reach |= (adj[y] & M);
        }
        if ((reach & M) == M) kings |= (1ULL << u);
    }
    return kings;
}

// Compute best_lift[v] for all v in 0..n-1
void eval_all_pivots(int n, const uint64_t* adj, const vector<double>& w,
                     vector<double>& cov, vector<double>& bl) {
    double W = 0; for (int i = 0; i < n; ++i) W += w[i];
    cov.assign(n, 0.0);
    for (int i = 0; i < n; ++i) {
        double c = w[i]; uint64_t m = adj[i];
        while (m) { int j = __builtin_ctzll(m); m &= m - 1; c += w[j]; }
        cov[i] = c / W;
    }
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    bl.assign(n, 0.0);
    for (int v = 0; v < n; ++v) {
        uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
        double b = 0;
        if (Hv == 0) b = cov[v];
        else {
            uint64_t K = compute_kings(n, adj, Hv);
            while (K) { int u = __builtin_ctzll(K); K &= K - 1; if (cov[u] > b) b = cov[u]; }
        }
        bl[v] = b;
    }
}

// Test candidate pivot rules via SA on strict tournaments:
// Rule 0: min |N^+(v)| (minimum unweighted out-degree)
// Rule 1: max |N^+(v)| (maximum unweighted out-degree)
// Rule 2: v in B maximizing cov[v] (closest to 1/2 in B)
// Rule 3: v in G minimizing cov[v] (closest to 1/2 in G)
// Rule 4: v in top SCC of T[B] (i.e. exists v in source SCC of T[B])
// Rule 5: v in King(T[B]) (exists v in King(T[B]))
double eval_rule(int rule, int n, const uint64_t* adj, const vector<double>& cov, const vector<double>& bl) {
    uint64_t B = 0, G = 0;
    for (int i = 0; i < n; ++i) {
        if (cov[i] < 0.5 - 1e-12) B |= (1ULL << i);
        else G |= (1ULL << i);
    }
    if (B == 0) return 1.0;
    if (rule == 0) {
        int mn = 1e9;
        for (int i = 0; i < n; ++i) mn = min(mn, (int)__builtin_popcountll(adj[i]));
        double res = -1;
        for (int i = 0; i < n; ++i) if ((int)__builtin_popcountll(adj[i]) == mn) res = max(res, bl[i]);
        return res;
    }
    if (rule == 1) {
        int mx = -1;
        for (int i = 0; i < n; ++i) mx = max(mx, (int)__builtin_popcountll(adj[i]));
        double res = -1;
        for (int i = 0; i < n; ++i) if ((int)__builtin_popcountll(adj[i]) == mx) res = max(res, bl[i]);
        return res;
    }
    if (rule == 2) {
        double mx = -1;
        for (int i = 0; i < n; ++i) if ((B >> i) & 1ULL) mx = max(mx, cov[i]);
        double res = -1;
        for (int i = 0; i < n; ++i) if (((B >> i) & 1ULL) && fabs(cov[i] - mx) < 1e-9) res = max(res, bl[i]);
        return res;
    }
    if (rule == 3) {
        double mn = 2.0;
        for (int i = 0; i < n; ++i) if ((G >> i) & 1ULL) mn = min(mn, cov[i]);
        double res = -1;
        for (int i = 0; i < n; ++i) if (((G >> i) & 1ULL) && fabs(cov[i] - mn) < 1e-9) res = max(res, bl[i]);
        return res;
    }
    if (rule == 4) {
        // Source SCC of T[B]: vertices reachable from nothing outside their SCC in T[B]
        // In a tournament T[B], vertex u is in source SCC iff u can reach ALL of B!
        double res = -1;
        for (int u = 0; u < n; ++u) {
            if (!((B >> u) & 1ULL)) continue;
            uint64_t vis = (1ULL << u), q = (1ULL << u);
            while (q) {
                int x = __builtin_ctzll(q); q &= q - 1;
                uint64_t nxt = (adj[x] & B) & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis == B) res = max(res, bl[u]);
        }
        return res;
    }
    if (rule == 5) {
        uint64_t KB = compute_kings(n, adj, B);
        double res = -1;
        while (KB) { int u = __builtin_ctzll(KB); KB &= KB - 1; res = max(res, bl[u]); }
        return res;
    }
    return 1.0;
}

void test_rule(int rule, const string& name) {
    mt19937_64 rng(31415 + rule * 77);
    for (int n : {7, 10, 14, 20}) {
        double best = 1e9;
        vector<uint64_t> badj(n);
        vector<double> bw(n);
        for (int r = 0; r < 20; ++r) {
            vector<uint64_t> adj(n, 0);
            vector<double> w(n, 0.0);
            int c = min(n, 3 + (int)(rng() % (n - 2)));
            for (int i = 0; i < c; ++i) w[i] = 1 + (rng() % 10);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) adj[i] |= (1ULL << j);
                    else adj[j] |= (1ULL << i);
            vector<double> cov, bl;
            eval_all_pivots(n, adj.data(), w, cov, bl);
            double cv = eval_rule(rule, n, adj.data(), cov, bl);
            if (cv < best) { best = cv; badj = adj; bw = w; }
            for (int it = 0; it < 4000 && best >= 0.499; ++it) {
                double temp = 0.05 * pow(0.01, (double)it / 4000.0);
                if (rng() % 5 < 4) {
                    int u = rng() % n, v = rng() % (n - 1);
                    if (v >= u) v++;
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    eval_all_pivots(n, adj.data(), w, cov, bl);
                    double nv = eval_rule(rule, n, adj.data(), cov, bl);
                    if (nv <= cv || uniform_real_distribution<double>(0,1)(rng) < exp(-(nv-cv)/temp)) {
                        cv = nv;
                        if (cv < best) { best = cv; badj = adj; bw = w; }
                    } else {
                        adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    }
                } else {
                    int u = rng() % n;
                    double ow = w[u];
                    double nw = (rng() % 3 == 0) ? 0.0 : (double)(1 + (rng() % 12));
                    double tot = 0; for (double x : w) tot += x;
                    if (tot - ow + nw < 0.5) continue;
                    w[u] = nw;
                    eval_all_pivots(n, adj.data(), w, cov, bl);
                    double nv = eval_rule(rule, n, adj.data(), cov, bl);
                    if (nv <= cv || uniform_real_distribution<double>(0,1)(rng) < exp(-(nv-cv)/temp)) {
                        cv = nv;
                        if (cv < best) { best = cv; badj = adj; bw = w; }
                    } else w[u] = ow;
                }
            }
            if (best < 0.499) break;
        }
        cout << "  [" << name << "] n=" << n << " min=" << fixed << setprecision(5) << best
             << (best < 0.499 ? "  <-- REFUTED!" : "  (survived)") << endl;
        if (best < 0.499) break;
    }
}

int main() {
    test_rule(0, "min |N^+(v)|");
    test_rule(1, "max |N^+(v)|");
    test_rule(2, "max cov in B");
    test_rule(3, "min cov in G");
    test_rule(4, "Source-SCC(T[B])");
    test_rule(5, "King(T[B])");
    return 0;
}
