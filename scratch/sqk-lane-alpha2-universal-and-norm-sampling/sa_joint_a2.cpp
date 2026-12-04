#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

static inline void compute_B_M(int n, const vector<u64>& adj, vector<u64>& B, vector<u64>& M, vector<u64>& in_adj) {
    u64 full = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    B.assign(n, 0); in_adj.assign(n, 0); M.assign(n, 0);
    for (int u = 0; u < n; ++u) {
        u64 m = adj[u], r = (1ULL << u) | m;
        while (m) {
            int w = __builtin_ctzll(m);
            in_adj[w] |= (1ULL << u);
            r |= adj[w];
            m &= m - 1;
        }
        B[u] = full ^ r;
    }
    for (int u = 0; u < n; ++u) M[u] = full & ~((1ULL << u) | adj[u] | in_adj[u]);
}

static inline bool has_indep3(int n, const vector<u64>& M) {
    for (int u = 0; u < n; ++u) {
        u64 mu = M[u], m = mu & ~((1ULL << (u + 1)) - 1);
        while (m) {
            int v = __builtin_ctzll(m);
            if ((mu & M[v]) & ~((1ULL << (v + 1)) - 1)) return true;
            m &= m - 1;
        }
    }
    return false;
}

struct Res {
    double ratio;
    double gap;
    int n_qks;
};

Res eval_dw(int n, const vector<u64>& adj, const vector<int>& w) {
    vector<u64> B, M, in_adj;
    compute_B_M(n, adj, B, M, in_adj);
    int W = 0, S2 = 0;
    for (int x : w) { W += x; S2 += x * x; }
    if (W == 0) return {1.0, 1.0, 0};
    int best = 0, nq = 0;
    for (int u = 0; u < n; ++u) {
        if (B[u] == 0) {
            nq++;
            u64 cm = (1ULL << u) | adj[u];
            int s = 0;
            while (cm) { s += w[__builtin_ctzll(cm)]; cm &= cm - 1; }
            if (s > best) best = s;
        }
    }
    for (int u = 0; u < n; ++u) {
        u64 m = M[u] & ~((1ULL << (u + 1)) - 1);
        while (m) {
            int v = __builtin_ctzll(m);
            if ((B[u] & B[v]) == 0) {
                nq++;
                u64 cm = (1ULL << u) | (1ULL << v) | adj[u] | adj[v];
                int s = 0;
                while (cm) { s += w[__builtin_ctzll(cm)]; cm &= cm - 1; }
                if (s > best) best = s;
            }
            m &= m - 1;
        }
    }
    double ratio = (double)best / W;
    double lb = 0.5 + 0.5 * (double)S2 / ((double)W * W);
    return {ratio, ratio - lb, nq};
}

int main() {
    mt19937_64 rng(2026120499ULL);
    for (int n : {7, 9, 12, 16}) {
        double best_gap = 1.0, best_ratio = 1.0;
        vector<u64> best_adj; vector<int> best_w;
        for (int restart = 0; restart < 20; ++restart) {
            vector<u64> adj(n, 0);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) adj[i] |= (1ULL << j);
                    else adj[j] |= (1ULL << i);
            vector<int> w(n, 0);
            for (int i = 0; i < n; ++i) w[i] = rng() % 3;
            if (accumulate(w.begin(), w.end(), 0) == 0) w[0] = 1;
            Res cur = eval_dw(n, adj, w);
            for (int step = 0; step < 15000; ++step) {
                double T = 0.05 * pow(0.005, (double)step / 15000.0);
                if ((rng() % 3) == 0) {
                    // mutate w
                    int u = rng() % n;
                    int old_w = w[u];
                    w[u] = rng() % 5;
                    if (accumulate(w.begin(), w.end(), 0) == 0) { w[u] = old_w; continue; }
                    Res r2 = eval_dw(n, adj, w);
                    if (r2.gap <= cur.gap || uniform_real_distribution<double>(0,1)(rng) < exp((cur.gap - r2.gap) / T)) {
                        cur = r2;
                    } else {
                        w[u] = old_w;
                    }
                } else {
                    // mutate edge
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    u64 ou = adj[u], ov = adj[v];
                    adj[u] &= ~(1ULL << v);
                    adj[v] &= ~(1ULL << u);
                    int mode = rng() % 4;
                    if (mode == 0) adj[u] |= (1ULL << v);
                    else if (mode == 1) adj[v] |= (1ULL << u);
                    else if (mode == 2) { adj[u] |= (1ULL << v); adj[v] |= (1ULL << u); }
                    vector<u64> B, M, in_adj;
                    compute_B_M(n, adj, B, M, in_adj);
                    if (has_indep3(n, M)) { adj[u] = ou; adj[v] = ov; continue; }
                    Res r2 = eval_dw(n, adj, w);
                    if (r2.gap <= cur.gap || uniform_real_distribution<double>(0,1)(rng) < exp((cur.gap - r2.gap) / T)) {
                        cur = r2;
                    } else {
                        adj[u] = ou; adj[v] = ov;
                    }
                }
                if (cur.gap < best_gap) {
                    best_gap = cur.gap; best_ratio = cur.ratio;
                    best_adj = adj; best_w = w;
                }
            }
        }
        cout << "n=" << n << ": best_gap=" << fixed << setprecision(6) << best_gap
             << " best_ratio=" << best_ratio << "\n";
        if (best_gap < -1e-6) {
            cout << "  FOUND STRICT GAP < 0 WITNESS at n=" << n << "!\n";
            for (int u = 0; u < n; ++u) cout << "    u=" << u << " w=" << best_w[u] << " adj=" << best_adj[u] << "\n";
        }
    }
    return 0;
}
