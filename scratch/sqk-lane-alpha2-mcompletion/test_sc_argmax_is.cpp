#include <bits/stdc++.h>
using namespace std;

// Test argmax_{S in I(D)} (w(N^+[S]), |N^{++}[S]|) on STRONGLY CONNECTED alpha<=2 digraphs
struct Digraph {
    int n;
    uint32_t out[32], in[32], adj[32];
    void init(int n_) { n = n_; for (int i = 0; i < n; i++) out[i] = in[i] = adj[i] = 0; }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        adj[u] |= (1u << v); adj[v] |= (1u << u);
    }
    bool is_alpha2() const {
        for (int i = 0; i < n; i++) {
            uint32_t non_i = ((1u << n) - 1) & ~adj[i] & ~(1u << i);
            uint32_t m = non_i & ~((1u << (i + 1)) - 1);
            while (m) {
                int j = __builtin_ctz(m); m &= m - 1;
                if (non_i & ~adj[j] & ~((1u << (j + 1)) - 1)) return false;
            }
        }
        return true;
    }
    bool is_sc() const {
        uint32_t all = (1u << n) - 1;
        // BFS from 0 in out and in
        uint32_t vis = 1, q = 1;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != all) return false;
        vis = 1; q = 1;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == all;
    }
    uint32_t npp(int u) const {
        uint32_t r = out[u] | (1u << u), o = out[u];
        while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= out[v]; }
        return r;
    }
};

int main() {
    mt19937_64 rng(98765);
    int sc_cnt = 0, fail_cnt = 0;
    for (int t = 0; t < 30000; t++) {
        int n = 5 + (t % 10);
        bool digons = (t % 2 == 1);
        Digraph D; D.init(n);
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            int r = rng() % (digons ? 3 : 2);
            if (r == 0) D.add_arc(i, j);
            else if (r == 1) D.add_arc(j, i);
            else { D.add_arc(i, j); D.add_arc(j, i); }
        }
        for (int k = 0; k < n * 3; k++) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            Digraph D2 = D;
            D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
            D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
            D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
            if (D2.is_alpha2()) D = D2;
        }
        if (!D.is_sc()) continue;
        sc_cnt++;
        vector<double> w(n);
        double sw = 0;
        for (int i = 0; i < n; i++) { w[i] = (rng() % 100) + 1; sw += w[i]; }
        for (int i = 0; i < n; i++) w[i] /= sw;

        uint32_t all = (1u << n) - 1;
        uint32_t np[32], npl[32];
        for (int u = 0; u < n; u++) { np[u] = D.npp(u); npl[u] = D.out[u] | (1u << u); }
        auto weight = [&](uint32_t mask) {
            double s = 0;
            while (mask) { s += w[__builtin_ctz(mask)]; mask &= mask - 1; }
            return s;
        };
        double best_w = -1; int best_npp = -1;
        for (int u = 0; u < n; u++) {
            double wu = weight(npl[u]); int nu = __builtin_popcount(np[u]);
            if (wu > best_w + 1e-12 || (fabs(wu - best_w) <= 1e-12 && nu > best_npp)) { best_w = wu; best_npp = nu; }
            uint32_t m = (all & ~D.adj[u]) & ~((1u << (u + 1)) - 1);
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                double wuv = weight(npl[u] | npl[v]); int nuv = __builtin_popcount(np[u] | np[v]);
                if (wuv > best_w + 1e-12 || (fabs(wuv - best_w) <= 1e-12 && nuv > best_npp)) { best_w = wuv; best_npp = nuv; }
            }
        }
        if (best_npp < n) fail_cnt++;
    }
    cout << "SC alpha<=2 (n=5..14): sc_cnt=" << sc_cnt << " argmax_IS_fail=" << fail_cnt << "\n";
    return 0;
}
