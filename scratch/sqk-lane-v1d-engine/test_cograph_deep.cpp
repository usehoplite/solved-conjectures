#include <bits/stdc++.h>
using namespace std;

// Generate random cograph of size n
vector<uint32_t> gen_cograph(int n, mt19937& rng, double p_join, double p_digon) {
    if (n == 1) return {0};
    int k = 1 + (rng() % (n - 1));
    auto g1 = gen_cograph(k, rng, p_join, p_digon);
    auto g2 = gen_cograph(n - k, rng, p_join, p_digon);
    vector<uint32_t> out(n, 0);
    for (int u = 0; u < k; u++) out[u] = g1[u];
    for (int u = 0; u < n - k; u++) out[k + u] = g2[u] << k;
    uniform_real_distribution<double> U(0.0, 1.0);
    if (U(rng) < p_join) {
        double p_fwd = 0.15 + 0.7 * U(rng);
        for (int u = 0; u < k; u++) {
            for (int v = k; v < n; v++) {
                double r = U(rng);
                if (r < p_digon) {
                    out[u] |= (1u << v);
                    out[v] |= (1u << u);
                } else if (r < p_digon + (1.0 - p_digon) * p_fwd) {
                    out[u] |= (1u << v);
                } else {
                    out[v] |= (1u << u);
                }
            }
        }
    }
    return out;
}

bool is_sf(int n, const vector<uint32_t>& out) {
    uint32_t has = 0;
    for (int u = 0; u < n; u++) has |= out[u];
    return has == ((1u << n) - 1);
}

int min_v1d_qk_size(int n, const vector<uint32_t>& out, int t, int cutoff) {
    vector<uint32_t> in_m(n, 0);
    for (int u = 0; u < n; u++) {
        uint32_t m = out[u];
        while (m) { int v = __builtin_ctz(m); in_m[v] |= (1u << u); m &= m - 1; }
    }
    vector<uint32_t> adj(n), r2(n);
    for (int u = 0; u < n; u++) {
        adj[u] = out[u] | in_m[u] | (1u << u);
        uint32_t d1 = out[u], d2 = 0, mm = d1;
        while (mm) { int v = __builtin_ctz(mm); d2 |= out[v]; mm &= mm - 1; }
        r2[u] = (1u << u) | d1 | d2;
    }
    uint32_t full = (1u << n) - 1;
    uint32_t in_t = in_m[t] | (1u << t);
    int best = cutoff + 1;

    auto dfs = [&](auto& self, uint32_t forb, uint32_t cov, int sz) -> void {
        if (sz >= best) return;
        if (cov == full) { best = sz; return; }
        uint32_t uncov = full & ~cov;
        int best_cnt = 100;
        uint32_t best_cands = 0;
        uint32_t mm = uncov;
        while (mm) {
            int u = __builtin_ctz(mm);
            uint32_t cands = 0, av = full & ~forb;
            int cnt = 0;
            while (av) {
                int w = __builtin_ctz(av);
                if ((r2[w] >> u) & 1) {
                    cands |= (1u << w);
                    cnt++;
                    if (cnt >= best_cnt) break;
                }
                av &= av - 1;
            }
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
            mm &= mm - 1;
        }
        uint32_t c = best_cands;
        while (c) {
            int w = __builtin_ctz(c);
            self(self, forb | adj[w], cov | r2[w], sz + 1);
            c &= c - 1;
        }
    };

    uint32_t m = in_t;
    while (m) {
        int v = __builtin_ctz(m);
        dfs(dfs, adj[v], r2[v], 1);
        m &= m - 1;
    }
    return best;
}

int main() {
    mt19937 rng(777);
    int total_joins = 0, fails = 0, max_join_v1d = 0;
    for (int trial = 0; trial < 20000; trial++) {
        int n1 = 3 + (rng() % 9); // 3..11
        int n2 = 1 + (rng() % min(n1, 16 - n1));
        int n = n1 + n2;
        auto g1 = gen_cograph(n1, rng, 0.35, 0.15);
        auto g2 = gen_cograph(n2, rng, 0.5, 0.15);
        vector<uint32_t> out(n, 0);
        for (int u = 0; u < n1; u++) out[u] = g1[u];
        for (int u = 0; u < n2; u++) out[n1 + u] = g2[u] << n1;
        uniform_real_distribution<double> U(0.0, 1.0);
        double p_dig = (rng() % 3 == 0) ? 0.0 : 0.15;
        double p_fwd = 0.1 + 0.8 * U(rng);
        for (int u = 0; u < n1; u++) {
            for (int v = n1; v < n; v++) {
                double r = U(rng);
                if (r < p_dig) { out[u] |= (1u << v); out[v] |= (1u << u); }
                else if (r < p_dig + (1.0 - p_dig) * p_fwd) out[u] |= (1u << v);
                else out[v] |= (1u << u);
            }
        }
        if (!is_sf(n, out)) continue;
        total_joins++;
        for (int t = 0; t < n; t++) {
            int mn = min_v1d_qk_size(n, out, t, n / 2 + 1);
            if (mn > max_join_v1d) max_join_v1d = mn;
            if (mn > n / 2) {
                fails++;
                cout << "FAIL cograph join! n=" << n << " n1=" << n1 << " n2=" << n2 << " t=" << t << " mn=" << mn << "\n";
                return 0;
            }
        }
    }
    cout << "Tested " << total_joins << " source-free cograph joins (n=4..16): fails=" << fails << ", max min_v1d = " << max_join_v1d << "\n";
    return 0;
}
