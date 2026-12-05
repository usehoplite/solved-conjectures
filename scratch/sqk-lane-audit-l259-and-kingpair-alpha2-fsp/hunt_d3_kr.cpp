#include <bits/stdc++.h>
using namespace std;

static bool is_sc(const vector<uint32_t>& adj, int n) {
    uint32_t full = (1u << n) - 1u;
    for (int s = 0; s < n; ++s) {
        uint32_t seen = 1u << s, frontier = 1u << s;
        while (frontier) {
            uint32_t next = 0;
            while (frontier) { int u = __builtin_ctz(frontier); frontier &= frontier - 1; next |= adj[u]; }
            frontier = next & ~seen; seen |= frontier;
        }
        if (seen != full) return false;
    }
    return true;
}

static bool check_d3_tf(const vector<uint32_t>& adj, int n, vector<uint32_t>& gbar) {
    uint32_t full = (1u << n) - 1u;
    gbar.assign(n, 0);
    for (int i = 0; i < n; ++i) {
        uint32_t sym = adj[i];
        for (int j = 0; j < n; ++j) if ((adj[j] >> i) & 1u) sym |= (1u << j);
        gbar[i] = (full ^ sym) & ~(1u << i);
        if (__builtin_popcount(gbar[i]) > 3) return false;
    }
    for (int i = 0; i < n; ++i) {
        uint32_t m = gbar[i];
        while (m) {
            int j = __builtin_ctz(m); m &= m - 1;
            if (j > i && (gbar[i] & gbar[j])) return false;
        }
    }
    return true;
}

int main() {
    mt19937_64 rng(20260003ULL);
    int total_non_qk = 0, total_kr_fail = 0, total_all3_qk_fail = 0, total_some_not_qk = 0;
    double min_best_kr_qk = 1.0;

    for (int n : {7, 8, 9, 10, 11}) {
        for (int trial = 0; trial < 20000; ++trial) {
            // Construct Gbar with Delta <= 3, N_Gbar(0) = {1,2,3}, 1->2->3->1, 0->4, 4->{1,2,3}
            vector<uint32_t> gbar(n, 0);
            vector<int> deg(n, 0);
            for (int b = 1; b <= 3; ++b) {
                gbar[0] |= (1u << b); gbar[b] |= (1u << 0);
                deg[0]++; deg[b]++;
            }
            // Add random Gbar edges among 1..n-1 (not inside {1,2,3}, not touching 4-{1,2,3})
            for (int e = 0; e < 3 * n; ++e) {
                int u = 1 + rng() % (n - 1), v = 1 + rng() % (n - 1);
                if (u == v || ((gbar[u] >> v) & 1u)) continue;
                if (u <= 3 && v <= 3) continue;
                if ((u == 4 && v <= 3) || (v == 4 && u <= 3)) continue;
                if (deg[u] < 3 && deg[v] < 3 && (gbar[u] & gbar[v]) == 0) {
                    gbar[u] |= (1u << v); gbar[v] |= (1u << u);
                    deg[u]++; deg[v]++;
                }
            }
            vector<uint32_t> adj(n, 0);
            adj[1] |= (1u << 2); adj[2] |= (1u << 3); adj[3] |= (1u << 1);
            adj[0] |= (1u << 4);
            adj[4] |= (1u << 1) | (1u << 2) | (1u << 3);
            // For vertices 5..n-1: force 4 not to 2-cover 0
            // Put vertices 5..k in M^- (v -> 0, v -> 4) and k+1..n-1 in N^+(0) (0 -> v, 4 -> v)
            int k = 5 + (rng() % max(1, n - 5));
            for (int v = 5; v < n; ++v) {
                if (v < k) {
                    if (!((gbar[v] >> 0) & 1u)) adj[v] |= (1u << 0);
                    if (!((gbar[v] >> 4) & 1u)) adj[v] |= (1u << 4);
                } else {
                    if (!((gbar[0] >> v) & 1u)) adj[0] |= (1u << v);
                    if (!((gbar[4] >> v) & 1u)) adj[4] |= (1u << v);
                }
            }
            // Remaining pairs randomly oriented
            for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) {
                if (((gbar[i] >> j) & 1u) || ((adj[i] >> j) & 1u) || ((adj[j] >> i) & 1u)) continue;
                if (rng() & 1) adj[i] |= (1u << j); else adj[j] |= (1u << i);
            }
            if (!is_sc(adj, n)) continue;

            // Precompute n1, n2
            uint32_t full = (1u << n) - 1u;
            vector<uint32_t> n1(n), n2(n);
            for (int i = 0; i < n; ++i) {
                n1[i] = (1u << i) | adj[i];
                uint32_t m2 = n1[i], t = adj[i];
                while (t) { int u = __builtin_ctz(t); t &= t - 1; m2 |= adj[u]; }
                n2[i] = m2;
            }
            // Check if (4,) doesn't cover 0
            if ((n2[4] >> 0) & 1u) continue;

            // Try weights: mostly on B={1,2,3} and M^-={5..k-1} and A={k..n-1}
            vector<double> w(n, 0.0);
            double wb = 0.5 + 0.3 * ((double)(rng() % 100) / 100.0);
            double wm = (1.0 - wb) * ((double)(rng() % 101) / 100.0);
            double wa = 1.0 - wb - wm;
            w[1] = w[2] = w[3] = wb / 3.0;
            if (k > 5) for (int v = 5; v < k; ++v) w[v] = wm / (k - 5);
            else wa += wm;
            if (k < n) for (int v = k; v < n; ++v) w[v] = wa / (n - k);
            else { w[1] += wa/3; w[2] += wa/3; w[3] += wa/3; }

            auto cov = [&](uint32_t mask) {
                double s = 0; while (mask) { int u = __builtin_ctz(mask); mask &= mask - 1; s += w[u]; } return s;
            };
            double best_is = -1.0;
            bool best_is_qk = false;
            for (int i = 0; i < n; ++i) {
                double c = cov(n1[i]);
                if (c > best_is + 1e-12) { best_is = c; best_is_qk = (n2[i] == full); }
                else if (fabs(c - best_is) <= 1e-12 && n2[i] == full) best_is_qk = true;
            }
            for (int i = 0; i < n; ++i) {
                uint32_t m = gbar[i] >> (i + 1);
                while (m) {
                    int j = i + 1 + __builtin_ctz(m); m &= m - 1;
                    double c = cov(n1[i] | n1[j]);
                    bool qk = ((n2[i] | n2[j]) == full);
                    if (c > best_is + 1e-12) { best_is = c; best_is_qk = qk; }
                    else if (fabs(c - best_is) <= 1e-12 && qk) best_is_qk = true;
                }
            }
            if (best_is_qk || fabs(cov(n1[4]) - best_is) > 1e-9) continue;
            total_non_qk++;
            int qk_cnt = 0;
            double best_kr = -1.0;
            for (int b = 1; b <= 3; ++b) {
                if ((n2[0] | n2[b]) == full) {
                    qk_cnt++;
                    best_kr = max(best_kr, cov(n1[0] | n1[b]));
                }
            }
            if (qk_cnt < 3) total_some_not_qk++;
            if (best_kr < min_best_kr_qk) min_best_kr_qk = best_kr;
            if (best_kr < 0.5 - 1e-9) {
                total_kr_fail++;
                if (qk_cnt == 3) total_all3_qk_fail++;
                if (total_kr_fail <= 3) {
                    cout << "D<=3 KR FAIL! n=" << n << " qk_cnt=" << qk_cnt << " best_kr=" << best_kr << " adj=[";
                    for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 < n ? "," : "");
                    cout << "]\n";
                }
            }
        }
    }
    cout << "Delta<=3 targeted hunt: total_non_qk=" << total_non_qk
         << " some_not_qk=" << total_some_not_qk
         << " kr_fail(<1/2)=" << total_kr_fail
         << " all3_qk_fail=" << total_all3_qk_fail
         << " min_best_kr_qk=" << min_best_kr_qk << "\n";
    return 0;
}
