#include <bits/stdc++.h>
using namespace std;

// Fast bitset QK enumeration for n <= 16
int N;
uint32_t adj[16], undir[16], reach2[16], all_mask;
vector<uint32_t> qks;

void dfs_qk(int idx, uint32_t cur, int sz, int max_sz, uint32_t forb, uint32_t cov) {
    if (cov == all_mask) {
        qks.push_back(cur);
        return;
    }
    if (sz == max_sz) return;
    uint32_t rem = cov;
    for (int v = idx; v < N; v++) {
        if (!((forb >> v) & 1)) rem |= reach2[v];
    }
    if (rem != all_mask) return;
    for (int v = idx; v < N; v++) {
        if ((forb >> v) & 1) continue;
        dfs_qk(v + 1, cur | (1U << v), sz + 1, max_sz,
               forb | (1U << v) | undir[v], cov | reach2[v]);
    }
}

bool has_qk_containing_c(int c) {
    // Check if there exists ANY QK (of any size) containing c!
    // c is in Q => forb = (1<<c) | undir[c], cov = reach2[c].
    uint32_t forb = (1U << c) | undir[c];
    uint32_t cov = reach2[c];
    // Quick DFS for existence
    function<bool(int, uint32_t, uint32_t)> ex = [&](int idx, uint32_t fb, uint32_t cv) -> bool {
        if (cv == all_mask) return true;
        uint32_t rem = cv;
        for (int v = idx; v < N; v++) if (!((fb >> v) & 1)) rem |= reach2[v];
        if (rem != all_mask) return false;
        for (int v = idx; v < N; v++) {
            if ((fb >> v) & 1) continue;
            if (ex(v + 1, fb | (1U << v) | undir[v], cv | reach2[v])) return true;
        }
        return false;
    };
    return ex(0, forb, cov);
}

int min_qk_containing_c(int c) {
    uint32_t forb = (1U << c) | undir[c];
    uint32_t cov = reach2[c];
    int best = 999;
    function<void(int, int, uint32_t, uint32_t)> dfs = [&](int idx, int sz, uint32_t fb, uint32_t cv) {
        if (sz >= best) return;
        if (cv == all_mask) { best = sz; return; }
        uint32_t rem = cv;
        for (int v = idx; v < N; v++) if (!((fb >> v) & 1)) rem |= reach2[v];
        if (rem != all_mask) return;
        for (int v = idx; v < N; v++) {
            if ((fb >> v) & 1) continue;
            dfs(v + 1, sz + 1, fb | (1U << v) | undir[v], cv | reach2[v]);
        }
    };
    dfs(0, 1, forb, cov);
    return best;
}

void prep() {
    all_mask = (1U << N) - 1;
    for (int u = 0; u < N; u++) undir[u] = 0;
    for (int u = 0; u < N; u++) {
        uint32_t r = (1U << u) | adj[u];
        uint32_t o = adj[u];
        while (o) {
            int v = __builtin_ctz(o);
            o &= o - 1;
            r |= adj[v];
            undir[u] |= (1U << v);
            undir[v] |= (1U << u);
        }
        reach2[u] = r;
    }
}

int dist_to_c(uint32_t q, int c) {
    if ((q >> c) & 1) return 0;
    uint32_t m = q;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        if ((adj[u] >> c) & 1) return 1;
    }
    return 2;
}

int main() {
    mt19937 rng(2026);
    for (int n = 4; n <= 11; n++) {
        N = n;
        int trials = (n <= 8) ? 20000 : (n <= 10 ? 10000 : 4000);
        int cnt_all0 = 0, cnt_all0_with_Q1pp = 0;
        int cnt_all2 = 0, cnt_all2_hit = 0, cnt_all2_hit_with_c = 0;
        int cnt_all2_tight_even = 0;
        bool printed_hit_c = false;
        for (int t = 0; t < trials; t++) {
            for (int u = 0; u < n; u++) adj[u] = 0;
            // Generate random source-free oriented digraph (mix of sink-free and with sinks)
            int mode = t % 3;
            if (mode == 0) {
                // Cycle + random arcs
                for (int i = 0; i < n; i++) adj[i] |= (1U << ((i + 1) % n));
            } else if (mode == 1) {
                // Small cycle k (3..n) + tree of sinks/branches
                int k = 3 + (rng() % (n - 2));
                for (int i = 0; i < k; i++) adj[i] |= (1U << ((i + 1) % k));
                for (int v = k; v < n; v++) {
                    int u = rng() % v;
                    adj[u] |= (1U << v);
                }
            } else {
                // Two cycles or hub + sinks
                int k = 3;
                for (int i = 0; i < k; i++) adj[i] |= (1U << ((i + 1) % k));
                for (int v = k; v < n; v++) {
                    int u = (rng() % 2 == 0) ? (rng() % k) : (rng() % v);
                    adj[u] |= (1U << v);
                }
            }
            double p = (rng() % 50) / 100.0;
            if (mode == 2) p *= 0.3;
            for (int u = 0; u < n; u++) {
                for (int v = u + 1; v < n; v++) {
                    if (((adj[u] >> v) & 1) || ((adj[v] >> u) & 1)) continue;
                    if ((rng() % 1000) < (int)(p * 1000)) {
                        if (rng() & 1) adj[u] |= (1U << v);
                        else adj[v] |= (1U << u);
                    }
                }
            }
            prep();
            qks.clear();
            dfs_qk(0, 0, 0, n / 2, 0, 0);
            if (qks.empty()) {
                cout << "SQK CE at n=" << n << "!\n";
                return 0;
            }
            for (int c = 0; c < n; c++) {
                bool has0 = false, has1 = false, has2 = false;
                bool all_hit = true;
                bool all_tight = true;
                for (uint32_t q : qks) {
                    int d = dist_to_c(q, c);
                    if (d == 0) has0 = true;
                    else if (d == 1) has1 = true;
                    else has2 = true;
                    if ((q & adj[c]) == 0) all_hit = false;
                    if (__builtin_popcount(q) < n / 2) all_tight = false;
                }
                if (has0 && !has1 && !has2) {
                    cnt_all0++;
                    // Check if there exists independent Q1'' in V \ N^+[c] of size <= n/2 - 2
                    // hitting N^-(c) and 2-reaching V \ reach2[c]
                    if (n >= 6) {
                        uint32_t in_c = 0;
                        for (int u = 0; u < n; u++) if ((adj[u] >> c) & 1) in_c |= (1U << u);
                        uint32_t allowed = all_mask & ~((1U << c) | adj[c]);
                        uint32_t need = all_mask & ~reach2[c];
                        function<bool(int, int, uint32_t, uint32_t, bool)> ex1 = [&](int idx, int sz, uint32_t fb, uint32_t cv, bool hit_in) -> bool {
                            if ((cv & need) == need && hit_in) return true;
                            if (sz == n / 2 - 2) return false;
                            for (int v = idx; v < n; v++) {
                                if (!((allowed >> v) & 1) || ((fb >> v) & 1)) continue;
                                if (ex1(v + 1, sz + 1, fb | (1U << v) | undir[v], cv | reach2[v], hit_in || ((in_c >> v) & 1)))
                                    return true;
                            }
                            return false;
                        };
                        if (ex1(0, 0, 0, 0, false)) cnt_all0_with_Q1pp++;
                    }
                }
                if (!has0 && !has1 && has2) {
                    cnt_all2++;
                    if (n % 2 == 0 && all_tight) cnt_all2_tight_even++;
                    if (all_hit) {
                        cnt_all2_hit++;
                        if (has_qk_containing_c(c)) {
                            cnt_all2_hit_with_c++;
                            if (!printed_hit_c) {
                                printed_hit_c = true;
                                int mc = min_qk_containing_c(c);
                                cout << "  [FOUND all_dist2_hit_N+ WITH QK containing c!] n=" << n
                                     << " c=" << c << " min_qk_with_c=" << mc << " #small_qks=" << qks.size() << "\n    adj:";
                                for (int u = 0; u < n; u++) cout << " " << adj[u];
                                cout << "\n";
                            }
                        }
                    }
                }
            }
        }
        cout << "n=" << n << ": all0=" << cnt_all0 << " (with_Q1''=" << cnt_all0_with_Q1pp << ")"
             << ", all2=" << cnt_all2 << ", all2_hitN+=" << cnt_all2_hit
             << " (with_QK_c=" << cnt_all2_hit_with_c << ")"
             << ", all2_tight_even=" << cnt_all2_tight_even << "\n";
    }
    return 0;
}
