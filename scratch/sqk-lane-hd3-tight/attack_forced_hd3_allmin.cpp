#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, inn;
};

bool is_sf(const Digraph &D) {
    for (int i = 0; i < D.n; i++) if (D.inn[i] == 0) return false;
    return true;
}

vector<uint64_t> get_qks(const Digraph &D, int limit = 15000) {
    int n = D.n;
    uint64_t all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    vector<uint64_t> r2(n), adj(n);
    for (int i = 0; i < n; i++) {
        uint64_t r = (1ULL << i) | D.out[i], o = D.out[i];
        while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
        adj[i] = (1ULL << i) | D.out[i] | D.inn[i];
    }
    vector<uint64_t> qks;
    auto dfs = [&](auto &self, int v, uint64_t cur, uint64_t cov, uint64_t avail) -> void {
        if ((int)qks.size() >= limit) return;
        if (cov == all) qks.push_back(cur);
        if (v >= n) return;
        uint64_t rem = avail & (~((1ULL << v) - 1));
        if (cov != all) {
            uint64_t mc = cov, t = rem;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= r2[u]; }
            if (mc != all) return;
        }
        if (!rem) return;
        int u = __builtin_ctzll(rem);
        self(self, u + 1, cur | (1ULL << u), cov | r2[u], avail & ~adj[u]);
        self(self, u + 1, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, all);
    return qks;
}

int max_matching(int n, uint64_t left_mask, uint64_t right_mask, const vector<uint64_t> &adj) {
    int mr[64];
    memset(mr, -1, sizeof(mr));
    auto aug = [&](auto &self, int u, uint64_t &vis) -> bool {
        uint64_t cand = adj[u] & right_mask & ~vis;
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= cand - 1;
            vis |= (1ULL << v);
            if (mr[v] == -1 || self(self, mr[v], vis)) { mr[v] = u; return true; }
        }
        return false;
    };
    int m = 0;
    uint64_t lm = left_mask;
    while (lm) {
        int u = __builtin_ctzll(lm); lm &= lm - 1;
        uint64_t vis = 0;
        if (aug(aug, u, vis)) m++;
    }
    return m;
}

// Fix core H on h vertices {0..h-1}, and attach m leaves {h..h+m-1} to vertex 0.
// Notice: ANY QK of D = H + L_0 is either:
//  - Q of H with 0 in Q U N+(Q) (size |Q|), OR
//  - Q of H with 0 not in Q U N+(Q) PLUS all m leaves L_0 (size |Q| + m)!
// We want a QK Q of H with 0 not in Q U N+(Q) such that:
//  (1) |Q| + m == min_qk(D), AND
//  (2) |N^{<=3}_undir(L_0) \ (Q U L_0)| < m (or b1f2 < m)!
// Note: N^{<=3}_undir(L_0) = N^{<=2}_undir(0) in H (including 0)!
// And b1f2(L_0) = ({0} U N+(0) U N+2(0)) in H!
// SO WE DON'T EVEN NEED TO ENUMERATE LEAVES!! Everything is computed on H (size h)!!

int main() {
    mt19937 rng(20261204);
    cout << "=== Fast Core Search for Hd3_allmin & b1f2_allmin FAIL (via L_0 attached to v=0) ===" << endl;
    for (int h = 6; h <= 12; h++) {
        bool found_hd3 = false, found_b1f2 = false;
        int best_hd3_gap = -999, best_b1f2_gap = -999; // want > 0: m - |nb \ Q| > 0 while |Q|+m <= min_other
        for (int restart = 0; restart < 80 && !found_hd3; restart++) {
            Digraph H{h, vector<uint64_t>(h, 0), vector<uint64_t>(h, 0)};
            for (int v = 0; v < h; v++) {
                int u = rng() % h; while (u == v) u = rng() % h;
                H.out[u] |= 1ULL << v; H.inn[v] |= 1ULL << u;
            }
            int extra = rng() % (2 * h);
            for (int e = 0; e < extra; e++) {
                int u = rng() % h, v = rng() % h;
                if (u != v) { H.out[u] |= 1ULL << v; H.inn[v] |= 1ULL << u; }
            }

            auto eval = [&](const Digraph &G) -> pair<int,int> {
                auto qks = get_qks(G, 10000);
                if (qks.empty() || (int)qks.size() >= 10000) return {-999, -999};
                vector<uint64_t> undir(h);
                for (int i = 0; i < h; i++) undir[i] = G.out[i] | G.inn[i];
                // Compute N^{<=2}_undir[0] (which is N^{<=3}_undir(L_0) in D!)
                uint64_t d2_0 = (1ULL << 0) | undir[0];
                uint64_t t = undir[0];
                while (t) { int j = __builtin_ctzll(t); t &= t - 1; d2_0 |= undir[j]; }
                // Compute b1f2(L_0) = {0} U N+(0) U N+2(0)
                uint64_t bf_0 = (1ULL << 0) | G.out[0];
                t = G.out[0];
                while (t) { int j = __builtin_ctzll(t); t &= t - 1; bf_0 |= G.out[j]; }

                int min_dom0 = 999; // min |Q| among QKs that 1-dominate 0
                for (uint64_t q : qks) {
                    uint64_t d1 = q, tt = q;
                    while (tt) { int u = __builtin_ctzll(tt); tt &= tt - 1; d1 |= G.out[u]; }
                    if (d1 & 1ULL) min_dom0 = min(min_dom0, __builtin_popcountll(q));
                }
                int max_hd3_gap = -999, max_bf_gap = -999;
                for (uint64_t q : qks) {
                    uint64_t d1 = q, tt = q;
                    while (tt) { int u = __builtin_ctzll(tt); tt &= tt - 1; d1 |= G.out[u]; }
                    if (d1 & 1ULL) continue; // 0 is 1-dominated, so L_0 not in Q'
                    int sz = __builtin_popcountll(q);
                    // Largest m such that Q U L_0 is STILL a min QK: sz + m <= min_dom0 => m_max = min_dom0 - sz
                    int m_max = min_dom0 - sz;
                    if (m_max <= 0) continue;
                    int nb_hd3 = __builtin_popcountll(d2_0 & ~q);
                    int nb_bf = __builtin_popcountll(bf_0 & ~q);
                    max_hd3_gap = max(max_hd3_gap, m_max - nb_hd3);
                    max_bf_gap = max(max_bf_gap, m_max - nb_bf);
                }
                return {max_hd3_gap, max_bf_gap};
            };

            auto cur = eval(H);
            int cur_sc = max(cur.first, cur.second);
            for (int step = 0; step < 500 && !found_hd3; step++) {
                Digraph H2 = H;
                int u = rng() % h, v = rng() % h;
                if (u == v) continue;
                if ((H2.out[u] >> v) & 1) { H2.out[u] &= ~(1ULL << v); H2.inn[v] &= ~(1ULL << u); }
                else { H2.out[u] |= (1ULL << v); H2.inn[v] |= (1ULL << u); }
                if (!is_sf(H2)) continue;
                auto r2 = eval(H2);
                if (r2.first > best_hd3_gap) best_hd3_gap = r2.first;
                if (r2.second > best_b1f2_gap) best_b1f2_gap = r2.second;
                if (r2.first > 0 && !found_hd3) {
                    found_hd3 = true;
                    cout << "  [!!!] FOUND Hd3_allmin FAIL at h=" << h << " gap=" << r2.first << "!\n  out=[";
                    for (int i = 0; i < h; i++) cout << H2.out[i] << (i + 1 < h ? "," : "");
                    cout << "]\n";
                }
                if (r2.second > 0 && !found_b1f2) {
                    found_b1f2 = true;
                    cout << "  [!!!] FOUND b1f2_allmin FAIL at h=" << h << " gap=" << r2.second << "!\n  out=[";
                    for (int i = 0; i < h; i++) cout << H2.out[i] << (i + 1 < h ? "," : "");
                    cout << "]\n";
                }
                int sc2 = max(r2.first, r2.second);
                if (sc2 >= cur_sc || (rng() % 100 < 10)) { H = H2; cur = r2; cur_sc = sc2; }
            }
        }
        cout << "  h=" << h << ": best_hd3_gap=" << best_hd3_gap << " best_b1f2_gap=" << best_b1f2_gap << endl;
    }
    return 0;
}
