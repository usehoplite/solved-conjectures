#include <bits/stdc++.h>
using namespace std;

// Fast exact check of Oriented A5-pruned(opt-IS) on circulant tournaments H^+
// Since H^+ is vertex-transitive and H is a tournament, EVERY nonempty IS S subseteq U is a singleton {u}!
// By symmetry, we ONLY need to check S = {0}!!
// And for uniform w, we just need the minimum |F cap Q| over all Q' in Q(D - N^+[0]) and all QKs F subseteq L_{0}(Q')!

static inline uint32_t out_mask(const uint32_t* adj, uint32_t S) {
    uint32_t res = 0;
    while (S) { int u = __builtin_ctz(S); res |= adj[u]; S &= S - 1; }
    return res;
}

void enum_qks_induced(int n, const uint32_t* adj, uint32_t sub_mask, vector<uint32_t>& out_qks, int cap = 5000) {
    int verts[24], k = 0;
    uint32_t m = sub_mask;
    while (m) { verts[k++] = __builtin_ctz(m); m &= m - 1; }
    if (k == 0) { out_qks.push_back(0); return; }
    uint32_t sub_adj[24] = {}, n2[24] = {}, undir[24] = {};
    int in_deg[24] = {};
    for (int i = 0; i < k; ++i) {
        uint32_t a = adj[verts[i]] & sub_mask;
        for (int j = 0; j < k; ++j) if ((a >> verts[j]) & 1) { sub_adj[i] |= (1u << j); in_deg[j]++; }
    }
    for (int i = 0; i < k; ++i) {
        uint32_t o = sub_adj[i], r = (1u << i) | o;
        while (o) { int j = __builtin_ctz(o); r |= sub_adj[j]; o &= o - 1; }
        n2[i] = r;
        for (int j = 0; j < k; ++j)
            if (((sub_adj[i] >> j) & 1) || ((sub_adj[j] >> i) & 1)) undir[i] |= (1u << j);
    }
    uint32_t full = (1u << k) - 1;
    int order[24]; iota(order, order + k, 0);
    sort(order, order + k, [&](int a, int b) { return in_deg[a] < in_deg[b]; });
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t dom, uint32_t forb) {
        if ((int)out_qks.size() >= cap) return;
        if (dom == full) {
            uint32_t orig = 0, c = cur;
            while (c) { int i = __builtin_ctz(c); orig |= (1u << verts[i]); c &= c - 1; }
            out_qks.push_back(orig);
            return;
        }
        if (idx == k) return;
        uint32_t rem = dom;
        for (int t = idx; t < k; ++t) { int u = order[t]; if (!((forb >> u) & 1)) rem |= n2[u]; }
        if (rem != full) return;
        int u = order[idx];
        if (!((forb >> u) & 1)) {
            dfs(idx + 1, cur | (1u << u), dom | n2[u], forb | undir[u] | (1u << u));
            if (in_deg[u] == 0) return;
        }
        dfs(idx + 1, cur, dom, forb);
    };
    dfs(0, 0, 0, 0);
}

int eval_circulant_tournament_a5(int m, const vector<int>& out_steps, int back_mask) {
    int n = 2 * m;
    uint32_t adj[24] = {};
    for (int i = 0; i < m; ++i) {
        for (int d : out_steps) adj[i] |= (1u << ((i + d) % m));
        adj[i] |= (1u << (m + i));
        for (int d = 1; d < m; ++d) {
            if ((back_mask >> (d - 1)) & 1) {
                adj[m + ((i + d) % m)] |= (1u << i);
            }
        }
    }
    uint32_t full = (1u << n) - 1;
    uint32_t Qm = ((1u << m) - 1) << m;
    uint32_t n2[24] = {};
    for (int u = 0; u < n; ++u) {
        uint32_t o = adj[u], r = (1u << u) | o;
        while (o) { int v = __builtin_ctz(o); r |= adj[v]; o &= o - 1; }
        n2[u] = r;
    }
    // Check S = {0} (all singletons are isomorphic by circulant symmetry!)
    uint32_t S = 1u;
    uint32_t H = full ^ (S | adj[0]);
    vector<uint32_t> qps;
    enum_qks_induced(n, adj, H, qps, 5000);
    int best = m;
    for (uint32_t Qp : qps) {
        uint32_t L = Qp | (S & ~out_mask(adj, Qp));
        uint32_t L_nonQ = L & ~Qm, L_Q = L & Qm;
        uint32_t base_dom = 0, t = L_nonQ;
        while (t) { int u = __builtin_ctz(t); base_dom |= n2[u]; t &= t - 1; }
        if (base_dom == full) return 0;
        int lq[24], lq_cnt = 0;
        t = L_Q;
        while (t) { int u = __builtin_ctz(t); lq[lq_cnt++] = u; t &= t - 1; }
        uint32_t need = full ^ base_dom;
        function<void(int, int, uint32_t)> dfs_pr = [&](int idx, int cnt, uint32_t dom) {
            if (cnt >= best) return;
            if ((dom & need) == need) { best = cnt; return; }
            if (idx == lq_cnt) return;
            uint32_t rem = dom;
            for (int j = idx; j < lq_cnt; ++j) rem |= n2[lq[j]];
            if ((rem & need) != need) return;
            dfs_pr(idx + 1, cnt, dom);
            dfs_pr(idx + 1, cnt + 1, dom | n2[lq[idx]]);
        };
        dfs_pr(0, 0, 0);
    }
    return best;
}

int main() {
    // 1. C7(1,2,3)^+ (all 64 back-arc masks)
    {
        int best = 0, best_m = 0;
        for (int mask = 0; mask < (1 << 6); ++mask) {
            int v = eval_circulant_tournament_a5(7, {1, 2, 3}, mask);
            if (v > best) { best = v; best_m = mask; }
            if (v * 2 > 7) cout << "!!! C7(1,2,3)^+ CE mask=" << mask << " val=" << v << "/7\n";
        }
        cout << "C7(1,2,3)^+ (all 64 masks): max = " << best << "/7 (mask=" << best_m << ")\n";
    }
    // 2. Paley_7^+ (all 64 masks)
    {
        int best = 0, best_m = 0;
        for (int mask = 0; mask < (1 << 6); ++mask) {
            int v = eval_circulant_tournament_a5(7, {1, 2, 4}, mask);
            if (v > best) { best = v; best_m = mask; }
            if (v * 2 > 7) cout << "!!! Paley_7^+ CE mask=" << mask << " val=" << v << "/7\n";
        }
        cout << "Paley_7^+ (all 64 masks): max = " << best << "/7 (mask=" << best_m << ")\n";
    }
    // 3. C9(1,2,3,4)^+ (all 256 masks)
    {
        int best = 0, best_m = 0;
        for (int mask = 0; mask < (1 << 8); ++mask) {
            int v = eval_circulant_tournament_a5(9, {1, 2, 3, 4}, mask);
            if (v > best) { best = v; best_m = mask; }
            if (v * 2 > 9) cout << "!!! C9(1,2,3,4)^+ CE mask=" << mask << " val=" << v << "/9\n";
        }
        cout << "C9(1,2,3,4)^+ (all 256 masks): max = " << best << "/9 (mask=" << best_m << ")\n";
    }
    // 4. C9(1,2,4,6)^+ (all 256 masks) - another non-isomorphic regular 9-tournament!
    {
        int best = 0, best_m = 0;
        for (int mask = 0; mask < (1 << 8); ++mask) {
            int v = eval_circulant_tournament_a5(9, {1, 2, 4, 6}, mask);
            if (v > best) { best = v; best_m = mask; }
            if (v * 2 > 9) cout << "!!! C9(1,2,4,6)^+ CE mask=" << mask << " val=" << v << "/9\n";
        }
        cout << "C9(1,2,4,6)^+ (all 256 masks): max = " << best << "/9 (mask=" << best_m << ")\n";
    }
    // 5. Paley_11^+ (all 1024 masks!)
    {
        int best = 0, best_m = 0;
        for (int mask = 0; mask < (1 << 10); ++mask) {
            int v = eval_circulant_tournament_a5(11, {1, 3, 4, 5, 9}, mask);
            if (v > best) { best = v; best_m = mask; }
            if (v * 2 > 11) {
                cout << "!!! Paley_11^+ CE mask=" << mask << " val=" << v << "/11\n";
                break;
            }
        }
        cout << "Paley_11^+ (1024 masks): max = " << best << "/11 (mask=" << best_m << ")\n";
    }
    return 0;
}
