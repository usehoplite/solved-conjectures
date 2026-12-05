#include <bits/stdc++.h>
using namespace std;

static uint32_t closed_out(const vector<uint32_t> &adj, uint32_t mask, uint32_t sub) {
    uint32_t r = mask, m = mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= (adj[u] & sub); }
    return r;
}

static uint32_t two_out(const vector<uint32_t> &adj, uint32_t mask, uint32_t sub) {
    uint32_t c1 = closed_out(adj, mask, sub);
    uint32_t r = c1, m = c1;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= (adj[u] & sub); }
    return r;
}

static uint32_t find_out_kernel(const vector<uint32_t> &adj, uint32_t sub) {
    if (sub == 0) return 0;
    vector<int> verts;
    uint32_t m = sub;
    while (m) { verts.push_back(__builtin_ctz(m)); m &= m - 1; }
    uint32_t ans = 0;
    function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t chosen, uint32_t cov) -> bool {
        if (cov == sub) { ans = chosen; return true; }
        uint32_t uncov = sub & ~cov;
        int u = __builtin_ctz(uncov);
        uint32_t cand = (1u << u);
        for (int v : verts) if ((adj[v] >> u) & 1) cand |= (1u << v);
        uint32_t bad = 0, ch = chosen;
        while (ch) {
            int c = __builtin_ctz(ch); ch &= ch - 1;
            bad |= adj[c];
            for (int v : verts) if ((adj[v] >> c) & 1) bad |= (1u << v);
        }
        cand &= ~bad;
        while (cand) {
            int v = __builtin_ctz(cand); cand &= cand - 1;
            if (dfs(chosen | (1u << v), cov | (1u << v) | (adj[v] & sub))) return true;
        }
        return false;
    };
    if (dfs(0, 0)) return ans;
    return 0;
}

// Result: 0=direct, 1=drop, 2=closed, 3=no_ok, 4=cycle
static int run_iter_bwd(int n, const vector<uint32_t> &adj, uint32_t Qw) {
    uint32_t full = (1u << n) - 1;
    uint32_t U = full & ~two_out(adj, Qw, full);
    if (U == 0) return 0;
    uint32_t M = find_out_kernel(adj, U);
    if (M == 0) return 3;
    uint32_t M_out = 0, tm = M;
    while (tm) { int u = __builtin_ctz(tm); tm &= tm - 1; M_out |= adj[u]; }
    uint32_t B = Qw & M_out;
    if (B == 0) return 0;
    uint32_t Q = (Qw & ~B) | M;
    if (two_out(adj, Q, full) == full) return 1;

    uint32_t seen[24];
    int nseen = 0;
    seen[nseen++] = Q;
    for (int step = 0; step < 20; step++) {
        uint32_t c1 = closed_out(adj, Q, full);
        uint32_t c2 = two_out(adj, Q, full);
        uint32_t Ut = full & ~c2;
        if (Ut == 0) return 2;
        uint32_t layer2 = c2 & ~c1;
        uint32_t Yt = 0, ly = layer2;
        while (ly) {
            int y = __builtin_ctz(ly); ly &= ly - 1;
            if (adj[y] & Ut) Yt |= (1u << y);
        }
        uint32_t Kt = find_out_kernel(adj, Yt);
        if (Kt == 0) return 3;
        uint32_t K_out = 0, tk = Kt;
        while (tk) { int u = __builtin_ctz(tk); tk &= tk - 1; K_out |= adj[u]; }
        uint32_t Ct = Q & K_out;
        uint32_t Qnext = (Q & ~Ct) | Kt;
        for (int i = 0; i < nseen; i++) if (seen[i] == Qnext) return 4;
        seen[nseen++] = Qnext;
        Q = Qnext;
    }
    return 4;
}

int main() {
    mt19937_64 rng(123456789ULL);
    long long sp_pairs_checked = 0, both_blocked = 0, one_fail = 0, two_fail = 0;
    long long cyc = 0, nook = 0;

    // Focus on n=8..12, r_sz=2..3 (so M0 and M1 can be disjoint and BOTH sides blocked!)
    // Note: when r_sz=1 (R={r}), M0 and M1 are DISJOINT, so at most ONE side can have M_i != empty!
    // WHOA!! When |R| == 1, M0 and M1 CANNOT both be non-empty! So r_sz >= 2 is NECESSARY for both-blocked!
    for (int trial = 0; trial < 400000; trial++) {
        int n = 8 + (trial % 5); // 8..12
        int r_sz = 2 + (trial % 2); // 2 or 3
        int w_sz = n - r_sz;
        int w0 = w_sz / 2;
        vector<uint32_t> adj(n, 0);
        int p_in = 15 + (rng() % 30);
        int p_cross = 15 + (rng() % 30);
        // Sparse W->R so BOTH sides miss vertices in R! Dense R->W so BOTH sides get blocked!
        int p_wr = 5 + (rng() % 18);
        int p_rw = 25 + (rng() % 45);

        for (int i = 0; i < w0; i++)
            for (int j = i + 1; j < w0; j++)
                if ((int)(rng() % 100) < p_in) adj[i] |= (1u << j);
        for (int i = w0; i < w_sz; i++)
            for (int j = i + 1; j < w_sz; j++)
                if ((int)(rng() % 100) < p_in) adj[i] |= (1u << j);
        for (int i = w_sz; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if ((int)(rng() % 100) < p_in) adj[i] |= (1u << j);
        for (int i = 0; i < w0; i++)
            for (int j = w0; j < w_sz; j++) {
                if ((int)(rng() % 100) < p_cross) adj[i] |= (1u << j);
                if ((int)(rng() % 100) < p_cross) adj[j] |= (1u << i);
            }
        uint32_t Wmask = (1u << w_sz) - 1;
        vector<int> indegW(w_sz, 0);
        for (int u = 0; u < w_sz; u++) {
            uint32_t m = adj[u] & Wmask;
            while (m) { indegW[__builtin_ctz(m)]++; m &= m - 1; }
        }
        for (int v = 0; v < w_sz; v++) {
            if (indegW[v] == 0) {
                int u = (v < w0) ? (w0 + (rng() % (w_sz - w0))) : (rng() % w0);
                adj[u] |= (1u << v);
            }
        }
        for (int u = 0; u < w_sz; u++)
            for (int v = w_sz; v < n; v++) {
                if ((int)(rng() % 100) < p_wr) adj[u] |= (1u << v);
                if ((int)(rng() % 100) < p_rw) adj[v] |= (1u << u);
            }
        for (int v = w_sz; v < n; v++) {
            bool has_in = false;
            for (int u = 0; u < n; u++) if ((adj[u] >> v) & 1) { has_in = true; break; }
            if (!has_in) adj[rng() % w_sz] |= (1u << v);
        }

        // Enumerate QKs of D[W] (w_sz <= 10, so <= 1024 subsets!)
        vector<pair<uint32_t, uint32_t>> qks; // (Q, N^+_W[Q])
        for (uint32_t mask = 1; mask <= Wmask; mask++) {
            // quick indep check
            bool ind = true;
            uint32_t m = mask;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; if (adj[u] & mask) { ind = false; break; } }
            if (!ind) continue;
            uint32_t c1 = closed_out(adj, mask, Wmask);
            if (closed_out(adj, c1, Wmask) == Wmask) qks.push_back({mask, c1});
        }
        // Check Strong-P pairs
        int nq = (int)qks.size();
        vector<int> res_cache(nq, -1);
        for (int i = 0; i < nq; i++) {
            for (int j = i + 1; j < nq; j++) {
                if ((qks[i].first & qks[j].first) != 0) continue;
                if ((qks[i].second | qks[j].second) != Wmask) continue;
                sp_pairs_checked++;
                if (res_cache[i] == -1) res_cache[i] = run_iter_bwd(n, adj, qks[i].first);
                if (res_cache[j] == -1) res_cache[j] = run_iter_bwd(n, adj, qks[j].first);
                int r0 = res_cache[i], r1 = res_cache[j];
                if (r0 != 0 && r1 != 0) both_blocked++;
                bool f0 = (r0 >= 3), f1 = (r1 >= 3);
                if (r0 == 3 || r1 == 3) nook++;
                if (r0 == 4 || r1 == 4) cyc++;
                if (f0 || f1) one_fail++;
                if (f0 && f1) {
                    two_fail++;
                    if (two_fail <= 5) {
                        cout << "!!! TWO-SIDED FAILURE !!! n=" << n << " w_sz=" << w_sz
                             << " r0=" << r0 << " r1=" << r1
                             << " Q0=" << qks[i].first << " Q1=" << qks[j].first << " adj=[";
                        for (int k = 0; k < n; k++) cout << adj[k] << (k+1<n?",":"");
                        cout << "]\n";
                    }
                }
            }
        }
    }
    cout << "sp_pairs_checked=" << sp_pairs_checked << " both_blocked=" << both_blocked
         << " one_fail=" << one_fail << " (cyc=" << cyc << ", nook=" << nook
         << ") TWO_FAIL=" << two_fail << "\n";
    return 0;
}
