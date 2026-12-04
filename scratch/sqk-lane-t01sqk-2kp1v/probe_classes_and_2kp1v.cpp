#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24];
    uint32_t in[24];
    uint32_t all;
    void init(int n_) {
        n = n_;
        all = (1u << n) - 1u;
        for (int i = 0; i < n; i++) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    uint32_t cov1(uint32_t Q) const {
        uint32_t c1 = Q, t = Q;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; c1 |= out[u]; }
        return c1;
    }
    uint32_t cov2(uint32_t Q) const {
        uint32_t c1 = cov1(Q), c2 = c1, t = c1 & ~Q;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; c2 |= out[u]; }
        return c2;
    }
    bool is_indep(uint32_t S) const {
        uint32_t t = S;
        while (t) {
            int u = __builtin_ctz(t); t &= t - 1;
            if (out[u] & S) return false;
        }
        return true;
    }
    bool is_qk(uint32_t Q) const { return is_indep(Q) && cov2(Q) == all; }
    // Find an out-kernel of induced subgraph D[mask] (for KP subgraphs)
    bool find_out_kernel_rec(uint32_t mask, uint32_t K, uint32_t banned, uint32_t cov, uint32_t &res) const {
        if (cov == mask) { res = K; return true; }
        uint32_t uncov = mask & ~cov;
        uint32_t avail = mask & ~banned;
        int best_cnt = 100;
        uint32_t best_cands = 0;
        uint32_t t = uncov;
        while (t) {
            int u = __builtin_ctz(t); t &= t - 1;
            uint32_t cands = ((1u << u) | in[u]) & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
        }
        uint32_t c = best_cands;
        while (c) {
            int w = __builtin_ctz(c); c &= c - 1;
            if (find_out_kernel_rec(mask, K | (1u << w), banned | (1u << w) | out[w] | in[w], cov | ((1u << w) | out[w]) & mask, res))
                return true;
            banned |= (1u << w);
        }
        return false;
    }
    uint32_t out_kernel(uint32_t mask) const {
        uint32_t res = 0;
        if (!find_out_kernel_rec(mask, 0, 0, 0, res)) return UINT32_MAX;
        return res;
    }
};

// Enumerate all QKs of size <= lim, or check T01-SQK
bool dfs_complete(const Digraph& D, uint32_t Q, uint32_t banned, uint32_t cov, int rem, uint32_t* outQ = nullptr) {
    if (cov == D.all) { if (outQ) *outQ = Q; return true; }
    if (rem == 0) return false;
    uint32_t uncov = D.all & ~cov;
    uint32_t avail = D.all & ~banned;
    int best_cnt = 100;
    uint32_t best_cands = 0;
    uint32_t tmp = uncov;
    while (tmp) {
        int u = __builtin_ctz(tmp); tmp &= tmp - 1;
        uint32_t d2 = (1u << u) | D.in[u];
        uint32_t t2 = D.in[u];
        while (t2) { int x = __builtin_ctz(t2); t2 &= t2 - 1; d2 |= D.in[x]; }
        uint32_t cands = d2 & avail;
        int cnt = __builtin_popcount(cands);
        if (cnt == 0) return false;
        if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
    }
    uint32_t c = best_cands;
    while (c) {
        int w = __builtin_ctz(c); c &= c - 1;
        uint32_t add = (1u << w) | D.out[w];
        uint32_t t = D.out[w];
        while (t) { int x = __builtin_ctz(t); t &= t - 1; add |= D.out[x]; }
        if (dfs_complete(D, Q | (1u << w), banned | (1u << w) | D.out[w] | D.in[w], cov | add, rem - 1, outQ)) return true;
        banned |= (1u << w);
    }
    return false;
}

bool has_t01_qk(const Digraph& D, int v, int lim) {
    uint32_t starters = (1u << v) | D.in[v];
    uint32_t banned_prefix = 0;
    while (starters) {
        int w = __builtin_ctz(starters); starters &= starters - 1;
        uint32_t add = (1u << w) | D.out[w];
        uint32_t t = D.out[w];
        while (t) { int x = __builtin_ctz(t); t &= t - 1; add |= D.out[x]; }
        if (dfs_complete(D, 1u << w, banned_prefix | (1u << w) | D.out[w] | D.in[w], add, lim - 1)) return true;
        banned_prefix |= (1u << w);
    }
    return false;
}

// Compute 2-KP QK from partition (A1, A2): K1 = ok(A1), K2 = ok(A2 \ N^+(K1)), Q = (K1 \ N^+(K2)) U K2
uint32_t qk_2kp(const Digraph& D, uint32_t A1, uint32_t A2) {
    uint32_t K1 = D.out_kernel(A1);
    if (K1 == UINT32_MAX) return UINT32_MAX;
    uint32_t B2 = A2 & ~D.cov1(K1);
    uint32_t K2 = D.out_kernel(B2);
    if (K2 == UINT32_MAX) return UINT32_MAX;
    return (K1 & ~D.cov1(K2)) | K2;
}

// Disjoint QK pair for source-free 2-KP digraph D[mask] with partition A1, A2 (mask = A1 | A2)
//Wait: how does standard 2-KP get 2 disjoint QKs?
// Let's test:
// Q1 = qk_2kp(D, A1, A2)
// Does D - Q1 have a QK Q2 that ALSO 2-dominates Q1?
// Let's check: in D - Q1, every x in Q1 has an in-neighbor in V \ Q1!
// Let's test on random 2-KP (4-col) digraphs whether:
//   (a) Q1 = qk_2kp(A1, A2) and Q2 = qk_2kp(A2, A1) -> is one of them T01 for v?
//   (b) Even better: in 2-KP + 1v (D = A1 U A2 U {r}), test which QK construction ALWAYS gives |Q| <= n/2!

Digraph gen_4col_plus_1v(int n, double p, bool oriented, mt19937_64& rng, uint32_t& A1, uint32_t& A2) {
    // vertex 0 = r; vertices 1..n-1 colored with 4 colors (0,1 -> A1; 2,3 -> A2)
    Digraph D;
    D.init(n);
    vector<int> col(n, -1);
    A1 = A2 = 0;
    for (int i = 1; i < n; i++) {
        col[i] = (i - 1) % 4;
        if (col[i] < 2) A1 |= (1u << i);
        else A2 |= (1u << i);
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (i > 0 && j > 0 && col[i] == col[j]) continue; // 4-colorable on V\{r}
            if (oriented) {
                double r = (rng() % 10000) / 10000.0;
                if (r < p) D.add_arc(i, j);
                else if (r < 2 * p) D.add_arc(j, i);
            } else {
                if ((rng() % 10000) / 10000.0 < p) D.add_arc(i, j);
                if ((rng() % 10000) / 10000.0 < p) D.add_arc(j, i);
            }
        }
    }
    for (int i = 0; i < n; i++) {
        if (D.in[i] == 0) {
            vector<int> cands;
            for (int u = 0; u < n; u++) {
                if (u == i) continue;
                if (i > 0 && u > 0 && col[i] == col[u]) continue;
                cands.push_back(u);
            }
            int u = cands[rng() % cands.size()];
            if (oriented && D.has_arc(i, u)) D.rem_arc(i, u);
            D.add_arc(u, i);
        }
    }
    return D;
}

// Compute Covered-Source Completion size bound for IS I in D (where D - N^+[I] is 2-KP if r in I)
int is_outexp_bound(const Digraph& D, uint32_t I) {
    uint32_t R = D.all & ~D.cov1(I);
    uint32_t S = 0;
    uint32_t t = R;
    while (t) {
        int u = __builtin_ctz(t); t &= t - 1;
        if ((D.in[u] & R) == 0) S |= (1u << u);
    }
    uint32_t T = (D.cov1(S) & R) & ~S;
    uint32_t IS_hit = 0;
    t = I;
    while (t) {
        int x = __builtin_ctz(t); t &= t - 1;
        if (D.in[x] & S) IS_hit |= (1u << x);
    }
    int num = D.n + __builtin_popcount(I) - 2 * __builtin_popcount(IS_hit)
              - __builtin_popcount(D.cov1(I) & ~I) + __builtin_popcount(S) - __builtin_popcount(T);
    return num >= 0 ? num / 2 : -1;
}

// Test 2-KP + 1v engines:
// Given D = A1 U A2 U {r} (r = 0):
// Engine 1: Try qk_2kp on (A1, A2) and (A2, A1) inside D - {r}, then see if Q_i already 2-doms r OR if we can add r / swap!
// Engine 2: Try putting r into A1 (if D[A1 U {r}] is KP!) or into A2 (if D[A2 U {r}] is KP!), or just taking a QK of D[A1 U {r}]!
// Engine 3: For each w in N^-[r] U {r}, remove N^+[w] (which removes r!) and solve 2-KP on D - N^+[w] using Covered-Source Completion!
// WAIT A SECOND! Look at Engine 3:
// If w in N^-[r] (so w -> r), then r in N^+[w], so R_w = D - N^+[w] DOES NOT CONTAIN r, hence R_w IS 2-KP!!
// Wait: Lane 88 ONLY checked I containing r! What about I = {w} for w in N^-[r]?!
// Let's check BOTH!

int main() {
    mt19937_64 rng(912026ULL);
    cout << "=== 1. Testing 2-KP + 1v Engines (n = 9..16, sparse + dense) ===" << endl;
    for (int n : {9, 10, 11, 12, 14, 16}) {
        int total = 5000;
        int pass_r_only = 0;
        int pass_r_or_in = 0;
        int pass_any_single = 0;
        int pass_2kp_swap = 0;
        int fail_all_single_in = 0;
        int lim = n / 2;
        for (int tr = 0; tr < total; tr++) {
            double p = 0.08 + 0.35 * (rng() % 100) / 100.0;
            bool ori = (tr % 2 == 0);
            uint32_t A1, A2;
            Digraph D = gen_4col_plus_1v(n, p, ori, rng, A1, A2);
            bool ok_r = (is_outexp_bound(D, 1u) <= lim);
            bool ok_rin = ok_r;
            uint32_t tin = D.in[0];
            while (tin && !ok_rin) {
                int w = __builtin_ctz(tin); tin &= tin - 1;
                if (is_outexp_bound(D, 1u << w) <= lim) ok_rin = true;
            }
            if (ok_r) pass_r_only++;
            if (ok_rin) pass_r_or_in++;
            else fail_all_single_in++;
        }
        cout << "n=" << n << " (lim=" << lim << "): r_only=" << pass_r_only << "/" << total
             << " r_or_N-(r)=" << pass_r_or_in << "/" << total
             << " fails=" << fail_all_single_in << endl;
    }

    cout << "\n=== 2. Testing T01-SQK on 2-KP (4-col) & alpha<=2 ===" << endl;
    // Check if EVERY 2-KP digraph has a T01-QK of size <= m/2, and check if qk_2kp(A1, A2) / qk_2kp(A2, A1)
    // or a 2-KP-disjoint pair always achieves it!
    for (int m : {4, 5, 6, 7, 8, 9, 10, 11, 12}) {
        int trials = 2000;
        int ce_t01 = 0;
        int fail_both_qk2kp = 0;
        int lim = m / 2;
        for (int tr = 0; tr < trials; tr++) {
            double p = 0.1 + 0.35 * (rng() % 100) / 100.0;
            bool ori = (tr % 2 == 0);
            Digraph D; D.init(m);
            vector<int> col(m);
            uint32_t A1 = 0, A2 = 0;
            for (int i = 0; i < m; i++) {
                col[i] = i % 4;
                if (col[i] < 2) A1 |= (1u << i); else A2 |= (1u << i);
            }
            for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) {
                if (col[i] == col[j]) continue;
                if (ori) {
                    double r = (rng() % 10000) / 10000.0;
                    if (r < p) D.add_arc(i, j); else if (r < 2 * p) D.add_arc(j, i);
                } else {
                    if ((rng() % 10000) / 10000.0 < p) D.add_arc(i, j);
                    if ((rng() % 10000) / 10000.0 < p) D.add_arc(j, i);
                }
            }
            for (int i = 0; i < m; i++) if (D.in[i] == 0) {
                vector<int> cs;
                for (int u = 0; u < m; u++) if (u != i && col[u] != col[i]) cs.push_back(u);
                int u = cs[rng() % cs.size()];
                if (ori && D.has_arc(i, u)) D.rem_arc(i, u);
                D.add_arc(u, i);
            }
            int v = 0;
            if (!has_t01_qk(D, v, lim)) ce_t01++;
            uint32_t Q1 = qk_2kp(D, A1, A2);
            uint32_t Q2 = qk_2kp(D, A2, A1);
            bool ok1 = (Q1 != UINT32_MAX && __builtin_popcount(Q1) <= lim && ((D.cov1(Q1) >> v) & 1u));
            bool ok2 = (Q2 != UINT32_MAX && __builtin_popcount(Q2) <= lim && ((D.cov1(Q2) >> v) & 1u));
            if (!ok1 && !ok2) fail_both_qk2kp++;
        }
        cout << "2-KP m=" << m << ": ce_t01=" << ce_t01 << " fail_naive_qk2kp=" << fail_both_qk2kp << "/" << trials << endl;
    }
    return 0;
}
