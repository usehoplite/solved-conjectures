#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24], all;
    void init(int n_) { n = n_; all = (1u << n) - 1u; for (int i = 0; i < n; i++) out[i] = in[i] = 0; }
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const { for (int i = 0; i < n; i++) if (in[i] == 0) return false; return true; }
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
};

bool dfs_complete(const Digraph& D, uint32_t Q, uint32_t banned, uint32_t cov, int rem) {
    if (cov == D.all) return true;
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
        if (dfs_complete(D, Q | (1u << w), banned | (1u << w) | D.out[w] | D.in[w], cov | add, rem - 1)) return true;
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

// Generate random cograph on [l, r)
void gen_cograph_rec(Digraph& D, int l, int r, bool ori, mt19937_64& rng) {
    int len = r - l;
    if (len <= 1) return;
    int mid = l + 1 + rng() % (len - 1);
    gen_cograph_rec(D, l, mid, ori, rng);
    gen_cograph_rec(D, mid, r, ori, rng);
    bool is_join = (rng() % 100 < 65);
    if (is_join) {
        for (int i = l; i < mid; i++) for (int j = mid; j < r; j++) {
            if (ori) {
                if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            } else {
                int m = rng() % 3;
                if (m == 0) D.add_arc(i, j);
                else if (m == 1) D.add_arc(j, i);
                else { D.add_arc(i, j); D.add_arc(j, i); }
            }
        }
    }
}

int is_outexp_s0_num(const Digraph& D, uint32_t I) {
    uint32_t R = D.all & ~D.cov1(I);
    uint32_t S = 0, t = R;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((D.in[u] & R) == 0) S |= (1u << u); }
    uint32_t S0 = 0, Sp = 0; t = S;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((D.out[u] & R) == 0) S0 |= (1u << u); else Sp |= (1u << u); }
    uint32_t T = (D.cov1(Sp) & R) & ~Sp;
    uint32_t IS_hit = 0; t = I;
    while (t) { int x = __builtin_ctz(t); t &= t - 1; if (D.in[x] & Sp) IS_hit |= (1u << x); }
    return D.n + __builtin_popcount(I) - 2 * __builtin_popcount(IS_hit)
           - __builtin_popcount(D.cov1(I) & ~I) - __builtin_popcount(S0)
           + __builtin_popcount(Sp) - __builtin_popcount(T);
}

int main() {
    mt19937_64 rng(91202699ULL);
    cout << "=== 1. Cograph T01-SQK Test (m = 4..14) ===" << endl;
    for (int m : {4, 5, 6, 7, 8, 9, 10, 12, 14}) {
        int lim = m / 2, checked = 0, ce = 0;
        for (int tr = 0; tr < 4000; tr++) {
            Digraph D; D.init(m);
            gen_cograph_rec(D, 0, m, tr % 2 == 0, rng);
            if (!D.source_free()) continue;
            checked++;
            for (int v = 0; v < m; v++) {
                if (!has_t01_qk(D, v, lim)) {
                    ce++;
                    cout << "COGRAPH T01-SQK CE at m=" << m << " v=" << v << endl;
                    return 0;
                }
            }
        }
        cout << "Cograph m=" << m << ": checked=" << checked << " ce=" << ce << endl;
    }

    cout << "\n=== 2. 2-KP+1v Case 2 (D-{r} HAS sources S != empty): Does S0-drop on {r} or N^-(r) ever fail? ===" << endl;
    for (int n : {9, 10, 11, 12, 14}) {
        int thresh = (n % 2 == 0) ? (n + 1) : (n - 1);
        int sf_cnt = 0, has_src_cnt = 0, has_src_fail_r = 0, has_src_fail_rin = 0;
        for (int tr = 0; tr < 20000; tr++) {
            bool ori = (tr % 2 == 0);
            double p = 0.08 + 0.25 * (rng() % 100) / 100.0;
            Digraph D; D.init(n);
            vector<int> col(n, -1);
            for (int i = 1; i < n; i++) col[i] = (tr % 3 == 0) ? min(i - 1, 3) : (i - 1) % 4;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (i > 0 && j > 0 && col[i] == col[j]) continue;
                if (ori) {
                    double r = (rng() % 10000) / 10000.0;
                    if (r < p) D.add_arc(i, j); else if (r < 2 * p) D.add_arc(j, i);
                } else {
                    if ((rng() % 10000) / 10000.0 < p) D.add_arc(i, j);
                    if ((rng() % 10000) / 10000.0 < p) D.add_arc(j, i);
                }
            }
            for (int i = 0; i < n; i++) if (D.in[i] == 0) {
                vector<int> cs;
                for (int u = 0; u < n; u++) if (u != i && !(i > 0 && u > 0 && col[i] == col[u])) cs.push_back(u);
                int u = cs[rng() % cs.size()];
                if (ori && D.has_arc(i, u)) D.rem_arc(i, u);
                D.add_arc(u, i);
            }
            if (!D.source_free()) continue;
            // Check if D - {0} has sources
            uint32_t sub = D.all & ~1u;
            bool dmr_has_src = false;
            for (int i = 1; i < n; i++) if ((D.in[i] & sub) == 0) { dmr_has_src = true; break; }
            if (!dmr_has_src) { sf_cnt++; continue; }
            has_src_cnt++;
            int br = is_outexp_s0_num(D, 1u);
            if (br > thresh) {
                has_src_fail_r++;
                int best = br;
                uint32_t tin = D.in[0];
                while (tin) { int w = __builtin_ctz(tin); tin &= tin - 1; best = min(best, is_outexp_s0_num(D, 1u << w)); }
                if (best > thresh) has_src_fail_rin++;
            }
        }
        cout << "n=" << n << ": dmr_sf=" << sf_cnt << " dmr_has_src=" << has_src_cnt
             << " fail_r=" << has_src_fail_r << " fail_rin=" << has_src_fail_rin << endl;
    }
    return 0;
}
