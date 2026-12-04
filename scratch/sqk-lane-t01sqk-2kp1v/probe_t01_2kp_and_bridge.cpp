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
    bool is_indep(uint32_t S) const {
        uint32_t t = S;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; if (out[u] & S) return false; }
        return true;
    }
    bool is_qk(uint32_t Q) const { return is_indep(Q) && cov2(Q) == all; }
    // Find ALL out-kernels of induced subgraph D[mask] (up to cap)
    void all_out_kernels_rec(uint32_t mask, uint32_t K, uint32_t banned, uint32_t cov, vector<uint32_t>& res, int cap) const {
        if ((int)res.size() >= cap) return;
        if (cov == mask) { res.push_back(K); return; }
        uint32_t uncov = mask & ~cov;
        uint32_t avail = mask & ~banned;
        int best_cnt = 100;
        uint32_t best_cands = 0;
        uint32_t t = uncov;
        while (t) {
            int u = __builtin_ctz(t); t &= t - 1;
            uint32_t cands = ((1u << u) | in[u]) & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
        }
        uint32_t c = best_cands;
        while (c) {
            int w = __builtin_ctz(c); c &= c - 1;
            all_out_kernels_rec(mask, K | (1u << w), banned | (1u << w) | out[w] | in[w], cov | (((1u << w) | out[w]) & mask), res, cap);
            banned |= (1u << w);
        }
    }
    vector<uint32_t> all_out_kernels(uint32_t mask, int cap = 500) const {
        vector<uint32_t> res;
        all_out_kernels_rec(mask, 0, 0, 0, res, cap);
        return res;
    }
};

// Test on 2-KP digraphs H = A1 U A2 (4-colorable, source-free):
// Does there ALWAYS exist a 2-KP-constructed QK Q = (K1 \ N^+(K2)) U K2 (or swapped A2, A1)
// with |Q| <= floor(m/2) and v in N^+[Q], when we allow ANY out-kernel K1 of A1 and ANY out-kernel K2 of A2\N^+(K1)?
// AND test the Sink-Gadget + Two-Disjoint-QKs construction!

int main() {
    mt19937_64 rng(91912026ULL);
    cout << "=== Testing 2-KP T01-SQK via ALL out-kernel pairs (K1, K2) ===" << endl;
    for (int m : {4, 5, 6, 7, 8, 9, 10}) {
        int trials = 2000;
        int lim = m / 2;
        int fail_all_kp_pairs = 0;
        int fail_bipartite_k1k2 = 0; // Q = ok(K1 U K2)
        for (int tr = 0; tr < trials; tr++) {
            Digraph D;
            uint32_t A1 = 0, A2 = 0;
            bool ori = (tr % 2 == 0);
            double p = 0.12 + 0.35 * (rng() % 100) / 100.0;
            while (true) {
                D.init(m);
                A1 = A2 = 0;
                vector<int> col(m);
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
                if (D.source_free()) break;
            }
            int v = 0;
            bool ok_kp = false;
            // Try (A1, A2)
            auto K1s = D.all_out_kernels(A1, 100);
            for (uint32_t K1 : K1s) {
                uint32_t B2 = A2 & ~D.cov1(K1);
                auto K2s = D.all_out_kernels(B2, 50);
                for (uint32_t K2 : K2s) {
                    uint32_t Q = (K1 & ~D.cov1(K2)) | K2;
                    if (__builtin_popcount(Q) <= lim && ((D.cov1(Q) >> v) & 1u)) { ok_kp = true; break; }
                }
                if (ok_kp) break;
            }
            if (!ok_kp) {
                auto K2s = D.all_out_kernels(A2, 100);
                for (uint32_t K2 : K2s) {
                    uint32_t B1 = A1 & ~D.cov1(K2);
                    auto K1s2 = D.all_out_kernels(B1, 50);
                    for (uint32_t K1 : K1s2) {
                        uint32_t Q = (K2 & ~D.cov1(K1)) | K1;
                        if (__builtin_popcount(Q) <= lim && ((D.cov1(Q) >> v) & 1u)) { ok_kp = true; break; }
                    }
                    if (ok_kp) break;
                }
            }
            if (!ok_kp) fail_all_kp_pairs++;

            // Also try Q = ok(K1 U K2) where K1 = ok(A1), K2 = ok(A2)
            bool ok_bip = false;
            auto K2_all = D.all_out_kernels(A2, 100);
            for (uint32_t K1 : K1s) {
                for (uint32_t K2 : K2_all) {
                    auto Qs = D.all_out_kernels(K1 | K2, 50);
                    for (uint32_t Q : Qs) {
                        if (__builtin_popcount(Q) <= lim && ((D.cov1(Q) >> v) & 1u)) { ok_bip = true; break; }
                    }
                    if (ok_bip) break;
                }
                if (ok_bip) break;
            }
            if (!ok_bip) fail_bipartite_k1k2++;
        }
        cout << "m=" << m << ": fail_all_kp_pairs=" << fail_all_kp_pairs << "/" << trials
             << " fail_ok(K1UK2)=" << fail_bipartite_k1k2 << "/" << trials << endl;
    }
    return 0;
}
