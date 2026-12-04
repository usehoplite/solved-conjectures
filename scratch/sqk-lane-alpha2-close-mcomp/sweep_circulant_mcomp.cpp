#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24], adj[24];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); memset(adj, 0, sizeof(adj)); }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        adj[u] |= (1u << v); adj[v] |= (1u << u);
    }
};

bool has_valid_mcomp_at_0(const Digraph &D) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t n1_0 = 1u | D.out[0];
    uint32_t n2_0 = n1_0;
    for (uint32_t x = n1_0; x; x &= x - 1) n2_0 |= D.out[__builtin_ctz(x)];
    uint32_t B0 = D.in[0] & ~n2_0;
    if (B0 == 0) return true;
    uint32_t M0 = full & ~(1u | D.adj[0]);
    if (M0 == 0) return false;

    bool found = false;
    // Enumerate ALL independent sets of M0 that 2-dominate M0 (including non-minimal!)
    function<void(uint32_t, uint32_t, uint32_t)> rec = [&](uint32_t cand, uint32_t cur_q, uint32_t cur_npp) {
        if (found) return;
        if (cur_npp == M0) {
            // Check cur_q itself
            uint32_t n1 = cur_q;
            for (uint32_t x = cur_q; x; x &= x - 1) n1 |= D.out[__builtin_ctz(x)];
            uint32_t n2 = n1;
            for (uint32_t x = n1; x; x &= x - 1) n2 |= D.out[__builtin_ctz(x)];
            if ((B0 & ~n2) == 0) { found = true; return; }
            // Also try extending cur_q with any remaining vertices in cand!
            if (cand == 0) return;
            int u = __builtin_ctz(cand);
            uint32_t rem_cand = cand & ~(1u << u);
            rec(rem_cand & ~D.adj[u], cur_q | (1u << u), cur_npp);
            if (!found) rec(rem_cand, cur_q, cur_npp);
            return;
        }
        uint32_t rem = M0 & ~cur_npp;
        int best_cnt = 100;
        uint32_t best_doms = 0;
        for (uint32_t r = rem; r; r &= r - 1) {
            int v = __builtin_ctz(r);
            uint32_t in_v = D.in[v] & M0;
            uint32_t doms = (1u << v) | in_v;
            uint32_t c2 = cand & ~doms;
            for (uint32_t c = c2; c; c &= c - 1) {
                int u = __builtin_ctz(c);
                if (D.out[u] & in_v) doms |= (1u << u);
            }
            doms &= cand;
            int cnt = __builtin_popcount(doms);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt; best_doms = doms;
                if (cnt == 1) break;
            }
        }
        uint32_t next_cand = cand;
        for (uint32_t d = best_doms; d; d &= d - 1) {
            int u = __builtin_ctz(d);
            uint32_t n1 = (D.out[u] & M0) | (1u << u);
            uint32_t n2 = n1;
            for (uint32_t x = D.out[u] & M0; x; x &= x - 1) n2 |= (D.out[__builtin_ctz(x)] & M0);
            rec(next_cand & ~((1u << u) | D.adj[u]), cur_q | (1u << u), cur_npp | n2);
            if (found) return;
            next_cand &= ~(1u << u);
        }
    };
    rec(M0, 0, 0);
    return found;
}

int main() {
    for (int n = 5; n <= 19; n++) {
        int half = (n - 1) / 2;
        long long total = 1;
        for (int i = 0; i < half; i++) total *= 3;
        if (n % 2 == 0) total *= 2;
        if (total > 200000) continue;
        int empty_cnt = 0;
        for (long long code = 0; code < total; code++) {
            Digraph D(n);
            long long tmp = code;
            for (int d = 1; d <= half; d++) {
                int c = tmp % 3; tmp /= 3;
                if (c == 1) {
                    for (int u = 0; u < n; u++) D.add_arc(u, (u + d) % n);
                } else if (c == 2) {
                    for (int u = 0; u < n; u++) D.add_arc(u, (u + n - d) % n);
                }
            }
            if (n % 2 == 0) {
                int c = tmp % 2;
                if (c == 1) {
                    for (int u = 0; u < n; u++) D.add_arc(u, (u + n / 2) % n);
                }
            }
            if (!has_valid_mcomp_at_0(D)) {
                empty_cnt++;
                if (empty_cnt <= 3) {
                    cout << "FOUND TRUE EMPTY M-COMP CIRCULANT! n=" << n << " S={";
                    for (int v = 1; v < n; v++) if ((D.out[0] >> v) & 1) cout << v << " ";
                    cout << "}" << endl;
                }
            }
        }
        cout << "Circulants n=" << n << " (" << total << " tested): empty=" << empty_cnt << endl;
    }
    return 0;
}
