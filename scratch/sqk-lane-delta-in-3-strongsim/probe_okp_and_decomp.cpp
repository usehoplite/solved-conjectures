#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sc() const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == all;
    }
    bool is_acyclic(uint32_t mask) const {
        uint32_t rem = mask;
        while (rem) {
            uint32_t src = 0, m = rem;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; if ((in[u] & rem) == 0) src |= (1u << u); }
            if (!src) return false;
            rem &= ~src;
        }
        return true;
    }
    bool is_indep(uint32_t mask) const {
        uint32_t m = mask;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if (out[u] & mask) return false;
        }
        return true;
    }
    bool is_sf(uint32_t mask) const {
        uint32_t m = mask;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if ((in[u] & mask) == 0) return false;
        }
        return true;
    }
    uint32_t out_kernel_acyclic(uint32_t mask) const {
        // Unique out-kernel of acyclic D[mask]
        uint32_t K = 0, rem = mask;
        while (rem) {
            uint32_t src = 0, m = rem;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; if ((in[u] & rem) == 0) src |= (1u << u); }
            K |= src;
            uint32_t cov = src;
            uint32_t s = src;
            while (s) { int u = __builtin_ctz(s); s &= s - 1; cov |= (out[u] & rem); }
            rem &= ~cov;
        }
        return K;
    }
    uint32_t nplus_closed(uint32_t S) const {
        uint32_t r = S, m = S;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= out[u]; }
        return r;
    }
    bool is_qk(uint32_t Q, uint32_t mask) const {
        if (!is_indep(Q)) return false;
        uint32_t c1 = Q;
        uint32_t m = Q;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; c1 |= (out[u] & mask); }
        uint32_t c2 = c1;
        m = c1;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; c2 |= (out[u] & mask); }
        return c2 == mask;
    }
    bool is_2acyclic(uint32_t mask) const {
        if (mask == 0) return true;
        int first = __builtin_ctz(mask);
        uint32_t rest = mask ^ (1u << first);
        for (uint32_t sub = rest; ; sub = (sub - 1) & rest) {
            uint32_t a1 = sub | (1u << first);
            uint32_t a2 = mask ^ a1;
            if (is_acyclic(a1) && is_acyclic(a2)) return true;
            if (sub == 0) break;
        }
        return false;
    }
    // Check if there exists a 2-acyclic partition of mask and return it
    bool find_2acyclic(uint32_t mask, uint32_t& A1, uint32_t& A2) const {
        if (mask == 0) { A1 = A2 = 0; return true; }
        int first = __builtin_ctz(mask);
        uint32_t rest = mask ^ (1u << first);
        for (uint32_t sub = rest; ; sub = (sub - 1) & rest) {
            uint32_t a1 = sub | (1u << first);
            uint32_t a2 = mask ^ a1;
            if (is_acyclic(a1) && is_acyclic(a2)) { A1 = a1; A2 = a2; return true; }
            if (sub == 0) break;
        }
        return false;
    }
};

// Test the standard 2-OKP -> 2-Disjoint-QK N^+-Cover construction (Lane 104 Thm 2)
// Wait: for D = A1 u A2 (source-free, acyclic A1, A2):
// Let K1 = kernel(A1), K2 = kernel(A2 \ N^+(K1)), Q1 = (K1 \ N^+(K2)) u K2.
// Then Q2 = kernel-shift on (A1 \ Q1, A2 \ Q1)? Let's test BOTH orders!
int main() {
    mt19937 rng(777);
    cout << "=== TEST 1: Lane 104 Thm 2 (2-acyclic -> 2-Disj-QK N^+-Cover) ===" << endl;
    int tot = 0, ok_order12 = 0, ok_order21 = 0, ok_either = 0, ok_disj_12 = 0;
    for (int t = 0; t < 2000; t++) {
        int n = 6 + (rng() % 6);
        // Generate random 2-acyclic sf digraph (with digons allowed!)
        int n1 = 1 + (rng() % (n - 1));
        uint32_t A1 = (1u << n1) - 1u;
        uint32_t all = (1u << n) - 1u;
        uint32_t A2 = all ^ A1;
        Digraph D(n);
        // Acyclic inside A1 (i < j), acyclic inside A2 (i < j), arbitrary between A1 and A2
        for (int i = 0; i < n1; i++)
            for (int j = i + 1; j < n1; j++)
                if (rng() % 3 == 0) D.add_arc(i, j);
        for (int i = n1; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (rng() % 3 == 0) D.add_arc(i, j);
        for (int i = 0; i < n1; i++)
            for (int j = n1; j < n; j++) {
                if (rng() % 3 == 0) D.add_arc(i, j);
                if (rng() % 3 == 0) D.add_arc(j, i);
            }
        if (!D.is_sf(all)) continue;
        tot++;
        // Build Q1: K1 = ker(A1), K2 = ker(A2 \ N^+(K1)), Q1 = (K1 \ N^+(K2)) u K2
        uint32_t K1 = D.out_kernel_acyclic(A1);
        uint32_t K2 = D.out_kernel_acyclic(A2 & ~D.nplus_closed(K1));
        uint32_t Q1 = (K1 & ~D.nplus_closed(K2)) | K2;
        assert(D.is_qk(Q1, all));

        // Candidate Q2_a: build on (A1 \ Q1, A2 \ Q1) in order (A1', A2')
        uint32_t A1p = A1 & ~Q1, A2p = A2 & ~Q1;
        uint32_t L1 = D.out_kernel_acyclic(A1p);
        uint32_t L2 = D.out_kernel_acyclic(A2p & ~D.nplus_closed(L1));
        uint32_t Q2a = (L1 & ~D.nplus_closed(L2)) | L2;
        bool q2a_qk = D.is_qk(Q2a, all);
        bool q2a_cov = ((D.nplus_closed(Q1) | D.nplus_closed(Q2a)) == all);

        // Candidate Q2_b: build on (A2', A1')
        uint32_t M2 = D.out_kernel_acyclic(A2p);
        uint32_t M1 = D.out_kernel_acyclic(A1p & ~D.nplus_closed(M2));
        uint32_t Q2b = (M2 & ~D.nplus_closed(M1)) | M1;
        bool q2b_qk = D.is_qk(Q2b, all);
        bool q2b_cov = ((D.nplus_closed(Q1) | D.nplus_closed(Q2b)) == all);

        if (q2a_qk) ok_disj_12++;
        if (q2a_qk && q2a_cov) ok_order12++;
        if (q2b_qk && q2b_cov) ok_order21++;
        if ((q2a_qk && q2a_cov) || (q2b_qk && q2b_cov)) ok_either++;
    }
    cout << "  Tested " << tot << " 2-acyclic sf digraphs:" << endl;
    cout << "    Q2a (A1',A2') is QK: " << ok_disj_12 << "/" << tot << ", AND 2-cover: " << ok_order12 << "/" << tot << endl;
    cout << "    Q2b (A2',A1') is QK & 2-cover: " << ok_order21 << "/" << tot << endl;
    cout << "    Either is QK & 2-cover: " << ok_either << "/" << tot << endl;

    // TEST 2: Check Lane 129 Theorem 2 (3-acyclic Case 1: H = A1 u A2 sf, A3 <= N^+(H))
    // Does it upgrade to 2-Disjoint-QK N^+-Cover?
    cout << "\n=== TEST 2: Lane 129 Thm 2 (3-acyclic Case 1) — does OKP-shift give 2-cover? ===" << endl;
    int tot3 = 0, thm2_disj = 0, thm2_2cov = 0;
    for (int t = 0; t < 2000; t++) {
        int n = 7 + (rng() % 5);
        int n1 = 2 + (rng() % 3);
        int n2 = 2 + (rng() % 3);
        if (n1 + n2 >= n) continue;
        uint32_t A1 = (1u << n1) - 1u;
        uint32_t A2 = ((1u << (n1 + n2)) - 1u) ^ A1;
        uint32_t all = (1u << n) - 1u;
        uint32_t A3 = all ^ A1 ^ A2;
        uint32_t H = A1 | A2;
        Digraph D(n);
        auto add_acyc = [&](int l, int r) {
            for (int i = l; i < r; i++)
                for (int j = i + 1; j < r; j++)
                    if (rng() % 3 == 0) D.add_arc(i, j);
        };
        add_acyc(0, n1); add_acyc(n1, n1+n2); add_acyc(n1+n2, n);
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                int ci = (i < n1 ? 0 : (i < n1+n2 ? 1 : 2));
                int cj = (j < n1 ? 0 : (j < n1+n2 ? 1 : 2));
                if (ci != cj && rng() % 4 == 0) D.add_arc(i, j);
            }
        if (!D.is_sf(H)) continue;
        if ((D.nplus_closed(H) & A3) != A3) continue;
        tot3++;
        // Check Lane 129 Thm 2 construction:
        // First get Q1, Q2 in H? Let's test OKP-shift from Q1 in H:
        uint32_t K1 = D.out_kernel_acyclic(A1);
        uint32_t K2 = D.out_kernel_acyclic(A2 & ~D.nplus_closed(K1));
        uint32_t Q1 = (K1 & ~D.nplus_closed(K2)) | K2;
        // Shift into A3: K3 = ker(A3 \ N^+[Q1]?), wait: A3 \ N^+_D(Q1)
        // Wait: Q1 covers H in <=2 steps. Any v in A3 \ (N^+[Q1] u N^{++}[Q1]) needs K3!
        uint32_t c1 = D.nplus_closed(Q1);
        uint32_t c2 = D.nplus_closed(c1);
        uint32_t U3 = A3 & ~c2;
        uint32_t K3 = D.out_kernel_acyclic(U3);
        uint32_t Q1s = (Q1 & ~D.nplus_closed(K3)) | K3; // wait: Q1s might fail if Q1 \ N^+(K3) loses coverage of H?
        // Actually in Lane 129 Thm 2, Q1* = (Q1 \ N^+(K3)) u K3 IS a QK because K3 <= A3 \ N^{++}(Q1) has no in-arcs from N^+[Q1]!
        // Let's check!
        bool q1s_ok = D.is_qk(Q1s, all);
        // Now Q2 in H \ Q1:
        uint32_t A1p = A1 & ~Q1, A2p = A2 & ~Q1;
        // Wait: if Q1s is used, what is Q2**?
        uint32_t L2 = D.out_kernel_acyclic(A2p);
        uint32_t L1 = D.out_kernel_acyclic(A1p & ~D.nplus_closed(L2));
        uint32_t Q2 = (L2 & ~D.nplus_closed(L1)) | L1;
        uint32_t U3_2 = (A3 & ~Q1s) & ~D.nplus_closed(D.nplus_closed(Q2));
        uint32_t K3_2 = D.out_kernel_acyclic(U3_2);
        uint32_t Q2s = (Q2 & ~D.nplus_closed(K3_2)) | K3_2;
        bool q2s_ok = D.is_qk(Q2s, all) && ((Q1s & Q2s) == 0);
        if (q1s_ok && q2s_ok) {
            thm2_disj++;
            if ((D.nplus_closed(Q1s) | D.nplus_closed(Q2s)) == all) thm2_2cov++;
        }
    }
    cout << "  Tested " << tot3 << " Case-1 3-acyclic digraphs: disj=" << thm2_disj
         << "/" << tot3 << ", 2-cover=" << thm2_2cov << "/" << tot3 << endl;
    return 0;
}
