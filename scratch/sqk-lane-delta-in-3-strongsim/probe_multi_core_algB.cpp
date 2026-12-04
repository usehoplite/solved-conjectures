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
        while (m) { int u = __builtin_ctz(m); m &= m - 1; if (out[u] & mask) return false; }
        return true;
    }
    bool is_sf(uint32_t mask) const {
        uint32_t m = mask;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; if ((in[u] & mask) == 0) return false; }
        return true;
    }
    uint32_t nplus_open(uint32_t S) const {
        uint32_t r = 0, m = S;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= out[u]; }
        return r;
    }
    uint32_t nplus_closed(uint32_t S) const { return S | nplus_open(S); }
    uint32_t out_kernel_acyclic(uint32_t mask) const {
        uint32_t K = 0, rem = mask;
        while (rem) {
            uint32_t src = 0, m = rem;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; if ((in[u] & rem) == 0) src |= (1u << u); }
            K |= src;
            uint32_t cov = src | (nplus_open(src) & rem);
            rem &= ~cov;
        }
        return K;
    }
    bool is_qk(uint32_t Q) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        if (!is_indep(Q)) return false;
        uint32_t c1 = nplus_closed(Q) & all;
        uint32_t c2 = nplus_closed(c1) & all;
        return c2 == all;
    }
    // Check if mask is 2-acyclic via DFS with pruning (works for n <= 20!)
    bool find_2acyclic_fast(uint32_t mask, uint32_t& outA1, uint32_t& outA2) const {
        vector<int> verts;
        for (int i = 0; i < n; i++) if ((mask >> i) & 1u) verts.push_back(i);
        // Sort by descending total degree in mask for fast pruning
        sort(verts.begin(), verts.end(), [&](int a, int b) {
            return __builtin_popcount((out[a] | in[a]) & mask) > __builtin_popcount((out[b] | in[b]) & mask);
        });
        int m = (int)verts.size();
        function<bool(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t a1, uint32_t a2) -> bool {
            if (idx == m) { outA1 = a1; outA2 = a2; return true; }
            int v = verts[idx];
            uint32_t bit = 1u << v;
            // Try a1
            if (is_acyclic(a1 | bit)) {
                if (dfs(idx + 1, a1 | bit, a2)) return true;
            }
            // Try a2 (skip for idx==0 by symmetry)
            if (idx > 0 && is_acyclic(a2 | bit)) {
                if (dfs(idx + 1, a1, a2 | bit)) return true;
            }
            return false;
        };
        return dfs(0, 0, 0);
    }
    // Run Lane 129 Thm 2 + greedy out-kernel absorption on A3
    tuple<bool, bool, bool> run_algB(uint32_t A1, uint32_t A2, uint32_t A3) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t H = A1 | A2;
        if (!is_sf(H)) return {false, false, false};
        if ((nplus_open(H) & A3) != A3) return {false, false, false};
        uint32_t X = A2 & ~nplus_open(A1);
        uint32_t tA1 = A1 | X, tA2 = A2 & ~X;
        uint32_t U = tA1 & ~nplus_open(tA2);
        uint32_t R1 = 0, m = A3;
        while (m) { int r = __builtin_ctz(m); m &= m - 1; if ((in[r] & (U | tA2)) == 0) R1 |= (1u << r); }
        uint32_t KR1 = out_kernel_acyclic(R1);
        uint32_t KU = out_kernel_acyclic(U & ~nplus_open(KR1));
        uint32_t KW = out_kernel_acyclic(tA2 & ~(nplus_open(KR1) | nplus_open(KU)));
        uint32_t Q1 = KR1 | KU | KW;

        uint32_t B1 = tA1 & ~KU, Y = tA2 & ~KW, Y0 = Y & ~nplus_open(B1);
        uint32_t R2 = 0; m = A3 & ~KR1;
        while (m) { int r = __builtin_ctz(m); m &= m - 1; if ((in[r] & (Y0 | B1)) == 0) R2 |= (1u << r); }
        uint32_t KR2 = out_kernel_acyclic(R2);
        uint32_t KY0 = out_kernel_acyclic(Y0 & ~nplus_open(KR2));
        uint32_t KB1 = out_kernel_acyclic(B1 & ~(nplus_open(KR2) | nplus_open(KY0)));
        uint32_t Q2 = KR2 | KY0 | KB1;

        assert(is_qk(Q1) && is_qk(Q2) && (Q1 & Q2) == 0);
        bool cov_before = ((nplus_closed(Q1) | nplus_closed(Q2)) & all) == all;
        if (cov_before) return {true, true, true};
        uint32_t uncov = all & ~(nplus_closed(Q1) | nplus_closed(Q2));
        uint32_t K3 = out_kernel_acyclic(uncov);
        uint32_t Q1g = Q1, Q2g = Q2;
        m = K3;
        while (m) {
            int r = __builtin_ctz(m); m &= m - 1;
            if (((out[r] | in[r]) & Q1g) == 0) Q1g |= (1u << r);
            else if (((out[r] | in[r]) & Q2g) == 0) Q2g |= (1u << r);
        }
        bool cov_after = ((nplus_closed(Q1g) | nplus_closed(Q2g)) & all) == all;
        return {true, false, cov_after};
    }
};

int main() {
    // 1. Two_Core_C7_linked_n14
    {
        Digraph D(14);
        vector<pair<int,int>> arcs = {
            {0,1},{0,2},{0,4},{1,2},{1,5},{1,6},{2,3},{2,5},
            {3,0},{3,1},{3,6},{4,1},{4,2},{4,3},{5,0},{5,3},
            {5,4},{6,0},{6,4},{6,5}
        };
        for (int c = 0; c < 2; c++)
            for (auto [u, v] : arcs) D.add_arc(7*c + u, 7*c + v);
        D.add_arc(0, 13); D.add_arc(7, 6);
        uint32_t all = (1u << 14) - 1u;
        uint32_t A1, A2;
        cout << "Two_Core_C7_linked_n14: 2acyc=" << D.find_2acyclic_fast(all, A1, A2) << endl;
        bool any_1v = false;
        for (int v = 0; v < 14; v++) if (D.find_2acyclic_fast(all ^ (1u << v), A1, A2)) any_1v = true;
        cout << "  2acyc+1v=" << any_1v << endl;
        // Try independent pairs {u, v} (u in 0..6, v in 7..13)
        int pairs_2a = 0, pairs_algB = 0;
        for (int u = 0; u < 7; u++) {
            for (int v = 7; v < 14; v++) {
                uint32_t I = (1u << u) | (1u << v);
                if (!D.is_indep(I)) continue;
                if (D.find_2acyclic_fast(all ^ I, A1, A2)) {
                    pairs_2a++;
                    auto [v1, b1, a1] = D.run_algB(A1, A2, I);
                    auto [v2, b2, a2] = D.run_algB(A2, A1, I);
                    if (a1 || a2) pairs_algB++;
                }
            }
        }
        cout << "  indep pairs making D-I 2acyc: " << pairs_2a << ", AlgB 2-cover: " << pairs_algB << endl;
    }

    // 2. Two_Circ9_1switch (n=18)
    {
        Digraph D(18); int st[3] = {1, 4, 6};
        for (int c = 0; c < 2; c++)
            for (int i = 0; i < 9; i++)
                for (int s : st) D.add_arc(9*c + i, 9*c + (i+s)%9);
        D.del_arc(0, 1); D.del_arc(9, 10); D.add_arc(0, 10); D.add_arc(9, 1);
        uint32_t all = (1u << 18) - 1u;
        uint32_t A1, A2;
        cout << "\nTwo_Circ9_1switch (n=18): 2acyc=" << D.find_2acyclic_fast(all, A1, A2) << endl;
    }
    return 0;
}
