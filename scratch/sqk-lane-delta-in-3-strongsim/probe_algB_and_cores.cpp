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
    bool is_2acyclic(uint32_t mask, uint32_t* outA1 = nullptr, uint32_t* outA2 = nullptr) const {
        if (mask == 0) { if (outA1) *outA1 = 0; if (outA2) *outA2 = 0; return true; }
        int first = __builtin_ctz(mask);
        uint32_t rest = mask ^ (1u << first);
        for (uint32_t sub = rest; ; sub = (sub - 1) & rest) {
            uint32_t a1 = sub | (1u << first);
            uint32_t a2 = mask ^ a1;
            if (is_acyclic(a1) && is_acyclic(a2)) {
                if (outA1) *outA1 = a1;
                if (outA2) *outA2 = a2;
                return true;
            }
            if (sub == 0) break;
        }
        return false;
    }
    // Run Lane 129 Thm 2 on (A1, A2, A3) with H = A1 u A2 sf and A3 <= N^+(H),
    // then greedily absorb uncovered vertices of A3 into Q1* or Q2**!
    // Returns (thm2_valid, 2cover_before_absorb, 2cover_after_absorb)
    tuple<bool, bool, bool> run_algB(uint32_t A1, uint32_t A2, uint32_t A3) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t H = A1 | A2;
        if (!is_sf(H)) return {false, false, false};
        if ((nplus_open(H) & A3) != A3) return {false, false, false};
        // Shift X = A2 \ N^+_H(A1)
        uint32_t X = A2 & ~nplus_open(A1);
        uint32_t tA1 = A1 | X;
        uint32_t tA2 = A2 & ~X;
        uint32_t U = tA1 & ~nplus_open(tA2);
        uint32_t R1 = 0;
        {
            uint32_t m = A3;
            while (m) {
                int r = __builtin_ctz(m); m &= m - 1;
                if ((in[r] & (U | tA2)) == 0) R1 |= (1u << r);
            }
        }
        uint32_t KR1 = out_kernel_acyclic(R1);
        uint32_t KU = out_kernel_acyclic(U & ~nplus_open(KR1));
        uint32_t KW = out_kernel_acyclic(tA2 & ~(nplus_open(KR1) | nplus_open(KU)));
        uint32_t Q1 = KR1 | KU | KW;

        uint32_t B1 = tA1 & ~KU;
        uint32_t Y = tA2 & ~KW;
        uint32_t Y0 = Y & ~nplus_open(B1);
        uint32_t R2 = 0;
        {
            uint32_t m = A3 & ~KR1;
            while (m) {
                int r = __builtin_ctz(m); m &= m - 1;
                if ((in[r] & (Y0 | B1)) == 0) R2 |= (1u << r);
            }
        }
        uint32_t KR2 = out_kernel_acyclic(R2);
        uint32_t KY0 = out_kernel_acyclic(Y0 & ~nplus_open(KR2));
        uint32_t KB1 = out_kernel_acyclic(B1 & ~(nplus_open(KR2) | nplus_open(KY0)));
        uint32_t Q2 = KR2 | KY0 | KB1;

        assert(is_qk(Q1) && is_qk(Q2) && (Q1 & Q2) == 0);
        bool cov_before = ((nplus_closed(Q1) | nplus_closed(Q2)) & all) == all;
        if (cov_before) return {true, true, true};

        // Greedy absorb uncovered vertices into Q1 or Q2
        uint32_t uncov = all & ~(nplus_closed(Q1) | nplus_closed(Q2));
        uint32_t Q1g = Q1, Q2g = Q2;
        uint32_t m = uncov;
        while (m) {
            int r = __builtin_ctz(m); m &= m - 1;
            if (((out[r] | in[r]) & Q1g) == 0) Q1g |= (1u << r);
            else if (((out[r] | in[r]) & Q2g) == 0) Q2g |= (1u << r);
        }
        bool cov_after = ((nplus_closed(Q1g) | nplus_closed(Q2g)) & all) == all;
        return {true, false, cov_after};
    }
};

void test_algB_on(const string& name, const Digraph& D) {
    uint32_t all = (1u << D.n) - 1u;
    int valid_v = 0, cov_before = 0, cov_after = 0;
    for (int r = 0; r < D.n; r++) {
        uint32_t A1, A2;
        if (!D.is_2acyclic(all ^ (1u << r), &A1, &A2)) continue;
        // Try both (A1, A2) and (A2, A1)
        auto [v1, b1, a1] = D.run_algB(A1, A2, 1u << r);
        auto [v2, b2, a2] = D.run_algB(A2, A1, 1u << r);
        if (v1 || v2) valid_v++;
        if (b1 || b2) cov_before++;
        if (a1 || a2) cov_after++;
    }
    cout << name << " (n=" << D.n << "): valid_r=" << valid_v << "/" << D.n
         << ", 2cov_before=" << cov_before << ", 2cov_after_absorb=" << cov_after << endl;
}

int main() {
    // 1. Test Algorithm B on P7, Core_C7_20arcs, Circ(9,{1,4,6})
    {
        Digraph P7(7); int st[3] = {1,2,4};
        for (int i = 0; i < 7; i++) for (int s : st) P7.add_arc(i, (i+s)%7);
        test_algB_on("P7", P7);
    }
    {
        Digraph C7(7);
        vector<pair<int,int>> arcs = {
            {0,1},{0,2},{0,4},{1,2},{1,5},{1,6},{2,3},{2,5},
            {3,0},{3,1},{3,6},{4,1},{4,2},{4,3},{5,0},{5,3},
            {5,4},{6,0},{6,4},{6,5}
        };
        for (auto [u, v] : arcs) C7.add_arc(u, v);
        test_algB_on("Core_C7_20arcs", C7);
    }
    {
        Digraph C9(9); int st[3] = {1,4,6};
        for (int i = 0; i < 9; i++) for (int s : st) C9.add_arc(i, (i+s)%9);
        test_algB_on("Circ(9,{1,4,6})", C9);
    }

    // 2. Test Algorithm B on ALL non-2-acyclic 3-in-regular oriented SC digraphs at n=8 (from 50k random)
    // AND check if ANY 8-vertex 3-dicritical oriented Delta^-<=3 digraph exists (min_deg >= 2)!
    mt19937 rng(42);
    int n = 8, non2 = 0, dicrit8 = 0, algB_pass = 0, algB_fail = 0;
    for (int t = 0; t < 80000; t++) {
        Digraph D(n);
        vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
        bool okb = true;
        for (int v = 0; v < n; v++) {
            shuffle(perm.begin(), perm.end(), rng);
            int deg = 0;
            for (int u : perm) {
                if (u == v || D.has_arc(v, u) || D.has_arc(u, v)) continue;
                D.add_arc(u, v);
                if (++deg == 3) break;
            }
            if (deg < 3) { okb = false; break; }
        }
        if (!okb || !D.is_sc()) continue;
        uint32_t all = (1u << n) - 1u;
        if (D.is_2acyclic(all)) continue;
        non2++;
        // Check if 3-dicritical (every D - v is 2-acyclic!)
        bool all_v_2a = true;
        for (int v = 0; v < n; v++) {
            if (!D.is_2acyclic(all ^ (1u << v))) { all_v_2a = false; break; }
        }
        if (all_v_2a) dicrit8++;
        // Test Algorithm B over all valid r
        bool okB = false;
        for (int r = 0; r < n && !okB; r++) {
            uint32_t A1, A2;
            if (!D.is_2acyclic(all ^ (1u << r), &A1, &A2)) continue;
            auto [v1, b1, a1] = D.run_algB(A1, A2, 1u << r);
            auto [v2, b2, a2] = D.run_algB(A2, A1, 1u << r);
            if (a1 || a2) okB = true;
        }
        if (okB) algB_pass++; else algB_fail++;
    }
    cout << "\nRandom 3-in-reg SC n=8 (80k trials): non2acyc=" << non2
         << ", 3-dicritical_n8=" << dicrit8
         << ", AlgB_pass=" << algB_pass << ", AlgB_fail=" << algB_fail << endl;
    return 0;
}
