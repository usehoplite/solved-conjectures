#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1U << v);
        in[v] |= (1U << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1U; }
    uint32_t sources() const {
        uint32_t s = 0;
        for (int i = 0; i < n; i++) if (in[i] == 0) s |= (1U << i);
        return s;
    }
    uint32_t n1(uint32_t mask) const {
        uint32_t res = mask;
        for (int i = 0; i < n; i++) if ((mask >> i) & 1U) res |= out[i];
        return res;
    }
    uint32_t n2(uint32_t mask) const { return n1(n1(mask)); }
};

vector<uint32_t> get_qks_sub(const Digraph& D, uint32_t sub) {
    vector<int> verts;
    for (int i = 0; i < D.n; i++) if ((sub >> i) & 1U) verts.push_back(i);
    int k = verts.size();
    vector<uint32_t> adj(k, 0), out_sub(k, 0);
    for (int i = 0; i < k; i++) {
        int u = verts[i];
        for (int j = 0; j < k; j++) {
            int v = verts[j];
            if (D.has_arc(u, v)) out_sub[i] |= (1U << j);
            if (D.has_arc(u, v) || D.has_arc(v, u)) adj[i] |= (1U << j);
        }
    }
    uint32_t full = (1U << k) - 1U;
    vector<uint32_t> qks;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t mask, uint32_t forbid) {
        if (idx == k) {
            uint32_t d1 = mask;
            for (int i = 0; i < k; i++) if ((mask >> i) & 1U) d1 |= out_sub[i];
            uint32_t d2 = d1;
            for (int i = 0; i < k; i++) if ((d1 >> i) & 1U) d2 |= out_sub[i];
            if ((d2 & full) == full) {
                uint32_t orig = 0;
                for (int i = 0; i < k; i++) if ((mask >> i) & 1U) orig |= (1U << verts[i]);
                qks.push_back(orig);
            }
            return;
        }
        dfs(idx + 1, mask, forbid);
        if (!((forbid >> idx) & 1U))
            dfs(idx + 1, mask | (1U << idx), forbid | adj[idx] | (1U << idx));
    };
    dfs(0, 0, 0);
    return qks;
}

int main() {
    mt19937 rng(12345);
    int case4_cnt = 0;
    int all_QB_fail_C = 0;
    int all_QB_small_fail_C = 0;
    int min_QB_fail_C = 0;
    int no_small_QK = 0;

    for (int trial = 0; trial < 100000; trial++) {
        int m2 = 2 + (rng() % 4);
        int s1_sz = m2 + 1 + (rng() % 3);
        int n1_sz = rng() % max(1, s1_sz - m2);
        int r1_sz = 2 + (rng() % 6);
        int m1 = s1_sz + n1_sz + r1_sz;
        int n = m1 + m2;
        if (n > 15 || m1 <= n / 2) continue;

        Digraph C(n);
        for (int v = s1_sz; v < s1_sz + n1_sz; v++) {
            int s = rng() % s1_sz;
            C.add_arc(s, v);
            for (int i = 0; i < s1_sz; i++) if (rng() % 4 == 0) C.add_arc(i, v);
        }
        for (int u = s1_sz; u < m1; u++)
            for (int v = s1_sz; v < m1; v++)
                if (u != v && (rng() % 3 == 0)) C.add_arc(u, v);
        for (int v = s1_sz + n1_sz; v < m1; v++) {
            if ((C.in[v] & ((1U << m1) - 1U)) == 0) {
                int u = s1_sz + (rng() % (n1_sz + r1_sz));
                if (u == v) u = (v == s1_sz + n1_sz ? (m1 - 1) : (v - 1));
                if (u != v) C.add_arc(u, v);
            }
        }
        for (int u = m1; u < n; u++)
            for (int v = m1; v < n; v++)
                if (u != v && (rng() % 3 == 0)) C.add_arc(u, v);

        int up_cnt = 1 + (rng() % m2);
        for (int u = m1; u < m1 + up_cnt; u++)
            for (int s = 0; s < s1_sz; s++) C.add_arc(u, s);
        for (int u = m1 + up_cnt; u < n; u++) {
            for (int s = 0; s < s1_sz; s++) {
                int r = rng() % 5;
                if (r < 3) C.add_arc(s, u);
                else if (r == 3) C.add_arc(u, s);
                else { C.add_arc(s, u); C.add_arc(u, s); }
            }
        }
        int mode = rng() % 3;
        for (int x = s1_sz; x < m1; x++) {
            for (int y = m1; y < n; y++) {
                int r = rng() % 10;
                if (mode == 0) {
                    if (r < 6) C.add_arc(x, y); else C.add_arc(y, x);
                } else if (mode == 1) {
                    if (r < 3) C.add_arc(x, y); else C.add_arc(y, x);
                } else {
                    if (x < s1_sz + (m1 - s1_sz)/2) C.add_arc(y, x);
                    else C.add_arc(x, y);
                }
            }
        }
        if (C.sources() != 0) continue;
        uint32_t H1_mask = (1U << m1) - 1U;
        uint32_t H2_mask = ((1U << n) - 1U) ^ H1_mask;
        uint32_t S1 = 0;
        for (int i = 0; i < m1; i++) if ((C.in[i] & H1_mask) == 0) S1 |= (1U << i);
        uint32_t N1 = 0;
        for (int i = 0; i < m1; i++) if ((S1 >> i) & 1U) N1 |= (C.out[i] & H1_mask);
        N1 &= ~S1;
        if (__builtin_popcount(S1) <= __builtin_popcount(N1) + m2) continue;
        uint32_t U_P = H2_mask & ~C.n1(S1);
        if (U_P == 0) continue;

        uint32_t full = (1U << n) - 1U;
        bool any_H2_qk = false;
        for (uint32_t sub = 1; sub < (1U << m2); sub++) {
            uint32_t mask = sub << m1;
            bool indep = true;
            for (int i = m1; i < n && indep; i++)
                if ((mask >> i) & 1U)
                    if (C.out[i] & mask) indep = false;
            if (indep && C.n2(mask) == full) { any_H2_qk = true; break; }
        }
        if (any_H2_qk) continue;

        auto qAs = get_qks_sub(C, H1_mask);
        int minA = 1e9;
        for (auto q : qAs) minA = min(minA, __builtin_popcount(q));
        if (minA <= n / 2) continue;

        case4_cnt++;
        auto qBs = get_qks_sub(C, H1_mask ^ S1);
        int minB = 1e9;
        for (auto q : qBs) minB = min(minB, __builtin_popcount(q));

        bool any_qb_ok = false, any_small_qb_ok = false, min_qb_ok = false;
        for (auto q : qBs) {
            if (C.n2(q) == full) {
                any_qb_ok = true;
                if (__builtin_popcount(q) <= n / 2) any_small_qb_ok = true;
                if (__builtin_popcount(q) == minB) min_qb_ok = true;
            }
        }
        if (!any_qb_ok) all_QB_fail_C++;
        if (!any_small_qb_ok) {
            all_QB_small_fail_C++;
            if (all_QB_small_fail_C <= 5) {
                cout << "FOUND all_QB_small_fail_C! n=" << n << " m1=" << m1 << " m2=" << m2
                     << " |S1|=" << __builtin_popcount(S1) << " |N1|=" << __builtin_popcount(N1)
                     << " |U_P|=" << __builtin_popcount(U_P) << " minA=" << minA << " minB=" << minB << "\n";
            }
        }
        if (!min_qb_ok) min_QB_fail_C++;

        bool any_small = any_small_qb_ok;
        if (!any_small) {
            vector<uint32_t> adj1(m1, 0);
            for (int i = 0; i < m1; i++) adj1[i] = (C.out[i] | C.in[i]) & H1_mask;
            function<void(int, uint32_t, uint32_t)> dfs1 = [&](int idx, uint32_t mask, uint32_t forbid) {
                if (any_small || __builtin_popcount(mask) > n / 2) return;
                if (idx == m1) {
                    if (mask && C.n2(mask) == full) any_small = true;
                    return;
                }
                dfs1(idx + 1, mask, forbid);
                if (!((forbid >> idx) & 1U))
                    dfs1(idx + 1, mask | (1U << idx), forbid | adj1[idx] | (1U << idx));
            };
            dfs1(0, 0, 0);
        }
        if (!any_small) {
            no_small_QK++;
            cout << "COUNTEREXAMPLE TO CASE 4! n=" << n << "\n";
        }
    }
    cout << "True Case 4 (minA > n/2): cnt=" << case4_cnt
         << " all_QB_fail=" << all_QB_fail_C
         << " all_QB_small_fail=" << all_QB_small_fail_C
         << " min_QB_fail=" << min_QB_fail_C
         << " no_small_QK=" << no_small_QK << "\n";
    return 0;
}
