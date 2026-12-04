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
    uint32_t n2(uint32_t mask) const {
        return n1(n1(mask));
    }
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
        if (!((forbid >> idx) & 1U)) {
            dfs(idx + 1, mask | (1U << idx), forbid | adj[idx] | (1U << idx));
        }
    };
    dfs(0, 0, 0);
    return qks;
}

int main() {
    mt19937 rng(42);
    int l3a_trials = 0, l3a_fails = 0;
    for (int m = 2; m <= 11; m++) {
        for (int t = 0; t < 400; t++) {
            Digraph H(m);
            double p = uniform_real_distribution<double>(0.1, 0.7)(rng);
            for (int i = 0; i < m; i++)
                for (int j = 0; j < m; j++)
                    if (i != j && uniform_real_distribution<double>(0, 1)(rng) < p)
                        H.add_arc(i, j);
            uint32_t S = H.sources();
            if (S == 0) continue;
            uint32_t full = (1U << m) - 1U;
            auto qA = get_qks_sub(H, full);
            auto qB = get_qks_sub(H, full ^ S);
            int minA = 1e9, minB = 1e9;
            for (auto q : qA) minA = min(minA, __builtin_popcount(q));
            for (auto q : qB) minB = min(minB, __builtin_popcount(q));
            l3a_trials++;
            if (minA + minB > m) {
                l3a_fails++;
                if (l3a_fails <= 5) {
                    cout << "Lemma 3.A FAIL: m=" << m << " minA=" << minA << " minB=" << minB
                         << " |S|=" << __builtin_popcount(S) << "\n";
                }
            }
        }
    }
    cout << "Test 1 (min|Q_A| + min|Q_B| <= m): trials=" << l3a_trials << " fails=" << l3a_fails << "\n";

    int case4_found = 0, case4_no_small_qk_in_C = 0;
    int case4_with_qk_in_H1_avoiding_S1 = 0;
    int case4_with_qk_in_H1_using_S1 = 0;
    int case4_B_large_src = 0;
    for (int trial = 0; trial < 150000; trial++) {
        int m2 = 2 + (rng() % 5);
        int s1_sz = m2 + 1 + (rng() % 4);
        int n1_sz = rng() % max(1, s1_sz - m2);
        int r1_sz = 1 + (rng() % 6);
        int m1 = s1_sz + n1_sz + r1_sz;
        int n = m1 + m2;
        if (n > 16 || m1 <= n / 2) continue;

        Digraph C(n);
        for (int v = s1_sz; v < s1_sz + n1_sz; v++) {
            int s = rng() % s1_sz;
            C.add_arc(s, v);
            for (int i = 0; i < s1_sz; i++) if (rng() % 3 == 0) C.add_arc(i, v);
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
        for (int x = s1_sz; x < m1; x++) {
            for (int y = m1; y < n; y++) {
                int r = rng() % 10;
                if (r < 7) C.add_arc(x, y);
                else if (r < 9) C.add_arc(y, x);
                else { C.add_arc(x, y); C.add_arc(y, x); }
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
        bool any_indep_H2_qk = false;
        for (uint32_t sub = 1; sub < (1U << m2); sub++) {
            uint32_t mask = sub << m1;
            bool indep = true;
            for (int i = m1; i < n && indep; i++)
                if ((mask >> i) & 1U)
                    if (C.out[i] & mask) indep = false;
            if (indep && C.n2(mask) == full) { any_indep_H2_qk = true; break; }
        }
        if (any_indep_H2_qk) continue;

        case4_found++;
        uint32_t B_2reach = 0;
        for (int x = 0; x < m1; x++) {
            if ((C.n2(1U << x) & H2_mask) == H2_mask) B_2reach |= (1U << x);
        }
        bool B_has_src = false;
        for (int x = 0; x < m1; x++) if ((B_2reach >> x) & 1U) {
            if ((C.in[x] & B_2reach) == 0) B_has_src = true;
        }
        if (__builtin_popcount(B_2reach) > n / 2 && B_has_src) case4_B_large_src++;

        int best_sz = 1e9;
        bool has_small_avoid_S1 = false;
        bool has_small_hit_S1 = false;
        vector<uint32_t> adj1(m1, 0);
        for (int i = 0; i < m1; i++) adj1[i] = (C.out[i] | C.in[i]) & H1_mask;
        function<void(int, uint32_t, uint32_t)> dfs1 = [&](int idx, uint32_t mask, uint32_t forbid) {
            if (__builtin_popcount(mask) > n / 2) return;
            if (idx == m1) {
                if (mask && C.n2(mask) == full) {
                    int sz = __builtin_popcount(mask);
                    if (sz < best_sz) best_sz = sz;
                    if ((mask & S1) == 0) has_small_avoid_S1 = true;
                    else has_small_hit_S1 = true;
                }
                return;
            }
            dfs1(idx + 1, mask, forbid);
            if (!((forbid >> idx) & 1U)) {
                dfs1(idx + 1, mask | (1U << idx), forbid | adj1[idx] | (1U << idx));
            }
        };
        dfs1(0, 0, 0);
        if (best_sz > n / 2) {
            case4_no_small_qk_in_C++;
            cout << "ALERT! Case 4 with NO small QK in C! n=" << n << " m1=" << m1 << " m2=" << m2 << "\n";
        }
        if (has_small_avoid_S1) case4_with_qk_in_H1_avoiding_S1++;
        if (has_small_hit_S1) case4_with_qk_in_H1_using_S1++;
    }
    cout << "Test 2 (Case 4 hunt): found=" << case4_found
         << " B_large_src=" << case4_B_large_src
         << " no_small_QK=" << case4_no_small_qk_in_C
         << " small_QK_avoid_S1=" << case4_with_qk_in_H1_avoiding_S1
         << " small_QK_hit_S1=" << case4_with_qk_in_H1_using_S1 << "\n";
    return 0;
}
