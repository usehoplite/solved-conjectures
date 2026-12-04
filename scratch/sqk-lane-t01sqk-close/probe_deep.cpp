#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_is(uint32_t S) const {
        uint32_t x = S;
        while (x) {
            int u = __builtin_ctz(x);
            if (out[u] & S) return false;
            x &= x - 1;
        }
        return true;
    }
    uint32_t Nplus_closed(uint32_t S) const {
        uint32_t res = S, x = S;
        while (x) {
            int u = __builtin_ctz(x);
            res |= out[u];
            x &= x - 1;
        }
        return res;
    }
    bool is_qk(uint32_t Q, uint32_t mask) const {
        if ((Q & mask) != Q) return false;
        if (!is_is(Q)) return false;
        uint32_t d1 = Nplus_closed(Q) & mask;
        uint32_t d2 = Nplus_closed(d1) & mask;
        return d2 == mask;
    }
    bool is_t01_qk(uint32_t Q, int v, uint32_t mask) const {
        if (!is_qk(Q, mask)) return false;
        uint32_t d1 = Nplus_closed(Q) & mask;
        return (d1 >> v) & 1;
    }
    uint32_t find_qk_min(uint32_t mask) const {
        vector<int> verts;
        for (int i = 0; i < n; i++) if ((mask >> i) & 1) verts.push_back(i);
        int m = verts.size();
        for (int target = 1; target <= m; target++) {
            uint32_t best = 0;
            function<void(int, uint32_t, uint32_t, int)> dfs = [&](int idx, uint32_t cur, uint32_t forbidden, int sz) {
                if (best) return;
                if (sz == target) {
                    if (is_qk(cur, mask)) best = cur;
                    return;
                }
                if (idx == m || sz + (m - idx) < target) return;
                int u = verts[idx];
                if (!((forbidden >> u) & 1)) {
                    dfs(idx + 1, cur | (1u << u), forbidden | out[u] | in[u] | (1u << u), sz + 1);
                }
                dfs(idx + 1, cur, forbidden, sz);
            };
            dfs(0, 0, 0, 0);
            if (best) return best;
        }
        return 0;
    }
    uint32_t find_t01_sqk(int v, uint32_t mask, uint32_t allowed_sub, int max_sz) const {
        vector<int> verts;
        for (int i = 0; i < n; i++) if ((allowed_sub >> i) & 1) verts.push_back(i);
        int m = verts.size();
        uint32_t best = 0;
        function<void(int, uint32_t, uint32_t, int)> dfs = [&](int idx, uint32_t cur, uint32_t forbidden, int sz) {
            if (best) return;
            if (cur && is_t01_qk(cur, v, mask)) { best = cur; return; }
            if (sz == max_sz || idx == m) return;
            int u = verts[idx];
            if (!((forbidden >> u) & 1)) {
                dfs(idx + 1, cur | (1u << u), forbidden | out[u] | in[u] | (1u << u), sz + 1);
            }
            dfs(idx + 1, cur, forbidden, sz);
        };
        dfs(0, 0, 0, 0);
        return best;
    }
    uint32_t find_out_kernel(uint32_t mask) const {
        if (mask == 0) return 0;
        vector<int> verts;
        for (int i = 0; i < n; i++) if ((mask >> i) & 1) verts.push_back(i);
        int m = verts.size();
        uint32_t found = 0;
        bool has_found = false;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbidden) {
            if (has_found) return;
            if ((Nplus_closed(cur) & mask) == mask) { found = cur; has_found = true; return; }
            if (idx == m) return;
            int u = verts[idx];
            if (!((forbidden >> u) & 1)) {
                dfs(idx + 1, cur | (1u << u), forbidden | out[u] | in[u] | (1u << u));
            }
            dfs(idx + 1, cur, forbidden);
        };
        dfs(0, 0, 0);
        return has_found ? found : (1u << 30);
    }
    uint32_t build_2kp_qk(uint32_t X1, uint32_t X2) const {
        uint32_t K1 = find_out_kernel(X1);
        if (K1 & (1u << 30)) return (1u << 30);
        uint32_t X2_rem = X2 & ~Nplus_closed(K1);
        uint32_t K2 = find_out_kernel(X2_rem);
        if (K2 & (1u << 30)) return (1u << 30);
        uint32_t K1p = K1 & ~Nplus_closed(K2);
        return K1p | K2;
    }
    // Build T01-QK of H[mask] for v using 2-KP on mask \ N+[v]
    uint32_t build_2kp_t01_qk(int v, uint32_t mask, uint32_t mA1, uint32_t mA2, bool swap_order=false) const {
        uint32_t Npv = Nplus_closed(1u << v);
        uint32_t U = mask & ~Npv;
        uint32_t Q0 = swap_order ? build_2kp_qk(U & mA2, U & mA1) : build_2kp_qk(U & mA1, U & mA2);
        return (Nplus_closed(Q0) & (1u << v)) ? Q0 : (Q0 | (1u << v));
    }
};

mt19937 rng(12345);

// Stress-test 2-KP with SPARSE / HIGH-IS graphs!
void test_2kp_sparse() {
    cout << "=== STRESS-TESTING 2-KP (SPARSE / HIGH-IS) ===" << endl;
    int total_sf = 0, q1_big = 0;
    int v_not_in_Q1 = 0, v_not_in_Q1_R_t01 = 0, v_not_in_Q1_2kp_R_ok = 0;
    int v_in_Q1_even = 0, v_in_Q1_even_Rv_t01 = 0, v_in_Q1_even_2kp_Rv_ok = 0;
    int v_in_Q1_odd = 0, v_in_Q1_odd_R_t01 = 0, v_in_Q1_odd_Rv_t01 = 0, v_in_Q1_odd_2kp_R_ok = 0, v_in_Q1_odd_2kp_Rv_ok = 0;
    int v_in_Q1_odd_Rv_fail = 0;
    int any_fail = 0;

    for (int trial = 0; trial < 200000; trial++) {
        int m = 5 + rng() % 8; // 5..12
        Digraph G(m);
        // Pick a large independent set I of size > m/2 (or random sparse 2-KP)
        int s1 = 1 + rng() % (m - 1);
        uint32_t mA1 = 0, mA2 = 0;
        vector<int> A1, A2;
        for (int i = 0; i < s1; i++) { A1.push_back(i); mA1 |= (1u << i); }
        for (int i = s1; i < m; i++) { A2.push_back(i); mA2 |= (1u << i); }

        bool bias_large_is = (rng() % 2 == 0);
        if (bias_large_is) {
            // Make A1 bipartite with one large side, or sparse acyclic
            int szI = m / 2 + 1;
            uint32_t I_mask = 0;
            vector<int> perm(m); iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), rng);
            for (int i = 0; i < szI; i++) I_mask |= (1u << perm[i]);
            // Keep A1 and A2 acyclic or bipartite AND no edges inside I_mask
            vector<int> ord1 = A1, ord2 = A2;
            shuffle(ord1.begin(), ord1.end(), rng);
            shuffle(ord2.begin(), ord2.end(), rng);
            double p_in = 0.2 + 0.5 * (rng() % 100) / 100.0;
            double p_cr = 0.1 + 0.4 * (rng() % 100) / 100.0;
            for (int i = 0; i < (int)ord1.size(); i++)
                for (int j = i + 1; j < (int)ord1.size(); j++) {
                    int u = ord1[i], w = ord1[j];
                    if (((I_mask >> u) & 1) && ((I_mask >> w) & 1)) continue;
                    if ((rng() % 1000) < p_in * 1000) G.add(u, w);
                }
            for (int i = 0; i < (int)ord2.size(); i++)
                for (int j = i + 1; j < (int)ord2.size(); j++) {
                    int u = ord2[i], w = ord2[j];
                    if (((I_mask >> u) & 1) && ((I_mask >> w) & 1)) continue;
                    if ((rng() % 1000) < p_in * 1000) G.add(u, w);
                }
            for (int u : A1) for (int w : A2) {
                if (((I_mask >> u) & 1) && ((I_mask >> w) & 1)) continue;
                if ((rng() % 1000) < p_cr * 1000) G.add(u, w);
                if ((rng() % 1000) < p_cr * 1000) G.add(w, u);
            }
        } else {
            // Very sparse general 2-acyclic
            double p = 0.08 + 0.25 * (rng() % 100) / 100.0;
            for (int i = 0; i < (int)A1.size(); i++)
                for (int j = i + 1; j < (int)A1.size(); j++)
                    if ((rng() % 1000) < p * 1000) G.add(A1[i], A1[j]);
            for (int i = 0; i < (int)A2.size(); i++)
                for (int j = i + 1; j < (int)A2.size(); j++)
                    if ((rng() % 1000) < p * 1000) G.add(A2[i], A2[j]);
            for (int u : A1) for (int w : A2) {
                if ((rng() % 1000) < p * 1000) G.add(u, w);
                if ((rng() % 1000) < p * 1000) G.add(w, u);
            }
        }
        if (!G.is_sf()) continue;
        total_sf++;
        int v = A1[rng() % A1.size()];
        uint32_t full = (1u << m) - 1;

        uint32_t Q1 = G.build_2kp_t01_qk(v, full, mA1, mA2, false);
        // Shrink Q1 to inclusion-minimal T01-QK
        bool changed = true;
        while (changed) {
            changed = false;
            for (int i = 0; i < m; i++) {
                if ((Q1 >> i) & 1) {
                    if (G.is_t01_qk(Q1 ^ (1u << i), v, full)) {
                        Q1 ^= (1u << i);
                        changed = true;
                        break;
                    }
                }
            }
        }
        if (__builtin_popcount(Q1) <= m / 2) continue;
        q1_big++;

        if (!G.find_t01_sqk(v, full, full, m / 2)) any_fail++;

        uint32_t R = full ^ Q1;
        uint32_t Rv = R | (1u << v);
        bool v_in_Q1 = (Q1 >> v) & 1;

        if (!v_in_Q1) {
            v_not_in_Q1++;
            if (G.find_t01_sqk(v, full, R, m / 2)) v_not_in_Q1_R_t01++;
            uint32_t c1 = G.build_2kp_qk(R & mA1, R & mA2);
            uint32_t c2 = G.build_2kp_qk(R & mA2, R & mA1);
            uint32_t c3 = G.build_2kp_t01_qk(v, R, mA1, mA2, false);
            uint32_t c4 = G.build_2kp_t01_qk(v, R, mA1, mA2, true);
            if (G.is_t01_qk(c1, v, full) || G.is_t01_qk(c2, v, full) ||
                G.is_t01_qk(c3, v, full) || G.is_t01_qk(c4, v, full)) {
                v_not_in_Q1_2kp_R_ok++;
            }
        } else {
            if (m % 2 == 0) {
                v_in_Q1_even++;
                if (G.find_t01_sqk(v, full, Rv, m / 2)) v_in_Q1_even_Rv_t01++;
                uint32_t c1 = G.build_2kp_qk(Rv & mA1, Rv & mA2);
                uint32_t c2 = G.build_2kp_qk(Rv & mA2, Rv & mA1);
                uint32_t c3 = G.build_2kp_t01_qk(v, Rv, mA1, mA2, false);
                uint32_t c4 = G.build_2kp_t01_qk(v, Rv, mA1, mA2, true);
                if ((__builtin_popcount(c1) <= m/2 && G.is_t01_qk(c1, v, full)) ||
                    (__builtin_popcount(c2) <= m/2 && G.is_t01_qk(c2, v, full)) ||
                    (__builtin_popcount(c3) <= m/2 && G.is_t01_qk(c3, v, full)) ||
                    (__builtin_popcount(c4) <= m/2 && G.is_t01_qk(c4, v, full))) {
                    v_in_Q1_even_2kp_Rv_ok++;
                }
            } else {
                v_in_Q1_odd++;
                bool r_ok = G.find_t01_sqk(v, full, R, m / 2);
                bool rv_ok = G.find_t01_sqk(v, full, Rv, m / 2);
                if (r_ok) v_in_Q1_odd_R_t01++;
                if (rv_ok) v_in_Q1_odd_Rv_t01++;
                else v_in_Q1_odd_Rv_fail++;
                uint32_t c1 = G.build_2kp_qk(R & mA1, R & mA2);
                uint32_t c2 = G.build_2kp_qk(R & mA2, R & mA1);
                if (G.is_t01_qk(c1, v, full) || G.is_t01_qk(c2, v, full)) v_in_Q1_odd_2kp_R_ok++;
                uint32_t d1 = G.build_2kp_qk(Rv & mA1, Rv & mA2);
                uint32_t d2 = G.build_2kp_qk(Rv & mA2, Rv & mA1);
                if ((__builtin_popcount(d1) <= m/2 && G.is_t01_qk(d1, v, full)) ||
                    (__builtin_popcount(d2) <= m/2 && G.is_t01_qk(d2, v, full))) {
                    v_in_Q1_odd_2kp_Rv_ok++;
                }
            }
        }
    }
    cout << "total_sf=" << total_sf << " q1_big=" << q1_big << " any_fail=" << any_fail << endl;
    cout << "v_not_in_Q1=" << v_not_in_Q1 << " R_t01=" << v_not_in_Q1_R_t01 << " 2kp_R_ok=" << v_not_in_Q1_2kp_R_ok << endl;
    cout << "v_in_Q1_even=" << v_in_Q1_even << " Rv_t01=" << v_in_Q1_even_Rv_t01 << " 2kp_Rv_ok=" << v_in_Q1_even_2kp_Rv_ok << endl;
    cout << "v_in_Q1_odd=" << v_in_Q1_odd << " R_t01=" << v_in_Q1_odd_R_t01 << " Rv_t01=" << v_in_Q1_odd_Rv_t01
         << " 2kp_R_ok=" << v_in_Q1_odd_2kp_R_ok << " 2kp_Rv_ok=" << v_in_Q1_odd_2kp_Rv_ok
         << " Rv_fail=" << v_in_Q1_odd_Rv_fail << endl;
}

void gen_cograph(Digraph &G, const vector<int> &verts) {
    int k = verts.size();
    if (k <= 1) return;
    bool is_join = (rng() % 2);
    int split = 1 + rng() % (k - 1);
    vector<int> A(verts.begin(), verts.begin() + split);
    vector<int> B(verts.begin() + split, verts.end());
    gen_cograph(G, A);
    gen_cograph(G, B);
    if (is_join) {
        for (int u : A) for (int w : B) {
            int r = rng() % 3;
            if (r == 0) G.add(u, w);
            else if (r == 1) G.add(w, u);
            else { G.add(u, w); G.add(w, u); }
        }
    }
}

void test_cograph_wstar() {
    cout << "\n=== TESTING COGRAPH HEAVY JOIN W* STRUCTURE ===" << endl;
    int s_fail_v_in_S = 0, wstar_min_qk_ok = 0, wstar_min_qk_big = 0;
    int wstar_size_gt_half = 0;
    for (int trial = 0; trial < 50000; trial++) {
        int m = 5 + rng() % 8;
        int szL = m / 2 + 1 + rng() % (m - m / 2 - 1);
        int szS = m - szL;
        if (szS <= 0) continue;
        Digraph G(m);
        vector<int> L, S;
        uint32_t mL = 0, mS = 0;
        for (int i = 0; i < szL; i++) { L.push_back(i); mL |= (1u << i); }
        for (int i = szL; i < m; i++) { S.push_back(i); mS |= (1u << i); }
        int split = 1 + rng() % (szL - 1);
        vector<int> L1(L.begin(), L.begin() + split), L2(L.begin() + split, L.end());
        gen_cograph(G, L1);
        gen_cograph(G, L2);
        gen_cograph(G, S);
        for (int u : L) for (int w : S) {
            int r = rng() % 3;
            if (r == 0) G.add(u, w);
            else if (r == 1) G.add(w, u);
            else { G.add(u, w); G.add(w, u); }
        }
        if (!G.is_sf()) continue;
        bool has_sall = false;
        for (int s : S) if ((G.in[s] & mL) == 0) has_sall = true;
        if (has_sall) continue;
        if (G.is_is(mL)) continue;
        uint32_t srcL = 0;
        for (int u : L) if ((G.in[u] & mL) == 0) srcL |= (1u << u);
        if (srcL == 0) continue;

        uint32_t full = (1u << m) - 1;
        for (int v : S) {
            if (G.find_t01_sqk(v, full, mS, m / 2)) continue;
            s_fail_v_in_S++;
            // Take ANY T01-QK Q_S of H[S] for v
            uint32_t Q_S = G.find_t01_sqk(v, mS, mS, szS);
            assert(Q_S);
            uint32_t N1S = G.Nplus_closed(Q_S) & mS;
            uint32_t Wstar = mL & ~G.Nplus_closed(N1S);
            assert(Wstar != 0);
            if (__builtin_popcount(Wstar) > m / 2) wstar_size_gt_half++;
            uint32_t Qstar = G.find_qk_min(Wstar);
            if (__builtin_popcount(Qstar) <= m / 2) wstar_min_qk_ok++;
            else wstar_min_qk_big++;
        }
    }
    cout << "s_fail_v_in_S=" << s_fail_v_in_S
         << " wstar_size_gt_half=" << wstar_size_gt_half
         << " wstar_min_qk_ok=" << wstar_min_qk_ok
         << " wstar_min_qk_big=" << wstar_min_qk_big << endl;
}

int main() {
    test_2kp_sparse();
    test_cograph_wstar();
    return 0;
}
