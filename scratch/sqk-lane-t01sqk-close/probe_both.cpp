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
};

mt19937 rng(42);

void gen_kp_edges(Digraph &G, const vector<int> &A, bool allow_digons) {
    int k = A.size();
    if (k <= 1) return;
    int mode = rng() % 3;
    if (mode == 0) {
        vector<int> perm = A;
        shuffle(perm.begin(), perm.end(), rng);
        double p = 0.2 + 0.6 * (rng() % 100) / 100.0;
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++)
                if ((rng() % 1000) < p * 1000) G.add(perm[i], perm[j]);
    } else if (mode == 1) {
        vector<int> col(k);
        for (int i = 0; i < k; i++) col[i] = rng() % 2;
        double p = 0.3 + 0.5 * (rng() % 100) / 100.0;
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++) {
                if (col[i] != col[j]) {
                    if ((rng() % 1000) < p * 1000) G.add(A[i], A[j]);
                    if (allow_digons && (rng() % 1000) < p * 1000) G.add(A[j], A[i]);
                }
            }
    } else {
        vector<int> col(k);
        for (int i = 0; i < k; i++) col[i] = rng() % 2;
        double p = 0.4 + 0.5 * (rng() % 100) / 100.0;
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++) {
                if (col[i] != col[j] && (rng() % 1000) < p * 1000) {
                    if (rng() % 2) G.add(A[i], A[j]);
                    else G.add(A[j], A[i]);
                }
            }
    }
}

uint32_t build_2kp_qk(const Digraph &G, uint32_t X1, uint32_t X2) {
    uint32_t K1 = G.find_out_kernel(X1);
    if (K1 & (1u << 30)) return (1u << 30);
    uint32_t X2_rem = X2 & ~G.Nplus_closed(K1);
    uint32_t K2 = G.find_out_kernel(X2_rem);
    if (K2 & (1u << 30)) return (1u << 30);
    uint32_t K1p = K1 & ~G.Nplus_closed(K2);
    return K1p | K2;
}

void test_2kp() {
    cout << "=== TESTING 2-KP T01-SQK ===" << endl;
    int total = 0, q1_big = 0;
    int comp_v_in_Q1 = 0, comp_v_not_in_Q1 = 0;
    int comp_v_not_in_Q1_M1M2_ok = 0, comp_v_in_Q1_M1M2_ok = 0;
    int odd_v_in_Q1_cases = 0, odd_v_in_Q1_M1M2_ok = 0, odd_v_in_Q1_R_has_t01 = 0;
    int odd_v_in_Q1_Rv_has_t01 = 0;
    int any_fail_2kp = 0;

    for (int trial = 0; trial < 30000; trial++) {
        int m = 5 + rng() % 8; // 5..12
        int s1 = 1 + rng() % (m - 1);
        Digraph G(m);
        vector<int> A1, A2;
        uint32_t mA1 = 0, mA2 = 0;
        for (int i = 0; i < s1; i++) { A1.push_back(i); mA1 |= (1u << i); }
        for (int i = s1; i < m; i++) { A2.push_back(i); mA2 |= (1u << i); }
        gen_kp_edges(G, A1, true);
        gen_kp_edges(G, A2, true);
        double p = 0.15 + 0.5 * (rng() % 100) / 100.0;
        for (int u : A1) for (int w : A2) {
            if ((rng() % 1000) < p * 1000) G.add(u, w);
            if ((rng() % 1000) < p * 1000) G.add(w, u);
        }
        if (!G.is_sf()) continue;
        total++;
        int v = A1[rng() % A1.size()];
        uint32_t full = (1u << m) - 1;

        uint32_t Npv = G.Nplus_closed(1u << v);
        uint32_t U = full & ~Npv;
        uint32_t Q0 = build_2kp_qk(G, U & mA1, U & mA2);
        uint32_t Q1 = (G.Nplus_closed(Q0) & (1u << v)) ? Q0 : (Q0 | (1u << v));
        assert(G.is_t01_qk(Q1, v, full));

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

        uint32_t R = full ^ Q1;
        bool v_in_Q1 = (Q1 >> v) & 1;
        if (!v_in_Q1) {
            comp_v_not_in_Q1++;
            uint32_t Q2a = build_2kp_qk(G, R & mA1, R & mA2);
            uint32_t Q2b = build_2kp_qk(G, R & mA2, R & mA1);
            uint32_t UR = R & ~Npv;
            uint32_t Q2c0 = build_2kp_qk(G, UR & mA1, UR & mA2);
            uint32_t Q2c = (G.Nplus_closed(Q2c0) & (1u << v)) ? Q2c0 : (Q2c0 | (1u << v));
            if (G.is_t01_qk(Q2a, v, full) || G.is_t01_qk(Q2b, v, full) || G.is_t01_qk(Q2c, v, full)) {
                comp_v_not_in_Q1_M1M2_ok++;
            }
        } else {
            comp_v_in_Q1++;
            uint32_t Rv = R | (1u << v);
            uint32_t Q2a = build_2kp_qk(G, Rv & mA1, Rv & mA2);
            uint32_t Q2b = build_2kp_qk(G, Rv & mA2, Rv & mA1);
            if ((__builtin_popcount(Q2a) <= m/2 && G.is_t01_qk(Q2a, v, full)) ||
                (__builtin_popcount(Q2b) <= m/2 && G.is_t01_qk(Q2b, v, full))) {
                comp_v_in_Q1_M1M2_ok++;
            }
            if (m % 2 == 1) {
                odd_v_in_Q1_cases++;
                if ((__builtin_popcount(Q2a) <= m/2 && G.is_t01_qk(Q2a, v, full)) ||
                    (__builtin_popcount(Q2b) <= m/2 && G.is_t01_qk(Q2b, v, full))) {
                    odd_v_in_Q1_M1M2_ok++;
                }
                if (G.find_t01_sqk(v, full, R, m/2)) odd_v_in_Q1_R_has_t01++;
                if (G.find_t01_sqk(v, full, Rv, m/2)) odd_v_in_Q1_Rv_has_t01++;
            }
        }
        if (!G.find_t01_sqk(v, full, full, m/2)) any_fail_2kp++;
    }
    cout << "total_sf=" << total << " q1_big=" << q1_big << " any_fail_2kp=" << any_fail_2kp << endl;
    cout << "v_not_in_Q1=" << comp_v_not_in_Q1 << " M1M2_ok=" << comp_v_not_in_Q1_M1M2_ok << endl;
    cout << "v_in_Q1=" << comp_v_in_Q1 << " M1M2_ok=" << comp_v_in_Q1_M1M2_ok << endl;
    cout << "odd_v_in_Q1=" << odd_v_in_Q1_cases
         << " M1M2_ok=" << odd_v_in_Q1_M1M2_ok
         << " R_has_t01=" << odd_v_in_Q1_R_has_t01
         << " Rv_has_t01=" << odd_v_in_Q1_Rv_has_t01 << endl;
}

void gen_cograph(Digraph &G, const vector<int> &verts, bool root_is_join = false) {
    int k = verts.size();
    if (k <= 1) return;
    bool is_join = root_is_join ? true : (rng() % 2);
    int split = 1 + rng() % (k - 1);
    vector<int> A(verts.begin(), verts.begin() + split);
    vector<int> B(verts.begin() + split, verts.end());
    gen_cograph(G, A, false);
    gen_cograph(G, B, false);
    if (is_join) {
        for (int u : A) for (int w : B) {
            int r = rng() % 3;
            if (r == 0) G.add(u, w);
            else if (r == 1) G.add(w, u);
            else { G.add(u, w); G.add(w, u); }
        }
    }
}

void test_cograph_heavy_join() {
    cout << "\n=== TESTING COGRAPH HEAVY JOIN ===" << endl;
    int total_heavy = 0;
    int v_in_S = 0, v_in_S_S_has_t01 = 0, v_in_S_L_has_t01 = 0;
    int v_in_L = 0, v_in_L_S_has_t01 = 0, v_in_L_L_has_t01 = 0;
    int v_in_L_src = 0, v_in_L_src_S_has_t01 = 0, v_in_L_src_L_has_t01 = 0;
    int v_in_L_nonsrc = 0, v_in_L_nonsrc_S_has_t01 = 0, v_in_L_nonsrc_L_has_t01 = 0;
    int any_fail = 0;

    for (int trial = 0; trial < 30000; trial++) {
        int m = 5 + rng() % 8; // 5..12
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
        gen_cograph(G, L1, false);
        gen_cograph(G, L2, false);
        gen_cograph(G, S, false);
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

        total_heavy++;
        uint32_t full = (1u << m) - 1;
        for (int v = 0; v < m; v++) {
            bool inS = (mS >> v) & 1;
            uint32_t qS = G.find_t01_sqk(v, full, mS, m / 2);
            uint32_t qL = G.find_t01_sqk(v, full, mL, m / 2);
            if (!qS && !qL) any_fail++;
            if (inS) {
                v_in_S++;
                if (qS) v_in_S_S_has_t01++;
                if (qL) v_in_S_L_has_t01++;
            } else {
                v_in_L++;
                if (qS) v_in_L_S_has_t01++;
                if (qL) v_in_L_L_has_t01++;
                if ((srcL >> v) & 1) {
                    v_in_L_src++;
                    if (qS) v_in_L_src_S_has_t01++;
                    if (qL) v_in_L_src_L_has_t01++;
                } else {
                    v_in_L_nonsrc++;
                    if (qS) v_in_L_nonsrc_S_has_t01++;
                    if (qL) v_in_L_nonsrc_L_has_t01++;
                }
            }
        }
    }
    cout << "total_heavy_graphs=" << total_heavy << " any_fail=" << any_fail << endl;
    cout << "v_in_S=" << v_in_S << " S_ok=" << v_in_S_S_has_t01 << " L_ok=" << v_in_S_L_has_t01 << endl;
    cout << "v_in_L=" << v_in_L << " S_ok=" << v_in_L_S_has_t01 << " L_ok=" << v_in_L_L_has_t01 << endl;
    cout << "  v_in_L_src=" << v_in_L_src << " S_ok=" << v_in_L_src_S_has_t01 << " L_ok=" << v_in_L_src_L_has_t01 << endl;
    cout << "  v_in_L_nonsrc=" << v_in_L_nonsrc << " S_ok=" << v_in_L_nonsrc_S_has_t01 << " L_ok=" << v_in_L_nonsrc_L_has_t01 << endl;
}

int main() {
    test_2kp();
    test_cograph_heavy_join();
    return 0;
}
