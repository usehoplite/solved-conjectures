#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t Nplus(uint32_t S) const {
        uint32_t res = 0;
        for (uint32_t m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    bool is_source_free(uint32_t sub) const {
        for (uint32_t m = sub; m; m &= m - 1) if ((in[__builtin_ctz(m)] & sub) == 0) return false;
        return true;
    }
    bool is_indep(uint32_t Q) const { return (Nplus(Q) & Q) == 0; }
    bool is_qk(uint32_t Q) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        if (!is_indep(Q)) return false;
        uint32_t d1 = Q | Nplus(Q);
        uint32_t d2 = d1 | Nplus(d1);
        return (d2 & all) == all;
    }
};

bool find_ok_bt(const Digraph& D, uint32_t rem, uint32_t& K) {
    if (rem == 0) return true;
    while (true) {
        uint32_t forced = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) forced |= (1u << v);
        }
        if (!forced) break;
        if (!D.is_indep(K | forced)) return false;
        K |= forced;
        rem &= ~(forced | D.Nplus(forced));
        if (rem == 0) return true;
    }
    int best = -1, best_d = 100;
    for (uint32_t m = rem; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        int d = __builtin_popcount(D.in[v] & rem);
        if (d < best_d) { best_d = d; best = v; }
    }
    if ((D.out[best] & K) == 0 && (D.in[best] & K) == 0) {
        uint32_t K2 = K | (1u << best);
        if (find_ok_bt(D, rem & ~((1u << best) | D.out[best]), K2)) { K = K2; return true; }
    }
    for (uint32_t m = D.in[best] & rem; m; m &= m - 1) {
        int u = __builtin_ctz(m);
        if ((D.out[u] & K) == 0 && (D.in[u] & K) == 0) {
            uint32_t K2 = K | (1u << u);
            if (find_ok_bt(D, rem & ~((1u << u) | D.out[u]), K2)) { K = K2; return true; }
        }
    }
    return false;
}
uint32_t get_ok(const Digraph& D, uint32_t sub) { uint32_t K=0; assert(find_ok_bt(D,sub,K)); return K; }

pair<uint32_t, uint32_t> construct_2okp_IS(const Digraph& D, uint32_t A1, uint32_t A2, uint32_t I) {
    uint32_t X = A2 & ~D.Nplus(A1);
    uint32_t tA1 = A1 | X, tA2 = A2 & ~X;
    uint32_t U = tA1 & ~D.Nplus(tA2);
    uint32_t R1 = 0;
    for (uint32_t m = I; m; m &= m - 1) {
        int r = __builtin_ctz(m);
        if ((D.in[r] & (U | tA2)) == 0) R1 |= (1u << r);
    }
    uint32_t KU = get_ok(D, U & ~D.Nplus(R1));
    uint32_t KW = get_ok(D, tA2 & ~(D.Nplus(R1) | D.Nplus(KU)));
    uint32_t Q1 = R1 | KU | KW;
    uint32_t B1ss = tA1 & ~KU;
    uint32_t Y0ss = tA2 & ~D.Nplus(B1ss);
    uint32_t R2 = 0;
    for (uint32_t m = I & ~R1; m; m &= m - 1) {
        int r = __builtin_ctz(m);
        if ((D.in[r] & (Y0ss | B1ss)) == 0) R2 |= (1u << r);
    }
    uint32_t KY0 = get_ok(D, Y0ss & ~D.Nplus(R2));
    uint32_t KB1 = get_ok(D, B1ss & ~(D.Nplus(R2) | D.Nplus(KY0)));
    uint32_t Q2 = R2 | KY0 | KB1;
    return {Q1, Q2};
}

bool check_t4(const Digraph& D, uint32_t A1, uint32_t A2, int r) {
    int lim = D.n / 2;
    uint32_t all = (1u << D.n) - 1u;
    uint32_t H = all & ~((1u << r) | D.out[r]);
    uint32_t K = 0, I_src = 0;
    while (H) {
        uint32_t srcs = 0, iso = 0;
        for (uint32_t m = H; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & H) == 0) {
                srcs |= (1u << v);
                if ((D.out[v] & H) == 0) iso |= (1u << v);
            }
        }
        if (!srcs) break;
        if (iso) { I_src |= iso; H &= ~iso; }
        else { int s = __builtin_ctz(srcs); K |= (1u << s); H &= ~((1u << s) | D.out[s]); }
    }
    uint32_t P[4] = {0,0,0,0};
    if (H) {
        auto p1 = construct_2okp_IS(D, A1 & H, A2 & H, 0);
        auto p2 = construct_2okp_IS(D, A2 & H, A1 & H, 0);
        P[0] = p1.first; P[1] = p1.second; P[2] = p2.first; P[3] = p2.second;
    }
    for (int i = 0; i < 4; i++) {
        uint32_t c1 = (1u << r) | K | P[i];
        if (D.is_qk(c1) && __builtin_popcount(c1) <= lim) return true;
        uint32_t c2 = K | P[i] | I_src;
        if (D.is_qk(c2) && __builtin_popcount(c2) <= lim) return true;
    }
    return false;
}

int main() {
    mt19937 rng(77777);
    // Build graphs specifically structured to break t4:
    // r -> v_1..v_d (d=1..3); v_i -> I_bad (size d+2..d+5, sinks or back-arcs to N^+[r]);
    // plus a source-free 2-OKP core H_core with arcs H_core -> r and optional arcs H_core -> N^+(r)
    int t4_fail_cnt = 0, dag_fail_on_t4_fail = 0, base_fail_on_t4_fail = 0;
    for (int trial = 0; trial < 100000; trial++) {
        int d = 1 + rng() % 3;          // |N^+(r)| = 1..3
        int m_bad = d + 2 + rng() % 3;  // |I_bad| = d+2..d+4
        int m_core = 3 + rng() % 4;     // |H_core| = 3..6
        int n = 1 + d + m_bad + m_core;
        if (n > 18) continue;
        Digraph D(n);
        int r = 0;
        // Assign each vertex in 1..n-1 to A1 or A2 (acyclic inside each part, ordered by index)
        uint32_t A1 = 0, A2 = 0;
        for (int v = 1; v < n; v++) {
            if (rng() % 2 == 0) A1 |= (1u << v);
            else A2 |= (1u << v);
        }
        if (!A1 || !A2) continue;
        auto ok_arc = [&](int u, int v) {
            if (u == v) return false;
            if (((A1 >> u) & 1u) && ((A1 >> v) & 1u)) return u < v;
            if (((A2 >> u) & 1u) && ((A2 >> v) & 1u)) return u < v;
            return true;
        };
        // r -> N^+(r) = {1..d}
        for (int v = 1; v <= d; v++) D.add_arc(r, v);
        // N^+(r) -> I_bad = {d+1 .. d+m_bad}
        for (int x = d + 1; x <= d + m_bad; x++) {
            int p = 1 + rng() % d;
            if (ok_arc(p, x)) D.add_arc(p, x);
            else {
                for (int q = 1; q <= d; q++) if (ok_arc(q, x)) { D.add_arc(q, x); break; }
            }
            // Optional extra arcs from N^+(r) to x, and back-arcs x -> N^+[r]
            for (int q = 1; q <= d; q++) if (ok_arc(q, x) && rng() % 3 == 0) D.add_arc(q, x);
            if (rng() % 4 == 0) D.add_arc(x, r);
            for (int q = 1; q <= d; q++) if (ok_arc(x, q) && rng() % 5 == 0) D.add_arc(x, q);
        }
        // Core H_core = {d+m_bad+1 .. n-1}: random source-free, all -> r
        int cs = d + m_bad + 1;
        for (int u = cs; u < n; u++) {
            D.add_arc(u, r);
            for (int v = cs; v < n; v++) if (ok_arc(u, v) && rng() % 3 == 0) D.add_arc(u, v);
            // Optional arcs core -> N^+(r) (skipping vertex 1 so 1 stays in S_r!)
            for (int q = 2; q <= d; q++) if (ok_arc(u, q) && rng() % 3 == 0) D.add_arc(u, q);
        }
        // Make core source-free
        uint32_t core = 0;
        for (int u = cs; u < n; u++) core |= (1u << u);
        for (int v = cs; v < n; v++) {
            if ((D.in[v] & core) == 0) {
                vector<int> cands;
                for (int u = cs; u < n; u++) if (ok_arc(u, v)) cands.push_back(u);
                if (!cands.empty()) D.add_arc(cands[rng() % cands.size()], v);
            }
        }
        uint32_t all = (1u << n) - 1u;
        if (!D.is_source_free(all) || D.is_source_free(all & ~1u)) continue;
        if (check_t4(D, A1, A2, r)) continue;
        t4_fail_cnt++;
        int lim = n / 2;
        bool ok_base = false, ok_dag = false;
        for (int sw = 0; sw < 2; sw++) {
            auto [Q1, Q2] = construct_2okp_IS(D, sw?A2:A1, sw?A1:A2, 1u << r);
            if (D.is_qk(Q1) && __builtin_popcount(Q1) <= lim) ok_base = ok_dag = true;
            if (D.is_qk(Q2) && __builtin_popcount(Q2) <= lim) ok_base = ok_dag = true;
            uint32_t Qd = (1u << r) | (Q2 & ~D.out[r]);
            if (D.is_qk(Qd) && __builtin_popcount(Qd) <= lim) ok_dag = true;
        }
        if (!ok_base) base_fail_on_t4_fail++;
        if (!ok_dag) {
            dag_fail_on_t4_fail++;
            if (dag_fail_on_t4_fail <= 3) {
                cout << "BOTH T4 AND DAG FAILED! n=" << n << " d=" << d << " m_bad=" << m_bad << " m_core=" << m_core << "\n";
                cout << "  A1=" << bitset<18>(A1) << " A2=" << bitset<18>(A2) << "\n";
                for (int u = 0; u < n; u++) {
                    cout << "  " << u << " -> ";
                    for (int v = 0; v < n; v++) if (D.has_arc(u, v)) cout << v << " ";
                    cout << "\n";
                }
            }
        }
    }
    cout << "[Targeted T4-Fail] t4_fail=" << t4_fail_cnt
         << " base_fail=" << base_fail_on_t4_fail
         << " dag_fail=" << dag_fail_on_t4_fail << "\n";
    return 0;
}
