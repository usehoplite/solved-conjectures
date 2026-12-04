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
        for (uint32_t m = sub; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((in[v] & sub) == 0) return false;
        }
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

uint32_t get_ok(const Digraph& D, uint32_t sub) {
    uint32_t K = 0;
    bool ok = find_ok_bt(D, sub, K);
    assert(ok);
    return K;
}

pair<uint32_t, uint32_t> construct_2okp_IS(const Digraph& D, uint32_t A1, uint32_t A2, uint32_t I) {
    uint32_t X = A2 & ~D.Nplus(A1);
    uint32_t tA1 = A1 | X;
    uint32_t tA2 = A2 & ~X;
    uint32_t U = tA1 & ~D.Nplus(tA2);
    uint32_t R1 = 0;
    for (uint32_t m = I; m; m &= m - 1) {
        int r = __builtin_ctz(m);
        if ((D.in[r] & (U | tA2)) == 0) R1 |= (1u << r);
    }
    uint32_t UR1 = U & ~D.Nplus(R1);
    uint32_t KU = get_ok(D, UR1);
    uint32_t WR1 = tA2 & ~(D.Nplus(R1) | D.Nplus(KU));
    uint32_t KW = get_ok(D, WR1);
    uint32_t Q1 = R1 | KU | KW;

    uint32_t B1ss = tA1 & ~KU;
    uint32_t Y0ss = tA2 & ~D.Nplus(B1ss);
    uint32_t R2 = 0;
    for (uint32_t m = I & ~R1; m; m &= m - 1) {
        int r = __builtin_ctz(m);
        if ((D.in[r] & (Y0ss | B1ss)) == 0) R2 |= (1u << r);
    }
    uint32_t Y0p = Y0ss & ~D.Nplus(R2);
    uint32_t KY0 = get_ok(D, Y0p);
    uint32_t B1p = B1ss & ~(D.Nplus(R2) | D.Nplus(KY0));
    uint32_t KB1 = get_ok(D, B1p);
    uint32_t Q2 = R2 | KY0 | KB1;
    return {Q1, Q2};
}

// Check if {Q1*, Q2**, Q2_dagger} in either orientation closes 2-OKP+1v
bool check_engine_1v(const Digraph& D, uint32_t A1, uint32_t A2, int r, bool use_dagger, bool use_thm4) {
    int lim = D.n / 2;
    uint32_t I = 1u << r;
    for (int sw = 0; sw < 2; sw++) {
        auto [Q1, Q2] = construct_2okp_IS(D, sw ? A2 : A1, sw ? A1 : A2, I);
        if (D.is_qk(Q1) && __builtin_popcount(Q1) <= lim) return true;
        if (D.is_qk(Q2) && __builtin_popcount(Q2) <= lim) return true;
        if (use_dagger) {
            uint32_t Qd = (1u << r) | (Q2 & ~D.out[r]);
            if (D.is_qk(Qd) && __builtin_popcount(Qd) <= lim) return true;
        }
    }
    if (use_thm4) {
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
        uint32_t P1 = 0, P2 = 0, P3 = 0, P4 = 0;
        if (H) {
            auto p1 = construct_2okp_IS(D, A1 & H, A2 & H, 0);
            auto p2 = construct_2okp_IS(D, A2 & H, A1 & H, 0);
            P1 = p1.first; P2 = p1.second; P3 = p2.first; P4 = p2.second;
        }
        for (uint32_t P : {P1, P2, P3, P4}) {
            uint32_t c1 = (1u << r) | K | P;
            if (D.is_qk(c1) && __builtin_popcount(c1) <= lim) return true;
            uint32_t c2 = K | P | I_src;
            if (D.is_qk(c2) && __builtin_popcount(c2) <= lim) return true;
        }
    }
    return false;
}

int main() {
    mt19937 rng(1234567);
    // Test 1: Random + SA trying to break check_engine_1v(use_dagger=true, use_thm4=true)
    int tested = 0, miss_base = 0, miss_dag = 0, miss_dag_t4 = 0;
    for (int trial = 0; trial < 300000; trial++) {
        int n1 = 2 + rng() % 5;
        int n2 = 2 + rng() % 5;
        int n = n1 + n2 + 1;
        int r = n - 1;
        bool acyc = (trial % 2 == 0);
        double p = 0.08 + 0.42 * (rng() % 100) / 100.0;
        Digraph D(n);
        int c1a = n1 / 2, c2a = n2 / 2;
        auto ok_arc = [&](int u, int v) {
            if (u == v) return false;
            if (u < n1 && v < n1) return acyc ? (u < v) : ((u < c1a) != (v < c1a));
            if (u >= n1 && u < r && v >= n1 && v < r) return acyc ? (u < v) : ((u - n1 < c2a) != (v - n1 < c2a));
            return true;
        };
        uniform_real_distribution<double> U01(0.0, 1.0);
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (ok_arc(u, v) && U01(rng) < p) D.add_arc(u, v);
        // Force at least one source of D-r by removing in-arcs from H to vertex 0
        for (int u = 0; u < r; u++) D.del_arc(u, 0);
        D.add_arc(r, 0);
        uint32_t all = (1u << n) - 1u;
        for (int v = 0; v < n; v++) {
            if ((D.in[v] & all) == 0) {
                vector<int> cands;
                for (int u = 0; u < n; u++) if (ok_arc(u, v)) cands.push_back(u);
                D.add_arc(cands[rng() % cands.size()], v);
            }
        }
        uint32_t A1 = (1u << n1) - 1u;
        uint32_t A2 = ((1u << n2) - 1u) << n1;
        if (!D.is_source_free(all) || D.is_source_free(A1 | A2)) continue;
        tested++;
        bool b0 = check_engine_1v(D, A1, A2, r, false, false);
        if (!b0) {
            miss_base++;
            bool b1 = check_engine_1v(D, A1, A2, r, true, false);
            if (!b1) {
                miss_dag++;
                bool b2 = check_engine_1v(D, A1, A2, r, true, true);
                if (!b2) {
                    miss_dag_t4++;
                    if (miss_dag_t4 <= 3) {
                        cout << "BOTH DAG+T4 MISS! n=" << n << " n1=" << n1 << " n2=" << n2 << " acyc=" << acyc << "\n";
                        for (int u = 0; u < n; u++) {
                            cout << "  " << u << " -> ";
                            for (int v = 0; v < n; v++) if (D.has_arc(u, v)) cout << v << " ";
                            cout << "\n";
                        }
                    }
                }
            }
        }
    }
    cout << "[Forced-Case-2 2-OKP+1v] tested=" << tested
         << " miss_base=" << miss_base
         << " miss_dag=" << miss_dag
         << " miss_dag_t4=" << miss_dag_t4 << "\n";

    // Test 2: Focused check on 5-colorable ALL-Case-2 (forcing every color class to own a private source!)
    int c5_tested = 0, c5_miss_small = 0, c5_miss_disj = 0;
    for (int trial = 0; trial < 50000; trial++) {
        int n = 10 + rng() % 6; // n=10..15 so each color has >=2 vertices
        Digraph D(n);
        int col[32];
        for (int i = 0; i < n; i++) col[i] = i % 5;
        double p = 0.1 + 0.35 * (rng() % 100) / 100.0;
        uniform_real_distribution<double> U01(0.0, 1.0);
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (col[u] != col[v] && U01(rng) < p) D.add_arc(u, v);
        // Force vertex i (i=0..4) to have ONLY in-neighbors in color (i+1)%5 so D - C_{(i+1)%5} has source i!
        for (int i = 0; i < 5; i++) {
            int req_c = (i + 1) % 5;
            for (int u = 0; u < n; u++) if (col[u] != req_c) D.del_arc(u, i);
            D.add_arc(req_c, i);
        }
        uint32_t all = (1u << n) - 1u;
        for (int v = 0; v < n; v++) {
            if ((D.in[v] & all) == 0) {
                vector<int> cands;
                for (int u = 0; u < n; u++) if (col[u] != col[v]) cands.push_back(u);
                D.add_arc(cands[rng() % cands.size()], v);
            }
        }
        uint32_t C[5] = {0,0,0,0,0};
        for (int i = 0; i < n; i++) C[col[i]] |= (1u << i);
        bool has_sf = false;
        for (int c = 0; c < 5; c++) if (D.is_source_free(all & ~C[c])) has_sf = true;
        if (has_sf) continue;
        c5_tested++;
        int lim = n / 2;
        bool ok = false, disj = false;
        for (int c = 0; c < 5 && (!ok || !disj); c++) {
            vector<int> rem;
            for (int j = 0; j < 5; j++) if (j != c) rem.push_back(j);
            int pairs[3][2] = {{0,1},{0,2},{0,3}};
            for (int pi = 0; pi < 3; pi++) {
                uint32_t A1 = C[rem[pairs[pi][0]]] | C[rem[pairs[pi][1]]];
                uint32_t A2 = (all & ~C[c]) & ~A1;
                for (int sw = 0; sw < 2; sw++) {
                    auto [Q1, Q2] = construct_2okp_IS(D, sw ? A2 : A1, sw ? A1 : A2, C[c]);
                    if (D.is_qk(Q1) && __builtin_popcount(Q1) <= lim) ok = true;
                    if (D.is_qk(Q2) && __builtin_popcount(Q2) <= lim) ok = true;
                    if ((Q1 & Q2) == 0 && D.is_qk(Q1) && D.is_qk(Q2)) { disj = true; ok = true; }
                }
            }
        }
        if (!ok) c5_miss_small++;
        if (!disj) c5_miss_disj++;
    }
    cout << "[Forced-All-Case-2 5-colorable] tested=" << c5_tested
         << " miss_small=" << c5_miss_small << " miss_disj=" << c5_miss_disj << "\n";
    return 0;
}
