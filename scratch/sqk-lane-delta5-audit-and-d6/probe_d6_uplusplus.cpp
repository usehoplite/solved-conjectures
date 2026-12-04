#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (!in[i]) return false;
        return true;
    }
    int max_dout() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, d_out(i));
        return m;
    }
};

// Greedy set cover for covering targets_1 (via 1-step out[s]) AND targets_2 (via 0-step s or 2-step N++(s) inside D)
int min_rep_size_greedy(const Digraph& D, uint64_t S_pool, uint64_t need_1dom, uint64_t need_2dom) {
    // Precompute for each s in S_pool: cov1[s] = out[s] & need_1dom, cov2[s] = ((1<<s) | N++(s)) & need_2dom
    vector<int> sv;
    for (uint64_t m = S_pool; m; m &= m - 1) sv.push_back(__builtin_ctzll(m));
    vector<uint64_t> c1(sv.size()), c2(sv.size());
    for (size_t i = 0; i < sv.size(); i++) {
        int s = sv[i];
        c1[i] = D.out[s] & need_1dom;
        uint64_t n2 = (1ULL << s);
        for (uint64_t m = D.out[s]; m; m &= m - 1) n2 |= D.out[__builtin_ctzll(m)];
        c2[i] = n2 & need_2dom;
    }
    uint64_t r1 = need_1dom, r2 = need_2dom;
    int cnt = 0;
    while (r1 || r2) {
        int best = -1, best_gain = 0;
        for (size_t i = 0; i < sv.size(); i++) {
            int g = __builtin_popcountll(c1[i] & r1) + __builtin_popcountll(c2[i] & r2);
            if (g > best_gain) { best_gain = g; best = i; }
        }
        if (best == -1) return 1000000;
        cnt++;
        r1 &= ~c1[best];
        r2 &= ~c2[best];
    }
    return cnt;
}

// Single-vertex Theorem U++ (with S_rep in Branch 1)
int single_uplusplus_margin(const Digraph& D, int v) {
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t T = nS & ~(np | S);
    int U_sz = __builtin_popcountll(np | S | T);
    int a1 = ((nS >> v) & 1ULL) ? 0 : 1;
    // Outcome v in N+(Q'): need S_rep subseteq S that 1-doms T and 2-doms S
    int q_in = min_rep_size_greedy(D, S, T, S);
    int m_in = U_sz - 2 * q_in;
    // Outcome v not in N+(Q'):
    int m_out;
    if (a1 == 0) {
        // Need S_rep subseteq S that 1-doms (T U {v}) and 2-doms S
        int q_out = min_rep_size_greedy(D, S, T | (1ULL << v), S);
        m_out = U_sz - 2 * q_out;
    } else {
        // Q0 = {v} U S_dom(T) -> v already 2-doms S!
        int q_out = 1 + min_rep_size_greedy(D, S, T, 0);
        m_out = U_sz - 2 * q_out;
    }
    return min(m_in, m_out);
}

// Directed-Arc Theorem U++ (with S_rep in all branches)
int arc_uplusplus_margin(const Digraph& D, int u, int x1) {
    uint64_t np = (1ULL << u) | D.out[u] | D.out[x1];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++) {
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    }
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t T = nS & ~(np | S);
    int U_sz = __builtin_popcountll(np | S | T);
    int au = ((nS >> u) & 1ULL) ? 0 : 1;
    int ax = ((nS >> x1) & 1ULL) ? 0 : 1;

    uint64_t S1_only = 0, S2_only = 0;
    for (uint64_t m = S; m; m &= m - 1) {
        int s = __builtin_ctzll(m);
        if ((D.in[s] & D.out[x1]) == 0) S1_only |= (1ULL << s);
        if ((D.in[s] & D.out[u]) == 0) S2_only |= (1ULL << s);
    }

    // (1,1): u, x1 both 1-dom by Q' -> need S_rep subseteq S to 1-dom T and 2-dom S
    int m11 = U_sz - 2 * min_rep_size_greedy(D, S, T, S);
    // (1,0): u 1-dom by Q', x1 not 1-dom by Q'
    int m10 = (ax == 0)
        ? (U_sz - 2 * min_rep_size_greedy(D, S, T | (1ULL << x1), S))
        : (U_sz - 2 * (1 + min_rep_size_greedy(D, S, T, S1_only)));
    // (0,1): x1 1-dom by Q', u not 1-dom by Q'
    int m01 = (au == 0)
        ? (U_sz - 2 * min_rep_size_greedy(D, S, T | (1ULL << u), S))
        : (U_sz - 2 * (1 + min_rep_size_greedy(D, S, T, S2_only)));
    // (0,0): neither 1-dom by Q'
    int m00;
    if (au == 1) {
        m00 = U_sz - 2 * (1 + min_rep_size_greedy(D, S, T, S2_only));
    } else if (ax == 0) {
        m00 = U_sz - 2 * min_rep_size_greedy(D, S, T | (1ULL << u) | (1ULL << x1), S);
    } else {
        // au == 0 and ax == 1: Q0 = {x1} U S_rep (where S_rep 1-doms T U {u} and 2-doms S1_only)
        m00 = U_sz - 2 * (1 + min_rep_size_greedy(D, S, T | (1ULL << u), S1_only));
    }
    return min({m11, m10, m01, m00});
}

// Standard U+ (without S_rep) for comparison
int single_uplus_margin(const Digraph& D, int v) {
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++)
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t T = nS & ~(np | S);
    return 1 + __builtin_popcountll(T) - (__builtin_popcountll(S) - D.d_out(v));
}

Digraph make_T5_Ir_qsinks(int r, int q) {
    int k = 5, n = k * r * (1 + q);
    Digraph D(n);
    auto hub = [&](int c, int i) { return (c % k) * r + i; };
    auto snk = [&](int c, int i, int j) { return k * r + ((c % k) * r + i) * q + j; };
    for (int c = 0; c < k; c++)
        for (int i = 0; i < r; i++) {
            int u = hub(c, i);
            for (int step : {1, 2})
                for (int ip = 0; ip < r; ip++) D.add_arc(u, hub(c + step, ip));
            for (int j = 0; j < q; j++) D.add_arc(u, snk(c, i, j));
        }
    return D;
}

Digraph make_T7_Ir_qsinks(int r, int q) {
    int k = 7, n = k * r * (1 + q);
    Digraph D(n);
    auto hub = [&](int c, int i) { return (c % k) * r + i; };
    auto snk = [&](int c, int i, int j) { return k * r + ((c % k) * r + i) * q + j; };
    for (int c = 0; c < k; c++)
        for (int i = 0; i < r; i++) {
            int u = hub(c, i);
            for (int step : {1, 2, 4})
                for (int ip = 0; ip < r; ip++) D.add_arc(u, hub(c + step, ip));
            for (int j = 0; j < q; j++) D.add_arc(u, snk(c, i, j));
        }
    return D;
}

// T_9 regular tournament (steps 1,2,3,4 mod 9) + q sinks
Digraph make_T9_I1_qsinks(int q) {
    int k = 9, n = k * (1 + q);
    Digraph D(n);
    for (int c = 0; c < k; c++) {
        for (int step : {1, 2, 3, 4}) D.add_arc(c, (c + step) % k);
        for (int j = 0; j < q; j++) D.add_arc(c, k + c * q + j);
    }
    return D;
}

// SL-C_k[I_r] + q-partner (same-layer)
Digraph make_SL_Ck_Ir_qp(int k, int r, int q) {
    int n = k * r * (1 + q);
    Digraph D(n);
    auto hub = [&](int c, int i) { return (c % k) * r + i; };
    auto par = [&](int c, int i, int j) { return k * r + ((c % k) * r + i) * q + j; };
    for (int c = 0; c < k; c++)
        for (int i = 0; i < r; i++) {
            int u = hub(c, i);
            for (int ip = 0; ip < r; ip++) D.add_arc(u, hub(c + 1, ip));
            for (int j = 0; j < q; j++) {
                int p = par(c, i, j);
                D.add_arc(u, p);
                for (int ip = 0; ip < r; ip++) if (ip != i) D.add_arc(p, hub(c, ip));
            }
        }
    return D;
}

// T_7[I_1] + 3-partner where partners of c send arcs to c-1 (oriented, SC, sink-free!)
// Wait: in T_7, steps are 1,2,4 (QR mod 7). Non-QR are 3,5,6.
// For hub u=0, N+(0)={1,2,4}, N-(0)={3,5,6}.
// If partner p(c, j) sends arc to c+3 (or c+5 or c+6): for c in {1,2,4}, c+3 in {4,5,0}!
// What if partner p(c, j) sends arc to a SINGLE vertex? No, let's check T_5[I_2]+2sinks and T_7[I_1]+3sinks first!
void report(const string& name, const Digraph& D) {
    int b_up = -1e9, b_upp = -1e9, b_aupp = -1e9;
    for (int v = 0; v < D.n; v++) {
        if (D.d_out(v) == 0) continue;
        b_up = max(b_up, single_uplus_margin(D, v));
        b_upp = max(b_upp, single_uplusplus_margin(D, v));
        for (uint64_t m = D.out[v]; m; m &= m - 1) {
            b_aupp = max(b_aupp, arc_uplusplus_margin(D, v, __builtin_ctzll(m)));
        }
    }
    cout << left << setw(22) << name
         << " n=" << setw(2) << D.n
         << " D+=" << D.max_dout()
         << " U+=" << setw(3) << b_up
         << " U++=" << setw(3) << b_upp
         << " ArcU++=" << setw(3) << b_aupp << "\n";
}

int main() {
    report("SL-C3[I2]+4p", make_SL_Ck_Ir_qp(3, 2, 4));
    report("SL-C3[I3]+3p", make_SL_Ck_Ir_qp(3, 3, 3));
    report("SL-C3[I4]+2p", make_SL_Ck_Ir_qp(3, 4, 2));
    report("T5[I2]+2sinks", make_T5_Ir_qsinks(2, 2));
    report("T7[I1]+3sinks", make_T7_Ir_qsinks(1, 3));
    report("T9[I1]+2sinks", make_T9_I1_qsinks(2));

    // Also test T_5[I_2] + 2p where partners of (c,i) -> (c+3, i) (so T(u) != empty?)
    // Wait: test ALL partner targets for T_7[I_1]+3p (step s in 1..6) and T_5[I_2]+2p (step s in 0..4)!
    cout << "\n--- T_7[I_1]+3p (sink-free, partner of c -> c+step) ---\n";
    for (int step = 1; step <= 6; step++) {
        Digraph D(28);
        for (int c = 0; c < 7; c++) {
            for (int st : {1, 2, 4}) D.add_arc(c, (c + st) % 7);
            for (int j = 0; j < 3; j++) {
                int p = 7 + c * 3 + j;
                D.add_arc(c, p);
                D.add_arc(p, (c + step) % 7);
            }
        }
        report("T7+3p step=" + to_string(step), D);
    }

    // Test T_5[I_2]+2p with partner -> (c+step, all 2) or (c+step, same i)
    cout << "\n--- T_5[I_2]+2p (sink-free, partner of (c,i) -> (c+step, i)) ---\n";
    for (int step = 1; step <= 4; step++) {
        Digraph D(30);
        auto hub = [&](int c, int i) { return (c % 5) * 2 + i; };
        auto par = [&](int c, int i, int j) { return 10 + ((c % 5) * 2 + i) * 2 + j; };
        for (int c = 0; c < 5; c++)
            for (int i = 0; i < 2; i++) {
                int u = hub(c, i);
                for (int st : {1, 2}) for (int ip = 0; ip < 2; ip++) D.add_arc(u, hub(c + st, ip));
                for (int j = 0; j < 2; j++) {
                    int p = par(c, i, j);
                    D.add_arc(u, p);
                    D.add_arc(p, hub(c + step, i));
                }
            }
        report("T5[I2]+2p step=" + to_string(step), D);
    }

    // Also test T_11[I_1]+1sink? No, d+=6: 5 + 1 = 6!
    // What about T_5[I_1] + 4sinks? d+=6! (n=25)
    report("T5[I1]+4sinks", make_T5_Ir_qsinks(1, 4));
    return 0;
}
