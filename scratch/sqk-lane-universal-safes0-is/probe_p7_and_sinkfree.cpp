#include <bits/stdc++.h>
using namespace std;

using Mask = uint64_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool sink_free() const {
        for (int i = 0; i < n; i++) if (out[i] == 0) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; i++) if (out[i] & in[i]) return false;
        return true;
    }
};

int eval_delta(const Digraph& D, Mask I, bool plus_sp = false) {
    int n = D.n;
    Mask all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    Mask Np = 0;
    for (Mask m = I; m; m &= m - 1) Np |= D.out[__builtin_ctzll(m)];
    Mask R = all & ~(I | Np);
    Mask S = 0;
    for (Mask m = R; m; m &= m - 1) {
        int v = __builtin_ctzll(m);
        if ((D.in[v] & R) == 0) S |= (1ULL << v);
    }
    Mask S0 = 0, Sp = 0, T = 0;
    for (Mask m = S; m; m &= m - 1) {
        int s = __builtin_ctzll(m);
        Mask outR = D.out[s] & R;
        if (outR == 0) S0 |= (1ULL << s);
        else { Sp |= (1ULL << s); T |= outR; }
    }
    Mask Yp = R & ~(S | T);
    Mask fixed_ev = Sp | Yp;
    Mask Np_Sp = 0;
    if (plus_sp) {
        for (Mask m = Sp; m; m &= m - 1) Np_Sp |= (D.out[__builtin_ctzll(m)] & Np);
    }
    Mask A = S0;
    while (true) {
        Mask S0rem = S0 & ~A;
        Mask ev = fixed_ev | S0rem;
        Mask Np_Isafe = Np_Sp;
        for (Mask m = I; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            if ((D.in[x] & ev) == 0) Np_Isafe |= D.out[x];
        }
        Mask newA = 0;
        for (Mask m = A; m; m &= m - 1) {
            int s = __builtin_ctzll(m);
            if (D.in[s] & Np_Isafe) newA |= (1ULL << s);
        }
        if (newA == A) break;
        A = newA;
    }
    Mask S0rem = S0 & ~A;
    Mask gQ = Sp | S0rem;
    int szIev = 0;
    for (Mask m = I; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if (D.in[x] & gQ) szIev++;
    }
    return __builtin_popcountll(I) - 2 * szIev - __builtin_popcountll(Np)
         + __builtin_popcountll(Sp) + __builtin_popcountll(S0rem)
         - __builtin_popcountll(A) - __builtin_popcountll(T);
}

// Exact minimum Delta over ALL nonempty IS (with branch & bound or direct for small/structured)
pair<int, Mask> exact_best_all_is(const Digraph& D, int max_k = 0) {
    int n = D.n;
    vector<Mask> adj(n, 0);
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i] | (1ULL << i);
    int best_d = 1000000;
    Mask best_I = 0;
    function<void(int, int, Mask, Mask)> dfs = [&](int start, int depth, Mask I, Mask avail) {
        if (I) {
            int d = eval_delta(D, I);
            if (d < best_d) { best_d = d; best_I = I; }
        }
        if (max_k > 0 && depth == max_k) return;
        Mask m = avail;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            if (v < start) continue;
            dfs(v + 1, depth + 1, I | (1ULL << v), avail & ~adj[v]);
        }
    };
    Mask all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    dfs(0, 0, 0, all);
    return {best_d, best_I};
}

// Exact minimum Delta over ALL nonempty IS for tournament + sinks (fast: at most 1 hub + any subset of non-out-neighbor sinks)
// Actually we can just test exact_best_all_is for n<=21 if sparse? For P7 + 14 sinks, 2^14 = 16384, super fast!

Digraph make_P7_sinks(const vector<int>& cnt) {
    int total = 7;
    for (int c : cnt) total += c;
    Digraph D(total);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++)
        for (int d : qr) D.add_arc(i, (i + d) % 7);
    int cur = 7;
    for (int i = 0; i < 7; i++)
        for (int j = 0; j < cnt[i]; j++) D.add_arc(i, cur++);
    return D;
}

// Sink-free gadget: replace each sink of P_7 by a C_3 (or K_2^{<->}) or attach C_3s!
Digraph make_P7_C3_sinks(int copies) {
    // P_7 on 0..6, for each i add `copies` disjoint directed 3-cycles a->b->c->a with i->a (or i->a,b,c)
    int n = 7 + 7 * 3 * copies;
    Digraph D(n);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++)
        for (int d : qr) D.add_arc(i, (i + d) % 7);
    int cur = 7;
    for (int i = 0; i < 7; i++) {
        for (int c = 0; c < copies; c++) {
            int a = cur++, b = cur++, d = cur++;
            D.add_arc(a, b); D.add_arc(b, d); D.add_arc(d, a);
            D.add_arc(i, a);
        }
    }
    return D;
}

// What if we take P_7 + 1 sink/v, OR P_7 + leaves pointing to a shared C_3 drain?!
Digraph make_P7_leaves_to_C3(int m) {
    // P_7 (0..6) + 7*m leaves + C_3 drain (3 vertices)
    // Each leaf of i has i -> leaf -> drain_0 (or all 3?)
    int n = 7 + 7 * m + 3;
    Digraph D(n);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++)
        for (int d : qr) D.add_arc(i, (i + d) % 7);
    int d0 = 7 + 7 * m;
    D.add_arc(d0, d0 + 1); D.add_arc(d0 + 1, d0 + 2); D.add_arc(d0 + 2, d0);
    int cur = 7;
    for (int i = 0; i < 7; i++) {
        for (int j = 0; j < m; j++) {
            int v = cur++;
            D.add_arc(i, v);
            D.add_arc(v, d0);
        }
    }
    return D;
}

// What if we take a 2-level Paley or P_7 + m leaves pointing to hubs, or P_7 + digon pairs?
Digraph make_P7_digon_pairs(int m) {
    // P_7 (0..6) + m pairs of digons per hub: i -> u <-> v (sink-free, digons)
    int n = 7 + 7 * 2 * m;
    Digraph D(n);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++)
        for (int d : qr) D.add_arc(i, (i + d) % 7);
    int cur = 7;
    for (int i = 0; i < 7; i++) {
        for (int j = 0; j < m; j++) {
            int u = cur++, v = cur++;
            D.add_arc(i, u);
            D.add_arc(u, v); D.add_arc(v, u);
        }
    }
    return D;
}

// What about P_7 + leaves with leaf -> i+3 (oriented, SC, sink-free)?
Digraph make_P7_leaves_hub(int m) {
    int n = 7 + 7 * m;
    Digraph D(n);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++)
        for (int d : qr) D.add_arc(i, (i + d) % 7);
    int cur = 7;
    for (int i = 0; i < 7; i++) {
        for (int j = 0; j < m; j++) {
            int v = cur++;
            D.add_arc(i, v);
            D.add_arc(v, (i + 3) % 7);
        }
    }
    return D;
}

// What about a smaller tournament + sinks? Wait: check ALL tournaments on n<=7?
// Only P_7 has no source in N^-(v) for all v! Because for n<=6, every tournament has a vertex v with N^-(v) of size <= 2 (acyclic)!
// Wait: what if we use a NON-tournament core (digons allowed!) where every vertex has a 2-cycle in N^-(v)?
// E.g. K_3^{<->} + m sinks/v!
// In K_3^{<->}, for every hub h, N^-(h) is K_2^{<->} (source-free!!), AND N^+(h) has size 2 + m!
// WAIT A SECOND!! CHECK K_3^{<->} + m sinks/v!!
// |N^+(h)| = 2 + m, |S_0(h)| = 2m, S_0^safe(h) = empty (since N^-(h) is in Y'_h)!
// Delta({h}) = 1 - (2 + m) + 2m = m - 1!
// At m = 2: n = 3 + 6 = 9 (ODD!!), Delta({h}) = +1 > 0, AND Delta({sink}) = +1 > 0!!
Digraph make_Kk_digon_sinks(int k, int m) {
    int n = k * (m + 1);
    Digraph D(n);
    for (int i = 0; i < k; i++)
        for (int j = 0; j < k; j++)
            if (i != j) D.add_arc(i, j);
    int cur = k;
    for (int i = 0; i < k; i++)
        for (int j = 0; j < m; j++) D.add_arc(i, cur++);
    return D;
}

// What about K_3^{<->} + m sinks on some vertices (say 2,2,2 -> n=9; or 2,1,1 -> n=7)?
Digraph make_K3_digon_sinks_vec(vector<int> cnt) {
    int n = 3 + cnt[0] + cnt[1] + cnt[2];
    Digraph D(n);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            if (i != j) D.add_arc(i, j);
    int cur = 3;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < cnt[i]; j++) D.add_arc(i, cur++);
    return D;
}

// What about ORIENTED smaller than 21?
// In an oriented graph, to have N^-(h) source-free, we need |N^-(h)| >= 3 (a C_3)!
// Can an oriented graph on 6 vertices have every vertex with a C_3 in N^-(v)?
// No, sum d^- >= 18 > C(6,2) = 15!
// So min oriented core with N^-(v) source-free for all v has >= 7 vertices, and uniquely P_7 has 7 vertices!
// WAIT: what if we take P_7 and give SOME vertices 2 sinks and some 1 sink, so n is odd and < 21?!
// Let's check P_7 with counts (2,2,2,2,2,2,2) -> n=21, or (2,2,2,2,1,1,1) -> n=17, or (2,2,2,1,1,1,1) -> n=17!

int main() {
    cout << "=== 1. SINK-BEARING UNIVERSAL SAFE-S0-DROP COUNTEREXAMPLES ===\n";
    auto test_all = [](const string& name, const Digraph& D) {
        int thr = (D.n % 2 == 0) ? 1 : 0;
        auto [bd, bI] = exact_best_all_is(D, 0);
        int bd_plus = 1000000;
        // also check delta_plus on best or all
        cout << left << setw(28) << name
             << " n=" << setw(2) << D.n << " thr=" << thr
             << " ori=" << D.is_oriented() << " skf=" << D.sink_free()
             << " best_ALL_IS_delta=" << setw(3) << bd
             << " (|I|=" << __builtin_popcountll(bI) << ")"
             << (bd > thr ? "  *** REFUTED ALL IS!! ***" : "  pass") << "\n";
    };

    test_all("K3<-> + (2,2,2) sinks", make_K3_digon_sinks_vec({2,2,2}));
    test_all("K3<-> + (2,2,1) sinks", make_K3_digon_sinks_vec({2,2,1}));
    test_all("K3<-> + (3,3,3) sinks", make_K3_digon_sinks_vec({3,3,3}));
    test_all("K4<-> + 2 sinks/v", make_Kk_digon_sinks(4, 2));
    test_all("P7 + 2 sinks/v", make_P7_sinks({2,2,2,2,2,2,2}));
    test_all("P7 + (2,2,2,2,2,1,1)", make_P7_sinks({2,2,2,2,2,1,1}));
    test_all("P7 + (2,2,2,2,1,1,1)", make_P7_sinks({2,2,2,2,1,1,1}));
    test_all("P7 + (2,2,2,1,1,1,1)", make_P7_sinks({2,2,2,1,1,1,1}));
    test_all("P7 + (2,2,1,1,1,1,1)", make_P7_sinks({2,2,1,1,1,1,1}));

    cout << "\n=== 2. SINK-FREE TESTS ON P7-BASED GADGETS ===\n";
    auto test_k = [](const string& name, const Digraph& D, int max_k) {
        int thr = (D.n % 2 == 0) ? 1 : 0;
        auto [bd1, bI1] = exact_best_all_is(D, 1);
        auto [bd2, bI2] = exact_best_all_is(D, 2);
        auto [bdk, bIk] = exact_best_all_is(D, max_k);
        cout << left << setw(28) << name
             << " n=" << setw(2) << D.n << " thr=" << thr
             << " ori=" << D.is_oriented() << " skf=" << D.sink_free()
             << " d1=" << setw(3) << bd1
             << " d2=" << setw(3) << bd2
             << " d" << max_k << "=" << setw(3) << bdk
             << (bdk > thr ? "  *** CE!! ***" : "  pass") << "\n";
    };
    test_k("P7 + leaves->hub (m=2)", make_P7_leaves_hub(2), 3);
    test_k("P7 + leaves->hub (m=3)", make_P7_leaves_hub(3), 3);
    test_k("P7 + leaves->hub (m=5)", make_P7_leaves_hub(5), 3);
    test_k("P7 + leaves->C3 (m=2)", make_P7_leaves_to_C3(2), 3);
    test_k("P7 + leaves->C3 (m=3)", make_P7_leaves_to_C3(3), 3);
    test_k("P7 + leaves->C3 (m=5)", make_P7_leaves_to_C3(5), 3);
    test_k("P7 + 1 C3/v", make_P7_C3_sinks(1), 3);
    test_k("P7 + 1 digon-pair/v", make_P7_digon_pairs(1), 3);
    test_k("P7 + 2 digon-pairs/v", make_P7_digon_pairs(2), 3);
    return 0;
}
