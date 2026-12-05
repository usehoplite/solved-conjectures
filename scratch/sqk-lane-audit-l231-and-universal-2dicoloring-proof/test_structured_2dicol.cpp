#include <bits/stdc++.h>
using namespace std;
using Mask = uint32_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_dag(Mask S) const {
        Mask rem = S;
        while (rem) {
            Mask srcs = 0, tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    Mask dag_kernel(Mask S) const {
        Mask rem = S, K = 0;
        while (rem) {
            Mask srcs = 0, tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return 0;
            K |= srcs;
            Mask kill = srcs, t = srcs;
            while (t) { int v = __builtin_ctz(t); t &= t - 1; kill |= (out[v] & rem); }
            rem &= ~kill;
        }
        return K;
    }
    Mask np_open(Mask S) const {
        Mask r = 0, t = S;
        while (t) { int v = __builtin_ctz(t); t &= t - 1; r |= out[v]; }
        return r;
    }
    Mask np_closed(Mask S) const { return S | np_open(S); }
    Mask nm_open(Mask S) const {
        Mask r = 0, t = S;
        while (t) { int v = __builtin_ctz(t); t &= t - 1; r |= in[v]; }
        return r;
    }
    Mask np2_closed(Mask S) const { return np_closed(np_closed(S)); }
    bool is_indep(Mask S) const {
        Mask t = S;
        while (t) { int v = __builtin_ctz(t); t &= t - 1; if (out[v] & S) return false; }
        return true;
    }
    bool is_qk(Mask Q) const {
        Mask all = (1u << n) - 1;
        return is_indep(Q) && np2_closed(Q) == all;
    }
    bool is_cic(Mask V1) const {
        Mask all = (1u << n) - 1;
        Mask V2 = all ^ V1;
        return is_dag(V1) && is_dag(V2) && ((V1 & ~np_open(V2)) == 0);
    }
    Mask make_cic(Mask V1) const {
        Mask all = (1u << n) - 1;
        while (true) {
            Mask V2 = all ^ V1;
            Mask uncov = V1 & ~np_open(V2);
            if (!uncov) break;
            V1 &= ~uncov;
        }
        return V1;
    }
    Mask greedy_grow(Mask V1) const {
        Mask all = (1u << n) - 1;
        bool changed = true;
        while (changed) {
            changed = false;
            Mask V2 = all ^ V1, t = V2;
            while (t) {
                int x = __builtin_ctz(t); t &= t - 1;
                if (is_cic(V1 | (1u << x))) { V1 |= (1u << x); changed = true; break; }
            }
        }
        return V1;
    }
    Mask thm33_U(Mask V1, Mask* K1s_out = nullptr, Mask* K2_out = nullptr) const {
        Mask all = (1u << n) - 1;
        Mask V2 = all ^ V1;
        Mask K1 = dag_kernel(V1), K2 = dag_kernel(V2);
        Mask W = V2 & ~(K2 | np_closed(K1) | nm_open(K1));
        Mask K1s = K1 | dag_kernel(W);
        if (K1s_out) *K1s_out = K1s;
        if (K2_out) *K2_out = K2;
        return all & ~np2_closed(K1s);
    }
    // Combined engine: Grow + Block-Swap (Mode 3) + Disjoint-K2 check + Side-Swap fallback
    // Returns: 1 = Thm3.3+ pass, 2 = Disjoint-K2 pass, 3 = Side-Swap Thm3.3+ pass, 0 = failed
    int run_combined(Mask V1, pair<Mask,Mask>* sp_out = nullptr) const {
        Mask all = (1u << n) - 1;
        auto try_orbit = [&](Mask start_V1, bool allow_grow) -> int {
            Mask cur = make_cic(start_V1);
            unordered_set<Mask> seen;
            vector<Mask> k2s;
            for (int step = 0; step < 60; step++) {
                if (allow_grow) cur = greedy_grow(cur);
                Mask K1s, K2;
                Mask U = thm33_U(cur, &K1s, &K2);
                if (U == 0) {
                    if (sp_out) *sp_out = {K1s, K2};
                    return 1;
                }
                for (Mask prev_k2 : k2s) {
                    if ((prev_k2 & K2) == 0) {
                        if (sp_out) *sp_out = {prev_k2, K2};
                        return 2;
                    }
                }
                k2s.push_back(K2);
                if (!seen.insert(cur).second) return 0;
                Mask V2 = all ^ cur;
                int s = -1;
                Mask t = U;
                while (t) {
                    int x = __builtin_ctz(t); t &= t - 1;
                    if ((in[x] & U) == 0) { s = x; break; }
                }
                Mask Sv = 0;
                t = cur;
                while (t) {
                    int v = __builtin_ctz(t); t &= t - 1;
                    if ((in[v] & V2) == (1u << s)) Sv |= (1u << v);
                }
                cur = (cur & ~Sv) | (1u << s);
            }
            return 0;
        };
        int r = try_orbit(V1, true);
        if (r > 0) return r;
        // Side-swap (first without grow, then with grow)
        Mask sw = all ^ V1;
        r = try_orbit(sw, false);
        if (r > 0) return (r == 1 ? 3 : 2);
        r = try_orbit(sw, true);
        if (r > 0) return (r == 1 ? 3 : 2);
        return 0;
    }
};

int main() {
    mt19937_64 rng(232777);
    int total = 0, pass1 = 0, pass2 = 0, pass3 = 0, fail = 0;

    auto test_one = [&](const Digraph& D, Mask V1, const string& label) {
        Mask all = (1u << D.n) - 1;
        assert(D.is_source_free());
        assert(D.is_dag(V1) && D.is_dag(all ^ V1));
        pair<Mask,Mask> sp;
        int r = D.run_combined(V1, &sp);
        total++;
        if (r == 1) pass1++;
        else if (r == 2) pass2++;
        else if (r == 3) pass3++;
        else {
            fail++;
            cout << "COMBINED FAIL on " << label << " n=" << D.n << "\n";
        }
        if (r > 0) {
            assert((sp.first & sp.second) == 0);
            assert(D.is_qk(sp.first) && D.is_qk(sp.second));
        }
    };

    // 1. Circulants C_n(1, 2) and C_n(1, 2, 3) for n=5..16 (2-dicolorable!)
    for (int n = 5; n <= 16; n++) {
        Digraph D(n);
        for (int i = 0; i < n; i++) { D.add_arc(i, (i+1)%n); D.add_arc(i, (i+2)%n); }
        // V1 = {0, 1} breaks all cycles? Check: removing {0,1} leaves 2->3->...->n-1, DAG!
        test_one(D, 3u, "C_n(1,2)");
    }

    // 2. Blow-ups C_3[DAG1, DAG2, DAG3] for n=6..15
    for (int t = 0; t < 300; t++) {
        int a = uniform_int_distribution<int>(1, 5)(rng);
        int b = uniform_int_distribution<int>(1, 5)(rng);
        int c = uniform_int_distribution<int>(1, 5)(rng);
        int n = a + b + c;
        Digraph D(n);
        bernoulli_distribution bd(0.5);
        for (int i = 0; i < a; i++) for (int j = i+1; j < a; j++) if (bd(rng)) D.add_arc(i, j);
        for (int i = a; i < a+b; i++) for (int j = i+1; j < a+b; j++) if (bd(rng)) D.add_arc(i, j);
        for (int i = a+b; i < n; i++) for (int j = i+1; j < n; j++) if (bd(rng)) D.add_arc(i, j);
        for (int i = 0; i < a; i++) for (int j = a; j < a+b; j++) D.add_arc(i, j);
        for (int i = a; i < a+b; i++) for (int j = a+b; j < n; j++) D.add_arc(i, j);
        for (int i = a+b; i < n; i++) for (int j = 0; j < a; j++) D.add_arc(i, j);
        Mask V1 = (1u << a) - 1;
        test_one(D, V1, "C3-blowup");
    }

    // 3. Complete bipartite digraphs with random digons + internal DAGs (n=6..14)
    for (int t = 0; t < 300; t++) {
        int n = uniform_int_distribution<int>(6, 14)(rng);
        int k = uniform_int_distribution<int>(1, n-1)(rng);
        Digraph D(n);
        bernoulli_distribution bd(0.4), bc(0.6);
        for (int i = 0; i < k; i++) for (int j = i+1; j < k; j++) if (bd(rng)) D.add_arc(i, j);
        for (int i = k; i < n; i++) for (int j = i+1; j < n; j++) if (bd(rng)) D.add_arc(i, j);
        for (int i = 0; i < k; i++) for (int j = k; j < n; j++) {
            if (bc(rng)) D.add_arc(i, j);
            if (bc(rng)) D.add_arc(j, i);
        }
        for (int i = 0; i < k; i++) if (D.in[i] == 0) D.add_arc(k + (i % (n-k)), i);
        for (int j = k; j < n; j++) if (D.in[j] == 0) D.add_arc(j % k, j);
        Mask V1 = (1u << k) - 1;
        test_one(D, V1, "bipartite-digons");
    }

    // 4. Sink-rich non-SC 2-dicolorable digraphs (core cycle/2-dicol + DAG of sinks)
    for (int t = 0; t < 300; t++) {
        int n = uniform_int_distribution<int>(6, 14)(rng);
        int core = uniform_int_distribution<int>(3, min(8, n - 2))(rng);
        Digraph D(n);
        // Core cycle 0->1->...->core-1->0
        for (int i = 0; i < core; i++) D.add_arc(i, (i+1)%core);
        // Extra arcs keeping V1={0} and V2={1..core-1} DAGs, plus sinks core..n-1 in V2 (or split)
        Mask V1 = 1u;
        bernoulli_distribution b(0.3);
        for (int i = 1; i < core; i++)
            for (int j = i+1; j < core; j++)
                if (b(rng)) D.add_arc(i, j);
        for (int s = core; s < n; s++) {
            // Put s in V1 or V2 with incoming arcs from earlier vertices
            if (rng() & 1) V1 |= (1u << s);
            int deg = uniform_int_distribution<int>(1, 3)(rng);
            for (int d = 0; d < deg; d++) {
                int u = uniform_int_distribution<int>(0, s - 1)(rng);
                D.add_arc(u, s);
            }
        }
        test_one(D, V1, "sink-rich-non-SC");
    }

    // 5. 2-dicolorable tournaments (union of 2 transitive subtournaments) n=5..15
    for (int t = 0; t < 300; t++) {
        int n = uniform_int_distribution<int>(5, 15)(rng);
        int k = uniform_int_distribution<int>(2, n-2)(rng);
        Digraph D(n);
        bernoulli_distribution coin(0.5);
        for (int i = 0; i < k; i++) for (int j = i+1; j < k; j++) D.add_arc(i, j);
        for (int i = k; i < n; i++) for (int j = i+1; j < n; j++) D.add_arc(i, j);
        for (int i = 0; i < k; i++) for (int j = k; j < n; j++) {
            if (coin(rng)) D.add_arc(i, j); else D.add_arc(j, i);
        }
        // Ensure source-free: reverse arc to 0 from k, and to k from 0? Only 0 and k can be sources!
        if (D.in[0] == 0) { D.out[0] &= ~(1u << (n-1)); D.in[n-1] &= ~1u; D.add_arc(n-1, 0); }
        if (D.in[k] == 0) { D.out[k] &= ~(1u << (k-1)); D.in[k-1] &= ~(1u << k); D.add_arc(k-1, k); }
        if (!D.is_source_free()) continue;
        Mask V1 = (1u << k) - 1;
        test_one(D, V1, "2-dicol-tournament");
    }

    cout << "Structured 2-dicolorable SF tests: total=" << total
         << " pass_thm33=" << pass1 << " pass_disjK2=" << pass2
         << " pass_sideswap=" << pass3 << " FAIL=" << fail << "\n";
    return 0;
}
