#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; i++) if (in[i] == 0) return false; return true; }
    bool is_acyclic(u32 mask) const {
        u32 rem = mask;
        while (rem) {
            u32 srcs = 0, m = rem;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & rem) == 0) srcs |= (1u << v); }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    vector<int> topo_order(u32 mask) const {
        vector<int> ord;
        u32 rem = mask;
        while (rem) {
            u32 srcs = 0, m = rem;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & rem) == 0) srcs |= (1u << v); }
            if (!srcs) return {};
            u32 s = srcs;
            while (s) { int v = __builtin_ctz(s); s &= s - 1; ord.push_back(v); }
            rem &= ~srcs;
        }
        return ord;
    }
    u32 dag_srcs(u32 mask) const {
        u32 srcs = 0, m = mask;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & mask) == 0) srcs |= (1u << v); }
        return srcs;
    }
    u32 dag_kernel(u32 mask) const {
        u32 rem = mask, K = 0;
        while (rem) {
            u32 srcs = dag_srcs(rem);
            K |= srcs;
            u32 cov = srcs, s = srcs;
            while (s) { int v = __builtin_ctz(s); s &= s - 1; cov |= (out[v] & rem); }
            rem &= ~cov;
        }
        return K;
    }
    u32 Nplus_closed(u32 S) const {
        u32 res = S, m = S;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; res |= out[v]; }
        return res;
    }
    u32 Nplus_le2(u32 S) const { return Nplus_closed(Nplus_closed(S)); }
    bool is_indep(u32 S) const {
        u32 m = S;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if (out[v] & S) return false; }
        return true;
    }
    bool is_qk(u32 S) const { u32 all = (1u << n) - 1; return is_indep(S) && Nplus_le2(S) == all; }
    bool is_strong_p(u32 Q1, u32 Q2) const {
        u32 all = (1u << n) - 1;
        return (Q1 & Q2) == 0 && is_qk(Q1) && is_qk(Q2) && ((Nplus_closed(Q1) | Nplus_closed(Q2)) == all);
    }
    bool is_cross_in_covered(u32 V1, u32 V2) const {
        u32 m = V1;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & V2) == 0) return false; }
        return true;
    }
    pair<u32, u32> project_topo(u32 V1, u32 V2) const {
        for (int v : topo_order(V1)) if ((in[v] & V2) == 0) { V1 &= ~(1u << v); V2 |= (1u << v); }
        return {V1, V2};
    }
    pair<u32, u32> project_revNonK(u32 V2, u32 V1) const {
        // Reverse-non-K2 projection of (V2, V1): move non-K2 in reverse topo order, then remaining in topo order
        u32 K2 = dag_kernel(V2);
        auto ord = topo_order(V2);
        auto rord = ord; reverse(rord.begin(), rord.end());
        for (int v : rord) if (!(K2 & (1u << v)) && (in[v] & V1) == 0) { V2 &= ~(1u << v); V1 |= (1u << v); }
        for (int v : ord) if ((V2 & (1u << v)) && (in[v] & V1) == 0) { V2 &= ~(1u << v); V1 |= (1u << v); }
        return {V2, V1};
    }
    u32 compute_X(u32 V1, u32 V2) const {
        u32 nplusV1 = 0, m = V1;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; nplusV1 |= out[v]; }
        return V2 & ~nplusV1;
    }
    u32 compute_U(u32 V1, u32 V2) const { return V2 & ~Nplus_le2(dag_kernel(V1)); }
    pair<u32, u32> block_swap(u32 V1, u32 V2, int s) const {
        u32 S = 0, m = V1;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & V2) == (1u << s)) S |= (1u << v); }
        return {(V1 & ~S) | (1u << s), (V2 & ~(1u << s)) | S};
    }
    void print_arcs() const {
        cout << "n=" << n << " arcs=["; bool f = true;
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++)
            if (has_arc(u, v)) { if (!f) cout << ","; cout << "(" << u << "," << v << ")"; f = false; }
        cout << "]\n";
    }
};

int main() {
    mt19937_64 rng(2026);

    // 1. Verify Theorem 3.D exact identity: K2 & K1_proj(revNonK2) == K2 & src(D[X])
    //    and test revNonK2-Block-Swap (stepping on s in K2 & src(D[X]))
    int thm3d_ok = 0, thm3d_fail = 0, rev_bs_cycles = 0, rev_bs_max_st = 0;
    for (int t = 0; t < 5000; t++) {
        int n = 6 + (t % 11);
        int k = 1 + (rng() % (n - 1));
        Digraph D(n);
        uniform_real_distribution<double> U(0.0, 1.0);
        bool ori = (t % 2 == 0);
        for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) if (U(rng) < 0.35) D.add_arc(i, j);
        for (int i = k; i < n; i++) for (int j = i + 1; j < n; j++) if (U(rng) < 0.35) D.add_arc(i, j);
        for (int i = 0; i < k; i++) for (int j = k; j < n; j++) {
            if (ori) { double r = U(rng); if (r < 0.15) D.add_arc(i,j); else if (r < 0.30) D.add_arc(j,i); }
            else { if (U(rng) < 0.2) D.add_arc(i,j); if (U(rng) < 0.2) D.add_arc(j,i); }
        }
        for (int i = 0; i < k; i++) if (D.in[i] == 0) D.add_arc(k + (rng() % (n - k)), i);
        for (int j = k; j < n; j++) if (D.in[j] == 0) D.add_arc(rng() % k, j);
        if (!D.is_sf()) continue;
        u32 all = (1u << n) - 1;
        auto [V1, V2] = D.project_topo((1u << k) - 1, all ^ ((1u << k) - 1));
        u32 K2 = D.dag_kernel(V2);
        u32 X = D.compute_X(V1, V2);
        auto [V2s, V1s] = D.project_revNonK(V2, V1);
        u32 K1p = D.dag_kernel(V1s);
        u32 lhs = K2 & K1p;
        u32 rhs = K2 & D.dag_srcs(X);
        bool sp_ok = (lhs == 0) ? D.is_strong_p(K2, K1p) : true;
        if (lhs == rhs && D.is_acyclic(V1s) && D.is_cross_in_covered(V2s, V1s) && sp_ok) thm3d_ok++;
        else thm3d_fail++;

        // revNonK2-Block-Swap
        u32 c1 = V1, c2 = V2;
        unordered_set<u32> seen;
        bool done = false;
        for (int st = 0; st < 100; st++) {
            u32 obs = D.dag_kernel(c2) & D.dag_srcs(D.compute_X(c1, c2));
            if (!obs) { done = true; rev_bs_max_st = max(rev_bs_max_st, st); break; }
            if (seen.count(c1)) break;
            seen.insert(c1);
            int s = __builtin_ctz(obs);
            auto bs = D.block_swap(c1, c2, s);
            c1 = bs.first; c2 = bs.second;
        }
        if (!done) rev_bs_cycles++;
    }
    cout << "Thm 3.D exact identity: ok=" << thm3d_ok << " fail=" << thm3d_fail
         << " | revNonK2-BS cycles=" << rev_bs_cycles << " max_steps=" << rev_bs_max_st << "\n";

    // 2. Verify Theorem 3.C (Independent-FVS Universal Strong-P) on 1,000 random (1, inf)-dicolorable SF digraphs
    int thm3c_ok = 0, thm3c_fail = 0;
    for (int t = 0; t < 1000; t++) {
        int n = 5 + (t % 12);
        int f = 1 + (rng() % (n - 2)); // F = {n-f..n-1} independent, V\F = {0..n-f-1} DAG
        int k = n - f;
        Digraph D(n);
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) if (U(rng) < 0.4) D.add_arc(i, j);
        for (int i = 0; i < k; i++) for (int j = k; j < n; j++) {
            if (U(rng) < 0.35) D.add_arc(i, j);
            if (U(rng) < 0.35) D.add_arc(j, i);
        }
        for (int i = 0; i < k; i++) if (D.in[i] == 0) D.add_arc(k + (rng() % f), i);
        for (int j = k; j < n; j++) if (D.in[j] == 0) D.add_arc(rng() % k, j);
        if (!D.is_sf()) continue;
        u32 all = (1u << n) - 1;
        u32 F = all ^ ((1u << k) - 1);
        auto [V1, V2] = D.project_topo(all ^ F, F);
        u32 K2 = D.dag_kernel(V2);
        auto [V2s, V1s] = D.project_topo(V2, V1);
        u32 K1p = D.dag_kernel(V1s);
        if (D.is_strong_p(K2, K1p)) thm3c_ok++;
        else thm3c_fail++;
    }
    cout << "Thm 3.C (Independent-FVS Strong-P): ok=" << thm3c_ok << " fail=" << thm3c_fail << "\n";

    // 3. Extract minimal n=6 witnesses for Target 2B (ALL max-|V1| have U!=0; ALL min-|K2| have U!=0)
    Digraph wit_maxV1, wit_minK2;
    for (int t = 0; t < 2000 && (wit_maxV1.n == 0 || wit_minK2.n == 0); t++) {
        int n = 6, k = 3;
        Digraph D(n);
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) if (U(rng) < 0.4) D.add_arc(i, j);
        for (int i = k; i < n; i++) for (int j = i + 1; j < n; j++) if (U(rng) < 0.4) D.add_arc(i, j);
        for (int i = 0; i < k; i++) for (int j = k; j < n; j++) {
            double r = U(rng); if (r < 0.2) D.add_arc(i,j); else if (r < 0.4) D.add_arc(j,i);
        }
        for (int i = 0; i < k; i++) if (D.in[i] == 0) D.add_arc(k + (rng() % (n - k)), i);
        for (int j = k; j < n; j++) if (D.in[j] == 0) D.add_arc(rng() % k, j);
        if (!D.is_sf()) continue;
        u32 all = (1u << n) - 1;
        int bestV1 = -1, bestK2 = 999;
        vector<u32> cics;
        for (u32 V1 = 0; V1 < all; V1++) {
            u32 V2 = all ^ V1;
            if (D.is_acyclic(V1) && D.is_acyclic(V2) && D.is_cross_in_covered(V1, V2)) {
                cics.push_back(V1);
                bestV1 = max(bestV1, __builtin_popcount(V1));
                bestK2 = min(bestK2, __builtin_popcount(D.dag_kernel(V2)));
            }
        }
        bool any_maxV1_U0 = false, any_minK2_U0 = false;
        for (u32 V1 : cics) {
            u32 V2 = all ^ V1;
            u32 Uset = D.compute_U(V1, V2);
            if (__builtin_popcount(V1) == bestV1 && Uset == 0) any_maxV1_U0 = true;
            if (__builtin_popcount(D.dag_kernel(V2)) == bestK2 && Uset == 0) any_minK2_U0 = true;
        }
        if (!any_maxV1_U0 && wit_maxV1.n == 0) wit_maxV1 = D;
        if (!any_minK2_U0 && wit_minK2.n == 0) wit_minK2 = D;
    }
    if (wit_maxV1.n > 0) { cout << "n=6 Witness (ALL max-|V1| CICs have U!=0): "; wit_maxV1.print_arcs(); }
    if (wit_minK2.n > 0) { cout << "n=6 Witness (ALL min-|K2| CICs have U!=0): "; wit_minK2.print_arcs(); }
    return 0;
}
