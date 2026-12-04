#include <bits/stdc++.h>
using namespace std;

// Part 1: Test 5-colorable 10-pair 2-color-kernel QK & 5-class QK extensions
// Part 2: Test Join D = D1 v D2 lifting property & Cograph Full FSQK (via exact LP / multiplicative weights)

struct Digraph {
    int n;
    uint32_t out[24], in[24], adj[24];
    uint32_t all;
    void init(int N) {
        n = N; all = (1u << n) - 1;
        for (int i = 0; i < n; ++i) out[i] = in[i] = adj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        adj[u] |= (1u << v); adj[v] |= (1u << u);
    }
    uint32_t N1(uint32_t S) const {
        uint32_t r = S, x = S;
        while (x) { int u = __builtin_ctz(x); r |= out[u]; x &= x - 1; }
        return r;
    }
    uint32_t N2(uint32_t S) const { return N1(N1(S)); }
    bool is_qk(uint32_t S) const { return N2(S) == all; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    // Find an arbitrary CL QK of induced subdigraph M
    uint32_t cl_qk(uint32_t M) const {
        if (!M) return 0;
        int v = __builtin_ctz(M);
        uint32_t sub = M & ~(out[v] | (1u << v));
        uint32_t S = cl_qk(sub);
        if (S & in[v]) return S;
        return S | (1u << v);
    }
    // Find an out-kernel of bipartite subdigraph M (guaranteed to exist)
    bool find_out_kernel(uint32_t avail, uint32_t uncov, uint32_t& res) const {
        if (!uncov) { res = 0; return true; }
        int best_v = -1, best_c = 100;
        uint32_t u = uncov;
        while (u) {
            int v = __builtin_ctz(u);
            uint32_t d = (in[v] | (1u << v)) & avail;
            int c = __builtin_popcount(d);
            if (c == 0) return false;
            if (c < best_c) { best_c = c; best_v = v; if (c == 1) break; }
            u &= u - 1;
        }
        uint32_t d = (in[best_v] | (1u << best_v)) & avail;
        while (d) {
            int w = __builtin_ctz(d);
            uint32_t sub_res = 0;
            if (find_out_kernel(avail & ~(adj[w] | (1u << w)), uncov & ~(out[w] | (1u << w)), sub_res)) {
                res = sub_res | (1u << w);
                return true;
            }
            d &= d - 1;
        }
        return false;
    }
    bool is_bipartite(uint32_t M) const {
        if (__builtin_popcount(M) <= 2) return true;
        uint32_t c0 = 0, c1 = 0, vis = 0, rem = M;
        while (rem) {
            int s = __builtin_ctz(rem);
            c0 |= (1u << s); vis |= (1u << s);
            uint32_t fr = (1u << s); int side = 0;
            while (fr) {
                uint32_t nxt = 0, f = fr;
                while (f) { int u = __builtin_ctz(f); nxt |= (adj[u] & M); f &= f - 1; }
                if (side == 0) {
                    if (nxt & c0) return false;
                    uint32_t nw = nxt & ~vis; c1 |= nw; vis |= nw; fr = nw;
                } else {
                    if (nxt & c1) return false;
                    uint32_t nw = nxt & ~vis; c0 |= nw; vis |= nw; fr = nw;
                }
                side ^= 1;
            }
            rem = M & ~vis;
        }
        return true;
    }
    bool is_out_kp(uint32_t M) const {
        if (is_bipartite(M)) return true;
        uint32_t dummy = 0;
        if (!find_out_kernel(M, M, dummy)) return false;
        int sz = __builtin_popcount(M);
        if (sz <= 10) {
            for (uint32_t sub = (M - 1) & M; sub; sub = (sub - 1) & M) {
                if (__builtin_popcount(sub) >= 3 && !is_bipartite(sub)) {
                    if (!find_out_kernel(sub, sub, dummy)) return false;
                }
            }
        }
        return true;
    }
    void enum_all_qks_rec(int idx, uint32_t S, uint32_t allowed, vector<uint32_t>& qks) const {
        if (idx == n) {
            if (S && is_qk(S)) qks.push_back(S);
            return;
        }
        enum_all_qks_rec(idx + 1, S, allowed, qks);
        if (((allowed >> idx) & 1u) && (adj[idx] & S) == 0) {
            enum_all_qks_rec(idx + 1, S | (1u << idx), allowed, qks);
        }
    }
};

// Generate a random cograph on n vertices as an adjacency matrix
void gen_cograph(int l, int r, vector<vector<int>>& E, mt19937& rng) {
    if (r - l <= 1) return;
    int m = l + 1 + (rng() % (r - l - 1));
    gen_cograph(l, m, E, rng);
    gen_cograph(m, r, E, rng);
    if (rng() & 1) { // join
        for (int i = l; i < m; ++i)
            for (int j = m; j < r; ++j)
                E[i][j] = E[j][i] = 1;
    }
}

// Fast MWU check for val_FSQK(D) <= 0.5001 (returns upper bound on val_FSQK)
double mwu_fsqk(const Digraph& D, const vector<uint32_t>& qks, int iters = 300) {
    int n = D.n;
    vector<double> w(n, 1.0 / n);
    vector<double> avg_p(n, 0.0);
    double eta = 0.25;
    for (int t = 0; t < iters; ++t) {
        // Pick QK minimizing w(S)
        double best_w = 1e9;
        uint32_t best_S = qks[0];
        for (uint32_t S : qks) {
            double ws = 0;
            uint32_t x = S;
            while (x) { int u = __builtin_ctz(x); ws += w[u]; x &= x - 1; }
            if (ws < best_w) { best_w = ws; best_S = S; }
        }
        double sumw = 0;
        for (int i = 0; i < n; ++i) {
            if ((best_S >> i) & 1u) {
                avg_p[i] += 1.0;
                w[i] *= exp(eta);
            }
            sumw += w[i];
        }
        for (int i = 0; i < n; ++i) w[i] /= sumw;
    }
    double mx = 0;
    for (int i = 0; i < n; ++i) mx = max(mx, avg_p[i] / iters);
    return mx;
}

int main() {
    mt19937 rng(999);

    cout << "=== PART 1: 5-Colorable 5-class & 10-pair 2-color-kernel QK extensions ===\n";
    for (int n : {10, 12, 15}) {
        for (double p : {0.4, 0.7, 0.9}) {
            int trials = 1000;
            int f_5class_bip = 0, f_5class_okp = 0;
            int f_10pair_bip = 0, f_10pair_okp = 0, f_10pair_outk = 0;
            for (int t = 0; t < trials; ++t) {
                Digraph G; G.init(n);
                uint32_t C[5] = {0,0,0,0,0};
                for (int i = 0; i < n; ++i) C[i % 5] |= (1u << i);
                uniform_real_distribution<double> U(0, 1);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if ((i % 5) != (j % 5) && U(rng) < p) {
                            if (U(rng) < 0.5) G.add_arc(i, j); else G.add_arc(j, i);
                        }
                bool ok5b = false, ok5o = false;
                for (int a = 0; a < 5; ++a) {
                    uint32_t T = G.cl_qk(G.all & ~G.N1(C[a]));
                    uint32_t S = T | (C[a] & ~G.N1(T));
                    uint32_t R = G.all & ~G.N1(S);
                    if (G.is_bipartite(R)) { ok5b = ok5o = true; break; }
                    if (G.is_out_kp(R)) ok5o = true;
                }
                if (!ok5b) f_5class_bip++;
                if (!ok5o) f_5class_okp++;

                bool ok10b = ok5b, ok10o = ok5o, ok10k = ok5o;
                for (int a = 0; a < 5 && !ok10b; ++a) {
                    for (int b = a + 1; b < 5 && !ok10b; ++b) {
                        uint32_t Kab = 0;
                        G.find_out_kernel(C[a] | C[b], C[a] | C[b], Kab);
                        uint32_t T = G.cl_qk(G.all & ~G.N1(Kab));
                        uint32_t S = T | (Kab & ~G.N1(T));
                        uint32_t R = G.all & ~G.N1(S);
                        if (G.is_bipartite(R)) { ok10b = ok10o = ok10k = true; }
                        else if (G.is_out_kp(R)) { ok10o = ok10k = true; }
                        else {
                            uint32_t dummy = 0;
                            if (G.find_out_kernel(R, R, dummy)) ok10k = true;
                        }
                    }
                }
                if (!ok10b) f_10pair_bip++;
                if (!ok10o) f_10pair_okp++;
                if (!ok10k) f_10pair_outk++;
            }
            cout << "5-col n=" << n << " p=" << p
                 << " | 5class_fail(bip/okp)=" << f_5class_bip << "/" << f_5class_okp
                 << " | 10pair_fail(bip/okp/outk)=" << f_10pair_bip << "/" << f_10pair_okp << "/" << f_10pair_outk
                 << "\n";
        }
    }

    cout << "\n=== PART 2: Cograph Full FSQK & Join Lifting Test ===\n";
    for (int n : {6, 8, 10, 12}) {
        int tested = 0, fsqk_over_half = 0;
        double max_val = 0;
        for (int t = 0; t < 500; ++t) {
            vector<vector<int>> E(n, vector<int>(n, 0));
            gen_cograph(0, n, E, rng);
            Digraph D; D.init(n);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (E[i][j]) {
                        int r = rng() % 5;
                        if (r == 0) { D.add_arc(i, j); D.add_arc(j, i); }
                        else if (r <= 2) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
            if (!D.is_source_free()) continue;
            tested++;
            vector<uint32_t> qks;
            D.enum_all_qks_rec(0, 0, D.all, qks);
            double v = mwu_fsqk(D, qks, 400);
            if (v > max_val) max_val = v;
            if (v > 0.53) fsqk_over_half++;
        }
        cout << "Cograph n=" << n << ": tested_sf=" << tested << " max_mwu_val=" << max_val
             << " over_0.53=" << fsqk_over_half << "\n";
    }

    cout << "\n=== PART 3: Join D = D1 v D2 Subcase 2b Test ===\n";
    // Test: if NO S1 <= V(D1) is in Q(D), is EVERY S2 in Q(D2) automatically in Q(D)?
    // Also test: if NO S1 <= V(D1) is in Q(D), is D2 necessarily source-free (or does val_FSQK(D) <= 1/2)?
    int join_sub2b = 0, not_all_lift = 0, d2_has_source = 0, sub2b_fail_half = 0;
    for (int t = 0; t < 20000; ++t) {
        int n1 = 3 + (rng() % 4), n2 = 3 + (rng() % 4);
        int n = n1 + n2;
        Digraph D; D.init(n);
        uint32_t M1 = (1u << n1) - 1;
        uint32_t M2 = D.all & ~M1;
        // Random internal arcs in D1 and D2
        for (int i = 0; i < n1; ++i)
            for (int j = i + 1; j < n1; ++j)
                if (rng() % 2) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
        for (int i = n1; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (rng() % 2) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
        // Join arcs between D1 and D2 (bias D2 -> D1 to trigger Subcase 2b!)
        double p21 = 0.75;
        uniform_real_distribution<double> U(0, 1);
        for (int i = 0; i < n1; ++i)
            for (int j = n1; j < n; ++j) {
                if (U(rng) < p21) D.add_arc(j, i);
                else D.add_arc(i, j);
            }
        if (!D.is_source_free()) continue;
        vector<uint32_t> qks1, qks2;
        D.enum_all_qks_rec(0, 0, M1, qks1);
        if (!qks1.empty()) continue;
        join_sub2b++;
        // Check if D2 has an internal source
        bool d2_src = false;
        for (int j = n1; j < n; ++j) if ((D.in[j] & M2) == 0) d2_src = true;
        if (d2_src) d2_has_source++;
        // Check if EVERY QK of D[M2] is a QK of D!
        bool all_lift = true;
        for (uint32_t sub = 1; sub < (1u << n2); ++sub) {
            uint32_t S = sub << n1;
            // independent?
            bool ind = true;
            for (int j = n1; j < n; ++j) if (((S >> j) & 1u) && (D.adj[j] & S)) { ind = false; break; }
            if (!ind) continue;
            // QK of D[M2]?
            uint32_t n1_in = S;
            for (int j = n1; j < n; ++j) if ((S >> j) & 1u) n1_in |= (D.out[j] & M2);
            uint32_t n2_in = n1_in;
            for (int j = n1; j < n; ++j) if ((n1_in >> j) & 1u) n2_in |= (D.out[j] & M2);
            if (n2_in == M2) {
                if (!D.is_qk(S)) { all_lift = false; break; }
            }
        }
        if (!all_lift) not_all_lift++;
        D.enum_all_qks_rec(0, 0, M2, qks2);
        if (mwu_fsqk(D, qks2, 300) > 0.53) sub2b_fail_half++;
    }
    cout << "Join Subcase 2b: total=" << join_sub2b
         << " not_all_Q(D2)_lift=" << not_all_lift
         << " d2_has_internal_source=" << d2_has_source
         << " sub2b_mwu_over_0.53=" << sub2b_fail_half << "\n";
    return 0;
}
