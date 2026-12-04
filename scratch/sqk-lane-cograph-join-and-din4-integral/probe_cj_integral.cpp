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
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
};

uint32_t get_ind_dom2(const Digraph& D, uint32_t Q) {
    uint32_t d1 = Q;
    for (int i = 0; i < D.n; i++) if ((Q >> i) & 1U) d1 |= D.out[i];
    uint32_t d2 = d1;
    for (int i = 0; i < D.n; i++) if ((d1 >> i) & 1U) d2 |= D.out[i];
    return d2;
}

bool is_indep(const Digraph& D, uint32_t Q) {
    for (int i = 0; i < D.n; i++) if ((Q >> i) & 1U) {
        if (D.out[i] & Q) return false;
    }
    return true;
}

// Exact Forced-Seed Integral SQK on induced subdigraph mask of D:
// returns independent Q <= mask 2-dominating (mask \ Src(D[mask])) with |Q| <= |mask|/2
uint32_t forced_seed_sqk(const Digraph& D, uint32_t mask) {
    int m = __builtin_popcount(mask);
    if (m == 0) return 0;
    uint32_t src = 0;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1U) {
        if ((D.in[i] & mask) == 0) src |= (1U << i);
    }
    if (src == 0) {
        // Source-free: find smallest QK of D[mask]
        uint32_t best = 0;
        int best_sz = m + 1;
        vector<int> verts;
        for (int i = 0; i < D.n; i++) if ((mask >> i) & 1U) verts.push_back(i);
        int k = (int)verts.size();
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t q, uint32_t forb) {
            if (__builtin_popcount(q) >= best_sz) return;
            if (idx == k) {
                if (q == 0) return;
                uint32_t d1 = q;
                for (int u : verts) if ((q >> u) & 1U) d1 |= (D.out[u] & mask);
                uint32_t d2 = d1;
                for (int u : verts) if ((d1 >> u) & 1U) d2 |= (D.out[u] & mask);
                if (d2 == mask) { best = q; best_sz = __builtin_popcount(q); }
                return;
            }
            int v = verts[idx];
            dfs(idx + 1, q, forb);
            if (!((forb >> v) & 1U)) {
                dfs(idx + 1, q | (1U << v), forb | D.out[v] | D.in[v] | (1U << v));
            }
        };
        dfs(0, 0, 0);
        return best;
    }
    // Branch A: src U Q'_A
    uint32_t np_src = src;
    for (int i = 0; i < D.n; i++) if ((src >> i) & 1U) np_src |= (D.out[i] & mask);
    uint32_t qA = src | forced_seed_sqk(D, mask & ~np_src);
    // Branch B: src1 U Q'_B
    uint32_t rem = mask & ~src;
    uint32_t src1 = 0;
    for (int i = 0; i < D.n; i++) if ((rem >> i) & 1U) {
        if ((D.in[i] & rem) == 0) src1 |= (1U << i);
    }
    uint32_t np_src1 = src1;
    for (int i = 0; i < D.n; i++) if ((src1 >> i) & 1U) np_src1 |= (D.out[i] & rem);
    uint32_t qB = src1 | forced_seed_sqk(D, rem & ~np_src1);
    return (__builtin_popcount(qA) <= __builtin_popcount(qB)) ? qA : qB;
}

int main() {
    mt19937 rng(20261204);
    int tested = 0, qA_ok = 0, caseA = 0, caseB_ok = 0, caseB_fail = 0, u0_fixes = 0, u0_still_fail = 0;
    for (int trial = 0; trial < 50000; trial++) {
        int n2 = 2 + (rng() % 3); // 2..4
        int n1 = n2 + 1 + (rng() % 6); // n1 > n2
        int n = n1 + n2;
        if (n > 13) continue;
        Digraph D(n);
        uniform_real_distribution<double> U(0.0, 1.0);
        // Adversarial H1 with sources
        int ns = 1 + (rng() % n1);
        for (int i = 0; i < n1; i++)
            for (int j = ns; j < n1; j++)
                if (i != j && U(rng) < 0.4) D.add_arc(i, j);
        for (int i = n1; i < n; i++)
            for (int j = n1; j < n; j++)
                if (i != j && U(rng) < 0.4) D.add_arc(i, j);
        for (int i = 0; i < n1; i++)
            for (int j = n1; j < n; j++) {
                double r = U(rng);
                if (r < 0.1) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (r < 0.55) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        if (!D.is_source_free()) continue;
        tested++;
        uint32_t h1 = (1U << n1) - 1U;
        uint32_t h2 = ((1U << n) - 1U) ^ h1;
        uint32_t S1 = 0;
        for (int i = 0; i < n1; i++) if ((D.in[i] & h1) == 0) S1 |= (1U << i);
        uint32_t np_S1 = S1;
        for (int i = 0; i < n1; i++) if ((S1 >> i) & 1U) np_S1 |= (D.out[i] & h1);
        uint32_t Q_A = S1 | forced_seed_sqk(D, h1 & ~np_S1);
        if (__builtin_popcount(Q_A) <= n / 2) {
            qA_ok++;
            continue;
        }
        // Minimal P <= S1 covering N+(S1) & h2
        uint32_t cov_h2 = 0, P = 0;
        for (int i = 0; i < n1; i++) if ((S1 >> i) & 1U) {
            uint32_t add = (D.out[i] & h2) & ~cov_h2;
            if (add) { P |= (1U << i); cov_h2 |= add; }
        }
        uint32_t np_P = P;
        for (int i = 0; i < n1; i++) if ((P >> i) & 1U) np_P |= (D.out[i] & h1);
        uint32_t Qp = forced_seed_sqk(D, h1 & ~np_P);
        uint32_t Q1 = P | Qp;
        uint32_t np_Q1 = Q1;
        for (int i = 0; i < n1; i++) if ((Q1 >> i) & 1U) np_Q1 |= (D.out[i] & h1);
        uint32_t out_npQ1 = 0;
        for (int i = 0; i < n1; i++) if ((np_Q1 >> i) & 1U) out_npQ1 |= (D.out[i] & h2);
        uint32_t Ustar = h2 & ~out_npQ1;
        if (Ustar != 0) {
            caseA++;
        } else {
            uint32_t d2 = get_ind_dom2(D, Q1);
            if (d2 == ((1U << n) - 1U)) caseB_ok++;
            else {
                caseB_fail++;
                // Check U0 = h2 \ N+_C(Q1)
                uint32_t out_Q1 = 0;
                for (int i = 0; i < n1; i++) if ((Q1 >> i) & 1U) out_Q1 |= (D.out[i] & h2);
                uint32_t U0 = h2 & ~out_Q1;
                // Find ANY QK of C[U0] and check if it is a QK of C
                bool ok = false;
                uint32_t full = (1U << n) - 1U;
                // Brute-force QKs of C[U0] (|U0| <= 4)
                for (uint32_t q2 = 1; q2 <= U0; q2++) {
                    if ((q2 & U0) != q2) continue;
                    if (!is_indep(D, q2)) continue;
                    // check q2 is QK of C[U0]
                    uint32_t d1 = q2;
                    for (int i = n1; i < n; i++) if ((q2 >> i) & 1U) d1 |= (D.out[i] & U0);
                    uint32_t d2u = d1;
                    for (int i = n1; i < n; i++) if ((d1 >> i) & 1U) d2u |= (D.out[i] & U0);
                    if (d2u == U0) {
                        if (get_ind_dom2(D, q2) == full) { ok = true; break; }
                    }
                }
                if (ok) u0_fixes++;
                else {
                    u0_still_fail++;
                    if (u0_still_fail <= 3) {
                        cout << "  U0 STILL FAIL: n=" << n << " (n1=" << n1 << ", n2=" << n2
                             << ") |S1|=" << __builtin_popcount(S1) << " |U0|=" << __builtin_popcount(U0)
                             << " |P|=" << __builtin_popcount(P) << " |Q1|=" << __builtin_popcount(Q1) << endl;
                    }
                }
            }
        }
    }
    cout << "Tested=" << tested << " qA_ok=" << qA_ok << " CaseA(U*!=0)=" << caseA
         << " CaseB_ok=" << caseB_ok << " CaseB_fail=" << caseB_fail
         << " u0_fixes=" << u0_fixes << " u0_still_fail=" << u0_still_fail << endl;
    return 0;
}
