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

uint32_t get_dom2(const Digraph& D, uint32_t Q, uint32_t mask) {
    uint32_t d1 = Q;
    for (int i = 0; i < D.n; i++) if ((Q >> i) & 1U) d1 |= (D.out[i] & mask);
    uint32_t d2 = d1;
    for (int i = 0; i < D.n; i++) if ((d1 >> i) & 1U) d2 |= (D.out[i] & mask);
    return d2;
}

vector<uint32_t> get_qks_mask(const Digraph& D, uint32_t mask) {
    vector<int> verts;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1U) verts.push_back(i);
    int k = (int)verts.size();
    vector<uint32_t> qks;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t q, uint32_t forb) {
        if (idx == k) {
            if (q == 0) return;
            if (get_dom2(D, q, mask) == mask) qks.push_back(q);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, q, forb);
        if (!((forb >> v) & 1U)) {
            dfs(idx + 1, q | (1U << v), forb | D.out[v] | D.in[v] | (1U << v));
        }
    };
    dfs(0, 0, 0);
    return qks;
}

// Check if a complete join C = H1 bowtie H2 with NO QK in H2 ALWAYS has:
// (a) Every QK of H1 is a QK of C (already proved!)
// (b) What if we take a minimal independent set Q <= H1 that 1-dominates U_P?
// Wait: let's test the following SIMPLE property for complete joins C = H1 bowtie H2 with NO QK in H2:
// Property (K): Does C ALWAYS have a QK Q <= H1 with |Q| <= n/2?
// Even stronger — Property (D): Does H1 ALWAYS have an independent set Q <= H1 that is a QK of C
// with |Q| <= |H1|/2? (No, what if H1 = I_3, H2 = C_3, n=6: |Q|=2 > 3/2, but <= 6/2!)
// Property (D2): If C = H1 bowtie H2 has NO QK in H2, let U_P = H2 \ N+(S1).
// Check if C has a QK Q <= H1 with |Q| <= n/2 constructed from:
//   Take ANY QK Q2 of H2! Let W = H1 \ N+_C(N+_{H2}[Q2]) != empty!
//   We proved: EVERY QK of C[W] is a QK of C!
//   Wait: what if we pick Q2 in H2 to MINIMIZE |W|?!
int main() {
    mt19937 rng(987654321);
    int total = 0, no_qk_h2 = 0, minW_le_half = 0, minW_gt_half_sf = 0, minW_gt_half_src = 0;
    int minW_gt_half_src_qA_ok = 0, minW_gt_half_src_hard = 0;

    for (int trial = 0; trial < 50000; trial++) {
        int n2 = 2 + (rng() % 3); // 2..4
        int n1 = n2 + 1 + (rng() % 7); // up to 11
        int n = n1 + n2;
        if (n > 13) continue;
        Digraph D(n);
        uniform_real_distribution<double> U(0.0, 1.0);
        int ns = 1 + (rng() % n1);
        for (int i = 0; i < n1; i++)
            for (int j = ns; j < n1; j++)
                if (i != j && U(rng) < 0.35) D.add_arc(i, j);
        for (int i = n1; i < n; i++)
            for (int j = n1; j < n; j++)
                if (i != j && U(rng) < 0.45) D.add_arc(i, j);
        // Bias arcs from H1 to H2 to make QKs in H2 rarer!
        double p_h1_to_h2 = 0.5 + 0.35 * (rng() % 2);
        for (int i = 0; i < n1; i++)
            for (int j = n1; j < n; j++) {
                double r = U(rng);
                if (r < 0.08) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (r < 0.08 + 0.92 * p_h1_to_h2) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        if (!D.is_source_free()) continue;
        total++;
        uint32_t h1 = (1U << n1) - 1U;
        uint32_t h2 = ((1U << n) - 1U) ^ h1;
        uint32_t full = (1U << n) - 1U;
        // Check if C has ANY QK in H2
        auto qks_h2 = get_qks_mask(D, h2);
        bool has_qk_in_h2 = false;
        // Actually any QK of C in H2 must be an indep set in H2 2-domming full
        for (uint32_t q = 1; q < (1U << n2); q++) {
            uint32_t qm = q << n1;
            // check indep
            bool ind = true;
            for (int i = n1; i < n && ind; i++) if ((qm >> i) & 1U) if (D.out[i] & qm) ind = false;
            if (!ind) continue;
            if (get_dom2(D, qm, full) == full) { has_qk_in_h2 = true; break; }
        }
        if (has_qk_in_h2) continue;
        no_qk_h2++;
        // Find minimum |W(Q2)| over Q2 in qks_h2
        int best_W_sz = n1 + 1;
        uint32_t best_W = h1;
        for (uint32_t q2 : qks_h2) {
            uint32_t np2 = q2;
            for (int i = n1; i < n; i++) if ((q2 >> i) & 1U) np2 |= (D.out[i] & h2);
            uint32_t cov1 = 0;
            for (int i = n1; i < n; i++) if ((np2 >> i) & 1U) cov1 |= (D.out[i] & h1);
            uint32_t W = h1 & ~cov1;
            int wsz = __builtin_popcount(W);
            if (wsz < best_W_sz) { best_W_sz = wsz; best_W = W; }
        }
        if (best_W_sz <= n / 2) minW_le_half++;
        else {
            // Check if C[best_W] is source-free
            uint32_t srcW = 0;
            for (int i = 0; i < n1; i++) if ((best_W >> i) & 1U) {
                if ((D.in[i] & best_W) == 0) srcW |= (1U << i);
            }
            if (srcW == 0) minW_gt_half_sf++;
            else {
                minW_gt_half_src++;
                // Check if C[best_W] has a QK of size <= n/2
                auto qksW = get_qks_mask(D, best_W);
                int minq = n + 1;
                for (uint32_t qw : qksW) minq = min(minq, __builtin_popcount(qw));
                if (minq <= n / 2) minW_gt_half_src_qA_ok++;
                else minW_gt_half_src_hard++;
            }
        }
    }
    cout << "total=" << total << " no_qk_h2=" << no_qk_h2
         << " minW<=n/2:" << minW_le_half
         << " minW>n/2_sf:" << minW_gt_half_sf
         << " minW>n/2_src:" << minW_gt_half_src
         << " (qW<=n/2:" << minW_gt_half_src_qA_ok << ", hard:" << minW_gt_half_src_hard << ")" << endl;
    return 0;
}
