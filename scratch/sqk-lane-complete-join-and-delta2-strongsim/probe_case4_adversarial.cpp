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
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1U; }
    uint32_t sources() const {
        uint32_t s = 0;
        for (int i = 0; i < n; i++) if (in[i] == 0) s |= (1U << i);
        return s;
    }
    uint32_t n1(uint32_t mask) const {
        uint32_t res = mask;
        for (int i = 0; i < n; i++) if ((mask >> i) & 1U) res |= out[i];
        return res;
    }
    uint32_t n2(uint32_t mask) const { return n1(n1(mask)); }
};

int min_qk_sub(const Digraph& D, uint32_t sub, uint32_t target_mask) {
    vector<int> verts;
    for (int i = 0; i < D.n; i++) if ((sub >> i) & 1U) verts.push_back(i);
    int k = verts.size();
    vector<uint32_t> adj(k, 0);
    for (int i = 0; i < k; i++) {
        int u = verts[i];
        for (int j = 0; j < k; j++) {
            int v = verts[j];
            if (D.has_arc(u, v) || D.has_arc(v, u)) adj[i] |= (1U << j);
        }
    }
    int best = 1e9;
    function<void(int, uint32_t, uint32_t, int)> dfs = [&](int idx, uint32_t mask, uint32_t forbid, int cnt) {
        if (cnt >= best) return;
        if (idx == k) {
            if (mask && ((D.n2(mask) & target_mask) == target_mask)) best = cnt;
            return;
        }
        dfs(idx + 1, mask, forbid, cnt);
        if (!((forbid >> idx) & 1U))
            dfs(idx + 1, mask | (1U << verts[idx]), forbid | adj[idx] | (1U << idx), cnt + 1);
    };
    dfs(0, 0, 0, 0);
    return best;
}

int main() {
    mt19937 rng(2026);
    // Targeted test of m2 = 1: C = H1 bowtie {u}, u not QK of C.
    // Structure: u -> A (A = S1 u A2), W -> u, W = H1 \ A.
    // Try to maximize min_qk(C) - n/2, AND also check max(min_qk(H1), min_qk(C[W])) vs min_qk(C)!
    int m2_1_trials = 0, m2_1_both_large = 0, m2_1_best_diff = -100;
    for (int trial = 0; trial < 50000; trial++) {
        int s1 = 2 + (rng() % 5);
        int a2 = 1 + (rng() % 3);
        int w = 3 + (rng() % 7);
        int m1 = s1 + a2 + w;
        int n = m1 + 1;
        if (n > 15) continue;
        Digraph C(n);
        int u = m1;
        for (int i = 0; i < s1 + a2; i++) C.add_arc(u, i);
        for (int i = s1 + a2; i < m1; i++) C.add_arc(i, u);
        // S1 = [0, s1), A2 = [s1, s1+a2), W = [s1+a2, m1)
        // Arcs from S1 to A2 (sometimes) and W (rarely)
        for (int s = 0; s < s1; s++)
            for (int a = s1; a < s1 + a2; a++)
                if (rng() % 3 == 0) C.add_arc(s, a);
        // Arcs from A2 to W (frequent, to make Q_B subset A2) and W to A2
        for (int a = s1; a < s1 + a2; a++) {
            for (int x = s1 + a2; x < m1; x++) {
                int r = rng() % 5;
                if (r < 2) C.add_arc(a, x);
                else if (r == 2) C.add_arc(x, a);
            }
        }
        // Arcs inside A2 and W
        for (int i = s1; i < s1 + a2; i++)
            for (int j = s1; j < s1 + a2; j++)
                if (i != j && rng() % 3 == 0) C.add_arc(i, j);
        for (int i = s1 + a2; i < m1; i++)
            for (int j = s1 + a2; j < m1; j++)
                if (i != j && rng() % 4 == 0) C.add_arc(i, j);

        if (C.sources() != 0) continue;
        uint32_t full = (1U << n) - 1U;
        if (C.n2(1U << u) == full) continue; // u is QK of C

        uint32_t H1_mask = (1U << m1) - 1U;
        uint32_t W_mask = H1_mask & ~C.out[u];
        int qA = min_qk_sub(C, H1_mask, H1_mask);
        int qW = min_qk_sub(C, W_mask, W_mask);
        m2_1_trials++;
        if (qA > n / 2 && qW > n / 2) {
            m2_1_both_large++;
            int qC = min_qk_sub(C, H1_mask, full);
            m2_1_best_diff = max(m2_1_best_diff, qC - (n / 2));
            if (m2_1_both_large <= 5) {
                cout << "m2=1 BOTH qA>n/2 and qW>n/2! n=" << n << " s1=" << s1 << " a2=" << a2
                     << " w=" << w << " qA=" << qA << " qW=" << qW << " qC=" << qC << "\n";
            }
        }
    }
    cout << "m2=1 targeted: trials=" << m2_1_trials << " both_qA_qW_large=" << m2_1_both_large
         << " best_qC_minus_half=" << m2_1_best_diff << "\n";
    return 0;
}
