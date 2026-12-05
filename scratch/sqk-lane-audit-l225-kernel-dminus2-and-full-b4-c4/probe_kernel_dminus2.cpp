#include <bits/stdc++.h>
using namespace std;

// Fast bitmask ops for n <= 20
using Mask = uint32_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_edge(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    Mask n1(Mask S) const {
        Mask res = S;
        for (int u = 0; u < n; u++) if (S & (1u << u)) res |= out[u];
        return res;
    }
    Mask n2(Mask S) const {
        return n1(n1(S));
    }
    bool is_indep(Mask S) const {
        for (int u = 0; u < n; u++) if ((S & (1u << u)) && (out[u] & S)) return false;
        return true;
    }
    bool is_qk(Mask S) const {
        return is_indep(S) && n2(S) == ((1u << n) - 1);
    }
};

// Check if induced subgraph on `verts` has an outward kernel
Mask find_kernel(const Digraph& D, Mask verts) {
    // Backtracking on independent sets covering verts
    vector<int> vs;
    for (int i = 0; i < D.n; i++) if (verts & (1u << i)) vs.push_back(i);
    int m = vs.size();
    Mask found = 0;
    bool ok = false;
    function<void(int, Mask, Mask)> dfs = [&](int idx, Mask cur, Mask cov) {
        if (ok) return;
        if (cov == verts) { found = cur; ok = true; return; }
        if (idx == m) return;
        int v = vs[idx];
        // Option 1: include v if independent of cur
        if (((D.out[v] | D.in[v]) & cur) == 0) {
            dfs(idx + 1, cur | (1u << v), cov | ((D.out[v] | (1u << v)) & verts));
        }
        if (ok) return;
        // Option 2: skip v (only feasible if v can still be covered by later vertices)
        // Prune: check if v is covered or has an in-neighbor among remaining vertices
        Mask rem = 0;
        for (int j = idx + 1; j < m; j++) rem |= (1u << vs[j]);
        if ((cov & (1u << v)) || (D.in[v] & rem)) {
            dfs(idx + 1, cur, cov);
        }
    };
    dfs(0, 0, 0);
    return ok ? found : 0;
}

// Check if D has a Strong-P pair by:
// (1) Fixed K: Q0 = K, Q1 subset V\K
// (2) K-drop: Q0 = K \ B (for some B subset K), Q1 = (almost-kernel of H) U B'
// (3) General Strong-P search (for n <= 16)
bool test_k_drop_mate(const Digraph& D, Mask K, Mask& out_Q0, Mask& out_Q1) {
    // Try dropping subsets of K of size 0, 1, 2... wait: let's test size 0 and size 1, and also general Q0 <= K!
    Mask H = ((1u << D.n) - 1) ^ K;
    // Check size 0: does H have a kernel?
    Mask kH = find_kernel(D, H);
    if (kH && D.is_qk(kH)) { out_Q0 = K; out_Q1 = kH; return true; }
    // Check all almost-kernels of H? Better: check if ANY Q0 <= K (with |K \ Q0| <= 2) has kernel in D - Q0!
    vector<int> kverts;
    for (int i = 0; i < D.n; i++) if (K & (1u << i)) kverts.push_back(i);
    // Try |drop| = 1
    for (int u : kverts) {
        Mask Q0 = K ^ (1u << u);
        if (!D.is_qk(Q0)) continue;
        Mask Q1 = find_kernel(D, ((1u << D.n) - 1) ^ Q0);
        if (Q1) { out_Q0 = Q0; out_Q1 = Q1; return true; }
    }
    // Try |drop| = 2
    for (size_t i = 0; i < kverts.size(); i++) {
        for (size_t j = i + 1; j < kverts.size(); j++) {
            Mask Q0 = K ^ (1u << kverts[i]) ^ (1u << kverts[j]);
            if (!D.is_qk(Q0)) continue;
            Mask Q1 = find_kernel(D, ((1u << D.n) - 1) ^ Q0);
            if (Q1) { out_Q0 = Q0; out_Q1 = Q1; return true; }
        }
    }
    return false;
}

int main() {
    mt19937 rng(20261205);

    // Test 1: Lane 225's 15-vertex 2-in-regular witness Z1 U Z2 + {q_{i,j}}
    {
        Digraph D(15);
        // Z1 = {0,1,2} C3, Z2 = {3,4,5} C3
        D.add_edge(0,1); D.add_edge(1,2); D.add_edge(2,0);
        D.add_edge(3,4); D.add_edge(4,5); D.add_edge(5,3);
        // K = {6..14}: q_{i,j} = 6 + 3*i + (j-3)
        Mask K = 0;
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) {
                int q = 6 + 3*i + j;
                K |= (1u << q);
                D.add_edge(i, q);
                D.add_edge(3 + j, q);
            }
        }
        // K -> H arcs so every v in {0..5} has 1 in-neighbor in K (total in-deg = 2 everywhere!)
        D.add_edge(6, 0); D.add_edge(7, 1); D.add_edge(8, 2);
        D.add_edge(9, 3); D.add_edge(10, 4); D.add_edge(11, 5);
        // Check 2-in-regular
        bool reg2 = true;
        for (int v = 0; v < 15; v++) if (__builtin_popcount(D.in[v]) != 2) reg2 = false;
        Mask q0=0, q1=0;
        bool ok = test_k_drop_mate(D, K, q0, q1);
        cout << "15v 2-in-reg witness: 2-in-reg=" << reg2
             << " K_is_kernel=" << (D.is_indep(K) && D.n1(K) == ((1u<<15)-1))
             << " K-drop-mate=" << ok << " |K\\Q0|=" << __builtin_popcount(K ^ q0) << "\n";
    }

    // Test 2: Adversarial multi-odd-cycle kernel-admitting Delta^- <= 2 SF digraphs (n = 8..16)
    // Specifically force 2 or 3 odd cycles C3 in H = D - K, and pack K with d^-=1 and d^-=2 vertices!
    int total = 0, fixed_k_fail = 0, kdrop_ok = 0, kdrop_fail = 0;
    int total_2in = 0, fixed_k_fail_2in = 0, kdrop_ok_2in = 0, kdrop_fail_2in = 0;
    int total_d1_blocked = 0, kdrop_fail_d1 = 0;
    for (int trial = 0; trial < 25000; trial++) {
        int r = (trial % 3 == 0) ? 1 : (trial % 3 == 1 ? 2 : 3); // number of C3s in H
        int h_sz = 3 * r + (rng() % 3);
        int k_sz = max(2, min(16 - h_sz, 2 + (int)(rng() % 7)));
        int n = h_sz + k_sz;
        if (n > 16) continue;
        Digraph D(n);
        Mask K = 0;
        for (int i = h_sz; i < n; i++) K |= (1u << i);
        // Build r disjoint C3s in H = {0..h_sz-1}
        for (int c = 0; c < r; c++) {
            int a = 3*c, b = 3*c+1, d = 3*c+2;
            D.add_edge(a, b); D.add_edge(b, d); D.add_edge(d, a);
        }
        // Extra vertices in H hang off random earlier vertices in H (optional)
        for (int v = 3*r; v < h_sz; v++) {
            if (rng() % 2) D.add_edge(rng() % v, v);
        }
        // Make K a kernel: each v in H gets 1 in-neighbor in K (so d^-(v) <= 2!)
        for (int v = 0; v < h_sz; v++) {
            int q = h_sz + (rng() % k_sz);
            D.add_edge(q, v);
            if (__builtin_popcount(D.in[v]) < 2 && (rng() % 3 == 0)) {
                int q2 = h_sz + (rng() % k_sz);
                if (q2 != q) D.add_edge(q2, v);
            }
        }
        // Give each q in K 1 or 2 in-neighbors in H
        bool make_2in = (trial % 2 == 0);
        for (int q = h_sz; q < n; q++) {
            int u1 = rng() % h_sz;
            D.add_edge(u1, q);
            if (make_2in || (rng() % 2 == 0)) {
                int u2 = rng() % h_sz;
                if (u2 != u1) D.add_edge(u2, q);
                else D.add_edge((u1 + 1) % h_sz, q);
            }
        }
        // Verify source-free, Delta^- <= 2, K is kernel
        bool ok_g = D.is_indep(K) && D.n1(K) == ((1u << n) - 1);
        bool is_2in = true;
        for (int v = 0; v < n; v++) {
            int d = __builtin_popcount(D.in[v]);
            if (d < 1 || d > 2) ok_g = false;
            if (d != 2) is_2in = false;
        }
        if (!ok_g) continue;
        total++;
        if (is_2in) total_2in++;

        // Check if ANY Q1 <= H is a QK of D (fixed K mate)
        // Quick check via transversal of C3s:
        // Actually just test K-drop (size 0, 1, 2)
        Mask q0 = 0, q1 = 0;
        bool kd = test_k_drop_mate(D, K, q0, q1);
        if (kd) {
            kdrop_ok++;
            if (is_2in) kdrop_ok_2in++;
        } else {
            kdrop_fail++;
            if (is_2in) kdrop_fail_2in++;
            if (kdrop_fail <= 3) {
                cout << "K-drop (<=2) FAILED at n=" << n << " r=" << r << " k_sz=" << k_sz << " 2in=" << is_2in << "\n";
            }
        }
    }
    cout << "Random multi-C3 kernel-admitting Delta^-<=2: total=" << total
         << " kdrop(<=2)_ok=" << kdrop_ok << " kdrop_fail=" << kdrop_fail << "\n";
    cout << "  2-in-regular subset: total=" << total_2in
         << " kdrop(<=2)_ok=" << kdrop_ok_2in << " kdrop_fail=" << kdrop_fail_2in << "\n";
    return 0;
}
