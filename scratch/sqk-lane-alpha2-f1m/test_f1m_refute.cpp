#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    uint32_t nonadj(int v) const {
        uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1);
        return all & ~(out[v] | in[v] | (1u << v));
    }
    uint32_t nplus_closed(uint32_t mask) const {
        uint32_t res = mask;
        for (int u = 0; u < n; u++) if (mask & (1u << u)) res |= out[u];
        return res;
    }
    uint32_t npp_closed(uint32_t mask) const {
        return nplus_closed(nplus_closed(mask));
    }
    bool is_qk_sub(uint32_t mask, uint32_t sub) const {
        if ((mask & sub) != mask) return false;
        for (int u = 0; u < n; u++) if (mask & (1u << u)) if (out[u] & mask) return false;
        uint32_t d1 = mask;
        for (int u = 0; u < n; u++) if (mask & (1u << u)) d1 |= (out[u] & sub);
        uint32_t d2 = d1;
        for (int u = 0; u < n; u++) if (d1 & (1u << u)) d2 |= (out[u] & sub);
        return d2 == sub;
    }
    vector<uint32_t> qks_of_sub(uint32_t sub) const {
        vector<int> verts;
        for (int i = 0; i < n; i++) if (sub & (1u << i)) verts.push_back(i);
        vector<uint32_t> res;
        int m = verts.size();
        if (m == 0) { res.push_back(0); return res; }
        // Recursive independent set enumeration
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbidden) {
            if (idx == m) {
                if (cur != 0 && is_qk_sub(cur, sub)) res.push_back(cur);
                return;
            }
            int v = verts[idx];
            dfs(idx + 1, cur, forbidden);
            if (!(forbidden & (1u << v))) {
                dfs(idx + 1, cur | (1u << v), forbidden | out[v] | in[v]);
            }
        };
        dfs(0, 0, 0);
        return res;
    }
    vector<uint32_t> compute_f1m() const {
        uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1);
        set<uint32_t> res;
        for (int v = 0; v < n; v++) {
            uint32_t mv = nonadj(v);
            auto qm = qks_of_sub(mv);
            for (uint32_t q : qm) {
                uint32_t cand = (1u << v) | q;
                if (is_qk_sub(cand, all)) res.insert(cand);
            }
        }
        return vector<uint32_t>(res.begin(), res.end());
    }
    bool has_valid_lift(int v) const {
        uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1);
        uint32_t mv = nonadj(v);
        auto qm = qks_of_sub(mv);
        for (uint32_t q : qm) {
            if (is_qk_sub((1u << v) | q, all)) return true;
        }
        return false;
    }
};

// Part 1: Search vertex-transitive block-circulants Z_k x Z_3 (n = 3k <= 30) for F1M(D) = empty!
void test_block_circulants() {
    cout << "=== Testing vertex-transitive block-circulants Z_k x Z_3 for F1M = empty ===\n";
    // Between block 0 and block s (for 1 <= s < k):
    // type 0: no arcs (non-adjacent)
    // type 1: complete B_0 -> B_s
    // type 2: matching (0->0, 1->1, 2->2) B_0 -> B_s
    // type 3: anti-matching (0->1, 0->2, etc.) B_0 -> B_s
    // type 4: complete B_s -> B_0
    // type 5: matching B_s -> B_0
    // For vertex-transitivity, we only need to check if vertex 0 has a valid M(0)-lift!
    // Inside each block: C_3 (0->1->2->0) or independent set (E_3).
    mt19937 rng(777);
    for (int k : {4, 5, 6, 7, 8, 9, 10}) {
        int n = 3 * k;
        int half = k / 2;
        int found_empty = 0;
        int trials = (k <= 7) ? 5000 : 2000;
        for (int t = 0; t < trials; t++) {
            bool inner_c3 = (t % 4 != 0);
            // Assign relation for each s in 1..half
            vector<int> rel(k, 0); // relation of B_0 to B_s
            for (int s = 1; s <= half; s++) {
                if (2 * s == k) {
                    // self-opposite: must be symmetric! Either 0 (none) or 6 (complete digon) or 7 (matching digon)
                    int r = rng() % 3;
                    rel[s] = (r == 0) ? 0 : (r == 1 ? 0 : 7);
                } else {
                    int r = rng() % 6; // 0:none, 1:comp+, 2:match+, 3:antimatch+, 4:comp-, 5:match-
                    rel[s] = r;
                }
            }
            Digraph D(n);
            if (inner_c3) {
                for (int b = 0; b < k; b++) {
                    D.add_arc(3*b+0, 3*b+1);
                    D.add_arc(3*b+1, 3*b+2);
                    D.add_arc(3*b+2, 3*b+0);
                }
            }
            for (int b = 0; b < k; b++) {
                for (int s = 1; s <= half; s++) {
                    int nb = (b + s) % k;
                    int r = rel[s];
                    if (r == 0) continue;
                    if (r == 1) { // comp b -> nb
                        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) D.add_arc(3*b+i, 3*nb+j);
                    } else if (r == 2) { // match b -> nb
                        for (int i = 0; i < 3; i++) D.add_arc(3*b+i, 3*nb+i);
                    } else if (r == 3) { // antimatch b -> nb
                        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (i != j) D.add_arc(3*b+i, 3*nb+j);
                    } else if (r == 4) { // comp nb -> b
                        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) D.add_arc(3*nb+j, 3*b+i);
                    } else if (r == 5) { // match nb -> b
                        for (int i = 0; i < 3; i++) D.add_arc(3*nb+i, 3*b+i);
                    } else if (r == 7) { // digon match
                        for (int i = 0; i < 3; i++) { D.add_arc(3*b+i, 3*nb+i); D.add_arc(3*nb+i, 3*b+i); }
                    }
                }
            }
            // Check M(0) size <= 12 so qks_of_sub is fast
            int msz = __builtin_popcount(D.nonadj(0));
            if (msz > 12) continue;
            if (!D.has_valid_lift(0)) {
                found_empty++;
                cout << "!!! FOUND EMPTY F1M(D) VERTEX-TRANSITIVE BLOCK-CIRCULANT !!! k=" << k << " n=" << n
                     << " inner_c3=" << inner_c3 << " |M(0)|=" << msz << "\n";
                cout << "  rels:";
                for (int s = 1; s <= half; s++) cout << " s" << s << "=" << rel[s];
                cout << "\n";
                // Verify ALL vertices have no valid lift
                int good = 0;
                for (int v = 0; v < n; v++) if (D.has_valid_lift(v)) good++;
                cout << "  good_verts=" << good << "/" << n << "\n";
                break;
            }
        }
        cout << "  k=" << k << " (n=" << n << "): found_empty=" << found_empty << "\n";
    }
}

// Part 2: Weaponize T_8 + (W, C_3) gadget to refute F1M(D) Quadratic LQK!
void test_t8_f1m_refutation() {
    cout << "\n=== Testing T_8 + C_3-block gadget to refute F1M(D) QLQK ===\n";
    // First find an 8-vertex tournament T_8 where removing king 0 violates QLQK!
    // Better yet: find ANY tournament T_8 and f where max_{v != 0} f(N^+[v]) < 1/2 + ||f||_2^2 / 2!
    mt19937 rng(2026);
    Digraph T8(8);
    vector<double> f8;
    bool found_t8 = false;
    for (int trial = 0; trial < 20000 && !found_t8; trial++) {
        Digraph T(8);
        for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) {
            if (rng() % 2) T.add_arc(i, j); else T.add_arc(j, i);
        }
        // Check if removing king 0 violates QLQK for some f
        vector<uint32_t> covs;
        bool k0 = T.is_qk_sub(1u << 0, 255);
        if (!k0) continue;
        for (int v = 1; v < 8; v++) if (T.is_qk_sub(1u << v, 255)) covs.push_back(T.nplus_closed(1u << v));
        // Try random weights
        for (int w = 0; w < 100; w++) {
            vector<double> f(8);
            double s = 0;
            for (int i = 0; i < 8; i++) { f[i] = (rng() % 5); s += f[i]; }
            if (s == 0) continue;
            for (int i = 0; i < 8; i++) f[i] /= s;
            double l2 = 0; for (double x : f) l2 += x * x;
            double mx = 0;
            for (uint32_t c : covs) {
                double cs = 0;
                for (int i = 0; i < 8; i++) if (c & (1u << i)) cs += f[i];
                mx = max(mx, cs);
            }
            if (mx < 0.5 + 0.5 * l2 - 0.01) {
                T8 = T; f8 = f; found_t8 = true;
                cout << "Found T_8 where Q(T_8)\\{0} fails QLQK: max=" << mx << " < RHS=" << (0.5 + 0.5*l2) << "\n";
                break;
            }
        }
    }
    if (!found_t8) { cout << "Could not find T_8\n"; return; }

    // Now attach W = {8,9,10} and C = {11,12,13} (C_3: 11->12->13->11) to block vertex 0 from F1M(D)!
    // Requirements to block vertex 0 from anchoring F1M(D):
    // - M(0) = C = {11,12,13} (so 0 is adj to all of T8\{0} and all of W, non-adj to C)
    // - W <= N^-(0) (so 8,9,10 -> 0)
    // - No vertex of N^+_{T8}(0) has an arc to W!
    // - c_i -> w_i for i=0,1,2, and no other arc from C to W.
    // Also we want NO QK in F1M(D) to contain 0 OR cover f >= RHS!
    for (int trial = 0; trial < 5000; trial++) {
        Digraph D(14);
        // Copy T8
        for (int i = 0; i < 8; i++) for (int j = 0; j < 8; j++)
            if (T8.out[i] & (1u << j)) D.add_arc(i, j);
        // C_3 on 11,12,13
        D.add_arc(11, 12); D.add_arc(12, 13); D.add_arc(13, 11);
        // W -> 0 and c_i -> w_i
        for (int i = 0; i < 3; i++) {
            D.add_arc(8 + i, 0);
            D.add_arc(11 + i, 8 + i);
            // Between w_i and other c_j: either w_i -> c_j or non-adj
            for (int j = 0; j < 3; j++) if (i != j) {
                if (rng() % 2) D.add_arc(8 + i, 11 + j);
            }
        }
        // Inside W: random tournament or C_3
        for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) {
            if (rng() % 2) D.add_arc(8 + i, 8 + j); else D.add_arc(8 + j, 8 + i);
        }
        // Between T8\{0} and W:
        // If x in N^+(0): MUST NOT have x -> w_i! So either w_i -> x or non-adj.
        // Wait: if w_i -> x, then w_i covers x! To keep f(N^+[w_i]) small, prefer non-adj when f[x]>0, or T8\N^+[0] -> W!
        for (int x = 1; x < 8; x++) {
            bool in_nout0 = (T8.out[0] & (1u << x)) != 0;
            for (int i = 0; i < 3; i++) {
                if (in_nout0) {
                    // Cannot have x -> w_i!
                    if (f8[x] == 0 && (rng() % 2)) D.add_arc(8 + i, x);
                    // else non-adj (or occasionally w_i -> x)
                    else if (rng() % 5 == 0) D.add_arc(8 + i, x);
                } else {
                    // x in N^-(0): prefer x -> w_i so w_i doesn't cover x and x dominates w_i
                    if (rng() % 5 != 0) D.add_arc(x, 8 + i);
                }
            }
            // Between x in T8\{0} and C: prefer x -> C so C doesn't cover T8 and x dominates C
            for (int i = 0; i < 3; i++) {
                if (rng() % 5 != 0) D.add_arc(x, 11 + i);
            }
        }
        auto f1m = D.compute_f1m();
        double l2 = 0; for (double x : f8) l2 += x * x;
        double rhs = 0.5 + 0.5 * l2;
        double mx = 0;
        for (uint32_t q : f1m) {
            uint32_t c = D.nplus_closed(q);
            double s = 0;
            for (int i = 0; i < 8; i++) if (c & (1u << i)) s += f8[i];
            mx = max(mx, s);
        }
        if (mx < rhs - 1e-6) {
            cout << "!!! REFUTED F1M(D) QUADRATIC LQK ON n=14 !!! max=" << mx << " < RHS=" << rhs
                 << " |F1M|=" << f1m.size() << "\n";
            cout << "f8:"; for (double x : f8) cout << " " << x; cout << "\n";
            for (int i = 0; i < 14; i++) {
                cout << "  " << i << ":";
                for (int j = 0; j < 14; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                cout << "\n";
            }
            return;
        }
    }
    cout << "No refutation in initial T_8 + C_3 random cross-arc sweep (5000 trials).\n";
}

int main() {
    test_block_circulants();
    test_t8_f1m_refutation();
    return 0;
}
