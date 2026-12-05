#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
};

bool is_source_free(const Digraph& D) {
    for (int i = 0; i < D.n; i++) if (D.in[i] == 0) return false;
    return true;
}

bool has_kernel(const Digraph& D, int k) {
    uint32_t K = (1u << k) - 1;
    for (int i = 0; i < k; i++) if (D.out[i] & K) return false;
    uint32_t cov = K;
    for (int i = 0; i < k; i++) cov |= D.out[i];
    return cov == ((1u << D.n) - 1);
}

bool has_qk_disjoint_from_K(const Digraph& D, int k) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    uint32_t npp[16];
    for (int u = 0; u < n; u++) {
        uint32_t s = (1u << u) | D.out[u];
        uint32_t m = D.out[u];
        while (m) { int w = __builtin_ctz(m); m &= m - 1; s |= D.out[w]; }
        npp[u] = s;
    }
    bool found = false;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t forbid, uint32_t cov2) {
        if (found) return;
        if (cov2 == full) { found = true; return; }
        if (idx == n) return;
        uint32_t rem = cov2;
        for (int i = idx; i < n; i++) if (!(forbid & (1u << i))) rem |= npp[i];
        if (rem != full) return;
        for (int i = idx; i < n; i++) {
            if (!(forbid & (1u << i))) {
                dfs(i + 1, forbid | (1u << i) | D.out[i] | D.in[i], cov2 | npp[i]);
                if (found) return;
            }
        }
    };
    dfs(k, 0, 0);
    return found;
}

int main() {
    mt19937 rng(999);
    int tested = 0, ce = 0;
    // Force A1 = {2..2+s1-1}, A2 = {2+s1..2+s1+s2-1}, complete bipartite between A1 and A2,
    // no other arcs into K = {0, 1}!
    for (int iter = 0; iter < 100000; iter++) {
        int n = 5 + (iter % 8); // n = 5..12
        int s1 = 1 + (rng() % min(3, n - 3));
        int s2 = 1 + (rng() % min(3, n - 2 - s1));
        Digraph D; D.n = n;
        memset(D.out, 0, sizeof(D.out)); memset(D.in, 0, sizeof(D.in));
        auto add_e = [&](int u, int v) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); };

        // A1 -> 0, 1 -> A1
        for (int a = 2; a < 2 + s1; a++) { add_e(a, 0); add_e(1, a); }
        // A2 -> 1, 0 -> A2
        for (int b = 2 + s1; b < 2 + s1 + s2; b++) { add_e(b, 1); add_e(0, b); }
        // Rest of R = {2+s1+s2 .. n-1}: each gets arc from 0 or 1 or both, NO arcs to 0 or 1
        for (int r = 2 + s1 + s2; r < n; r++) {
            int c = rng() % 3;
            if (c == 0) add_e(0, r);
            else if (c == 1) add_e(1, r);
            else { add_e(0, r); add_e(1, r); }
        }
        // Complete bipartite between A1 and A2!
        for (int a = 2; a < 2 + s1; a++) {
            for (int b = 2 + s1; b < 2 + s1 + s2; b++) {
                if (rng() & 1) add_e(a, b); else add_e(b, a);
            }
        }
        // Random oriented arcs for all other pairs in R
        double p = 0.2 + 0.7 * (rng() % 100) / 100.0;
        for (int u = 2; u < n; u++) {
            for (int v = u + 1; v < n; v++) {
                if ((D.out[u] & (1u << v)) || (D.out[v] & (1u << u))) continue;
                if ((rng() % 1000) < p * 1000) {
                    if (rng() & 1) add_e(u, v); else add_e(v, u);
                }
            }
        }
        if (!is_source_free(D) || !has_kernel(D, 2)) continue;
        tested++;
        if (!has_qk_disjoint_from_K(D, 2)) {
            ce++;
            cout << "FOUND |K|=2 NO DISJOINT QK!! n=" << n << " s1=" << s1 << " s2=" << s2 << "\nEdges: [";
            bool first = true;
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) {
                if (!first) cout << ", ";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
            cout << "]\n";
            return 0;
        }
    }
    cout << "Done |K|=2 complete-bipartite search: tested=" << tested << " ce=" << ce << "\n";
    return 0;
}
