#include <bits/stdc++.h>
using namespace std;

// Test the 2-Vertex Remainder & Iterative Ascent on exhaustive n=5 and random n=6..14 alpha<=2 digraphs
struct Digraph {
    int n;
    uint32_t out[32], in[32], adj[32];
    void init(int n_) {
        n = n_;
        for (int i = 0; i < n; i++) out[i] = in[i] = adj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    bool is_alpha2() const {
        for (int i = 0; i < n; i++) {
            uint32_t non_i = ((1u << n) - 1) & ~adj[i] & ~(1u << i);
            uint32_t m = non_i & ~((1u << (i + 1)) - 1);
            while (m) {
                int j = __builtin_ctz(m); m &= m - 1;
                if (non_i & ~adj[j] & ~((1u << (j + 1)) - 1)) return false;
            }
        }
        return true;
    }
    uint32_t npp_sub(int u, uint32_t sub) const {
        uint32_t o = out[u] & sub;
        uint32_t r = o | (1u << u);
        uint32_t m = o;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; r |= (out[v] & sub); }
        return r;
    }
};

// Check: for alpha<=2, take u* = argmax Phi(u), S0 = Canonical S_{u*}.
// Count how often:
// (a) S0 is already a QK
// (b) Z = V \ N++[S0] has a 2-vertex QK (Case 1 wins immediately!)
// (c) Z has a 1-vertex king z with N+[S0] cap M(z) = empty (Subcase 2A wins immediately!)
// (d) Subcase 2B: Z has only 1-vertex kings and all have N+[S0] cap M(z) != empty.
// In Subcase 2B, check if D[V] has ANY u with Phi(u)>=1/2 whose S_u is in (a),(b),(c)!
int main() {
    int pairs[10][2], idx = 0;
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) { pairs[idx][0] = i; pairs[idx][1] = j; idx++; }
    int tot = 0, c_a = 0, c_b = 0, c_c = 0, c_d = 0, all_phi_d = 0;
    vector<double> unif(5, 0.2);

    auto classify_S = [&](const Digraph& D, uint32_t S) -> int {
        int n = D.n;
        uint32_t all = (1u << n) - 1;
        uint32_t cov2 = 0, cov1 = 0, m = S;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            cov1 |= D.out[u] | (1u << u);
            cov2 |= D.npp_sub(u, all);
        }
        uint32_t Z = all & ~cov2;
        if (Z == 0) return 0; // (a) already QK
        // Check if D[Z] has a 2-vertex QK
        uint32_t mz = Z;
        while (mz) {
            int z1 = __builtin_ctz(mz); mz &= mz - 1;
            uint32_t m2 = Z & ~D.adj[z1] & ~((1u << (z1 + 1)) - 1);
            while (m2) {
                int z2 = __builtin_ctz(m2); m2 &= m2 - 1;
                if ((D.npp_sub(z1, Z) | D.npp_sub(z2, Z)) == Z) return 1; // (b) Case 1
            }
        }
        // Check if D[Z] has a 1-vertex king z with cov1 cap M(z) == 0
        mz = Z;
        while (mz) {
            int z = __builtin_ctz(mz); mz &= mz - 1;
            if (D.npp_sub(z, Z) == Z) {
                uint32_t Mz = all & ~D.adj[z] & ~(1u << z);
                if ((cov1 & Mz) == 0) return 2; // (c) Subcase 2A
            }
        }
        return 3; // (d) Subcase 2B
    };

    for (int code = 0; code < 59049; code++) {
        Digraph D; D.init(5);
        int tmp = code;
        for (int p = 0; p < 10; p++) {
            int s = tmp % 3; tmp /= 3;
            if (s == 1) D.add_arc(pairs[p][0], pairs[p][1]);
            else if (s == 2) D.add_arc(pairs[p][1], pairs[p][0]);
        }
        if (!D.is_alpha2()) continue;
        tot++;
        uint32_t all = 31;
        bool any_phi_abc = false;
        double max_phi = -1;
        int best_cls = 3;
        for (int u = 0; u < 5; u++) {
            uint32_t npl = D.out[u] | (1u << u);
            uint32_t mu = all & ~D.adj[u] & ~(1u << u);
            double phi = 0.2 * __builtin_popcount(npl) + 0.1 * __builtin_popcount(mu);
            uint32_t S = (1u << u);
            if (mu) {
                int bx = -1, bc = -1;
                uint32_t m = mu;
                while (m) {
                    int x = __builtin_ctz(m); m &= m - 1;
                    int cnt = __builtin_popcount((D.out[x] | (1u << x)) & mu);
                    if (cnt > bc) { bc = cnt; bx = x; }
                }
                S |= (1u << bx);
            }
            int cls = classify_S(D, S);
            if (phi >= 0.5 - 1e-12 && cls <= 2) any_phi_abc = true;
            if (phi > max_phi + 1e-12) { max_phi = phi; best_cls = cls; }
        }
        if (best_cls == 0) c_a++;
        else if (best_cls == 1) c_b++;
        else if (best_cls == 2) c_c++;
        else c_d++;
        if (!any_phi_abc) all_phi_d++;
    }
    cout << "Exhaustive n=5 ori alpha<=2 (unif w): tot=" << tot
         << " | argmax_Phi: (a)QK=" << c_a << " (b)Case1=" << c_b << " (c)Sub2A=" << c_c << " (d)Sub2B=" << c_d
         << " | ALL Phi>=1/2 in Sub2B: " << all_phi_d << "\n";
    return 0;
}
