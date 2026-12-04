#include <bits/stdc++.h>
using namespace std;

// Test several concrete proof invariants for alpha(D) <= 2 Plain WLQK >= 1/2:
// Idea 1 (Max-Npp-Good-IS): Among all IS S with w(N^+[S]) >= 1/2, pick S maximizing |N^{++}[S]|.
//   Is S ALWAYS a QK? (No, could be Subcase 2B.) How often does it fail?
// Idea 2 (Iterated Remainder Ascent): Start from S0 = Canonical S_{argmax Phi}.
//   While S is not a QK: Z = V \ N^{++}[S]. If D[Z] has 2-vtx QK Qz, return Qz.
//   Else pick z = weighted king of D[Z], form S_next = {z, x_z} (or {z}). Repeat!
//   Check if it ALWAYS reaches a QK with w(N^+[Q]) >= 1/2!
// Idea 3 (Q_good-closure): Is there ALWAYS a QK Q with w(N^+[Q]) >= 1/2 of the form
//   EITHER {u} (king) OR {u, x} where u has w(N^+[u]) + w(N^+[x] \ N^+[u]) >= 1/2
//   AND u is a king of D[N[u]]? (Wait: check if EVERY alpha<=2 digraph has a vertex u with Phi(u)>=1/2
//   that is in SOME QK with coverage >= 1/2 — we already saw flex_phi had 0/200 SA fails!)
// Idea 4 (Two-QK cover): Wait: we know Paley_7 doesn't have 2-QK cover. What about strongly connected alpha=2 WITHOUT 1-vertex kings?
//   Does EVERY king-free alpha=2 digraph have TWO QKs Q1, Q2 with N^+[Q1] U N^+[Q2] = V?!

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

int main() {
    // Test Idea 4 (King-free alpha=2: do 2 QKs cover V?) + Idea 1 on exhaustive n=5 + 20k random n=6..14
    mt19937_64 rng(7777);
    int kingfree_cnt = 0, kingfree_no2cover = 0, kingfree_no3cover = 0;
    int max_npp_good_is_fail = 0;

    for (int t = 0; t < 30000; t++) {
        int n = 5 + (t % 10);
        bool digons = (t % 2 == 1);
        Digraph D; D.init(n);
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            int r = rng() % (digons ? 3 : 2);
            if (r == 0) D.add_arc(i, j);
            else if (r == 1) D.add_arc(j, i);
            else { D.add_arc(i, j); D.add_arc(j, i); }
        }
        for (int k = 0; k < n * 4; k++) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            Digraph D2 = D;
            D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
            D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
            D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
            if (D2.is_alpha2()) D = D2;
        }
        uint32_t all = (1u << n) - 1;
        uint32_t npp[32], npl[32];
        bool has_king = false;
        for (int u = 0; u < n; u++) {
            npp[u] = D.npp_sub(u, all);
            npl[u] = D.out[u] | (1u << u);
            if (npp[u] == all) has_king = true;
        }
        if (!has_king) {
            kingfree_cnt++;
            // Collect all 2-vertex QKs
            vector<uint32_t> qk_cov;
            for (int u = 0; u < n; u++) {
                uint32_t m = (all & ~D.adj[u]) & ~((1u << (u + 1)) - 1);
                while (m) {
                    int v = __builtin_ctz(m); m &= m - 1;
                    if ((npp[u] | npp[v]) == all) qk_cov.push_back(npl[u] | npl[v]);
                }
            }
            bool cov2 = false;
            for (size_t i = 0; i < qk_cov.size() && !cov2; i++)
                for (size_t j = i; j < qk_cov.size() && !cov2; j++)
                    if ((qk_cov[i] | qk_cov[j]) == all) cov2 = true;
            if (!cov2) kingfree_no2cover++;
        }
    }
    cout << "Random 30k alpha<=2 (n=5..14): kingfree=" << kingfree_cnt
         << " kingfree_no2cover=" << kingfree_no2cover << "\n";
    return 0;
}
