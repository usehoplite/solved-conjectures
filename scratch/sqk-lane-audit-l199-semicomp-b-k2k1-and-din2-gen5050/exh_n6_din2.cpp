#include <bits/stdc++.h>
using namespace std;

// Exhaustive symmetry-broken certification of Strong P on ALL n=6 source-free Delta^- <= 2 digraphs.
// Symmetry breaking: vertex 0 has either d^-(0)=1 with N^-(0)={1}, or d^-(0)=2 with N^-(0)={1,2}.
// Every n=6 source-free Delta^- <= 2 digraph is isomorphic (by relabeling V\{0}) to one of these 2 * 15^5 = 1,518,750 digraphs.

struct Digraph {
    uint8_t out[6], in[6], undir[6];
};

static inline bool is_sc(const Digraph &D) {
    uint8_t vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint8_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != 63) return false;
    vis = 1; q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint8_t nxt = D.in[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == 63;
}

static inline bool check_strong_p(const Digraph &D) {
    uint8_t qk_Q[32], qk_Np[32];
    int m = 0;
    // Enumerate all nonempty independent sets (n=6 => at most 63 subsets)
    for (uint8_t mask = 1; mask < 64; ++mask) {
        // Check independence
        uint8_t mm = mask, forb = 0;
        bool ok = true;
        while (mm) {
            int u = __builtin_ctz(mm); mm &= mm - 1;
            if (D.undir[u] & mask) { ok = false; break; }
        }
        if (!ok) continue;
        uint8_t Np = mask;
        mm = mask;
        while (mm) { int u = __builtin_ctz(mm); mm &= mm - 1; Np |= D.out[u]; }
        uint8_t r2 = Np;
        mm = Np & ~mask;
        while (mm) { int u = __builtin_ctz(mm); mm &= mm - 1; r2 |= D.out[u]; }
        if (r2 == 63) {
            // Check against previous QKs immediately for early exit!
            for (int i = 0; i < m; ++i) {
                if ((qk_Q[i] & mask) == 0 && (qk_Np[i] | Np) == 63) return true;
            }
            qk_Q[m] = mask;
            qk_Np[m] = Np;
            m++;
        }
    }
    return false;
}

int main() {
    vector<uint8_t> choices[6];
    choices[0] = { (uint8_t)(1u << 1), (uint8_t)((1u << 1) | (1u << 2)) };
    for (int v = 1; v < 6; ++v) {
        for (int u = 0; u < 6; ++u) if (u != v) choices[v].push_back(1u << u);
        for (int u = 0; u < 6; ++u) if (u != v)
            for (int w = u + 1; w < 6; ++w) if (w != v)
                choices[v].push_back((1u << u) | (1u << w));
    }

    long long tot_sf = 0, tot_sc = 0, esc_sf = 0, esc_sc = 0;
    Digraph D;
    for (uint8_t m0 : choices[0]) {
        D.in[0] = m0;
        for (uint8_t m1 : choices[1]) {
            D.in[1] = m1;
            for (uint8_t m2 : choices[2]) {
                D.in[2] = m2;
                for (uint8_t m3 : choices[3]) {
                    D.in[3] = m3;
                    for (uint8_t m4 : choices[4]) {
                        D.in[4] = m4;
                        for (uint8_t m5 : choices[5]) {
                            D.in[5] = m5;
                            for (int i = 0; i < 6; ++i) D.out[i] = D.undir[i] = 0;
                            for (int i = 0; i < 6; ++i) {
                                uint8_t m = D.in[i];
                                while (m) {
                                    int u = __builtin_ctz(m); m &= m - 1;
                                    D.out[u] |= (1u << i);
                                    D.undir[u] |= (1u << i);
                                    D.undir[i] |= (1u << u);
                                }
                            }
                            tot_sf++;
                            bool sc = is_sc(D);
                            if (sc) tot_sc++;
                            if (!check_strong_p(D)) {
                                esc_sf++;
                                if (sc) esc_sc++;
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "EXHAUSTIVE n=6 (symmetry-broken, 100% of all 15^6 = 11,390,625 SF Delta^-<=2 digraphs):\n";
    cout << "  Checked representatives: SF=" << tot_sf << " (SC=" << tot_sc << ")\n";
    cout << "  Strong P escapers:       SF=" << esc_sf << " (SC=" << esc_sc << ")\n";
    return 0;
}
