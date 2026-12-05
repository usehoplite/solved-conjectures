#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <set>
#include <cstdint>

// Check if D[mask] has an out-kernel (for alpha <= 2, size 1 or 2)
static inline bool has_ok_alpha2(int n, const int adj[10], int mask) {
    int m = mask;
    while (m) {
        int u = __builtin_ctz(m);
        if (((adj[u] | (1 << u)) & mask) == mask) return true;
        m &= m - 1;
    }
    m = mask;
    while (m) {
        int u = __builtin_ctz(m);
        int m2 = m & (m - 1);
        while (m2) {
            int v = __builtin_ctz(m2);
            if (!((adj[u] >> v) & 1) && !((adj[v] >> u) & 1)) {
                if (((adj[u] | adj[v] | (1 << u) | (1 << v)) & mask) == mask) return true;
            }
            m2 &= m2 - 1;
        }
        m &= m - 1;
    }
    return false;
}

// Check if D satisfies Theorem D (D - I is OK-free for every independent set I)
// Fast necessary filter: check I = {u*} and I = {u*, b} for all b in B!
static inline bool passes_thmD_fast(int n, int b_cnt, const int adj[10]) {
    int all_v = (1 << n) - 1;
    if (has_ok_alpha2(n, adj, all_v ^ 1)) return false;
    for (int j = 0; j < b_cnt; ++j) {
        if (has_ok_alpha2(n, adj, all_v ^ 1 ^ (1 << (2 + j)))) return false;
    }
    return true;
}

// Check full Theorem D for all independent sets I of size 1 or 2
static inline bool passes_thmD_full(int n, const int adj[10]) {
    int all_v = (1 << n) - 1;
    for (int u = 0; u < n; ++u) {
        if (has_ok_alpha2(n, adj, all_v ^ (1 << u))) return false;
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!((adj[u] >> v) & 1) && !((adj[v] >> u) & 1)) {
                if (has_ok_alpha2(n, adj, all_v ^ (1 << u) ^ (1 << v))) return false;
            }
        }
    }
    return true;
}

// Check if D[mask] is Two-OKP (for 8-vertex D - u*, alpha <= 2)
static inline bool is_two_okp_8(const int adj[10], int mask8) {
    // Collect all vertices in mask8
    int verts[8], k = 0;
    int m = mask8;
    while (m) { verts[k++] = __builtin_ctz(m); m &= m - 1; }
    // Partition mask8 into V1 u V2 (fix verts[0] in V1 -> 2^7 = 128 partitions)
    for (int sub = 1; sub < (1 << 7); ++sub) {
        int v1 = (1 << verts[0]);
        for (int i = 1; i < 8; ++i)
            if ((sub >> (i - 1)) & 1) v1 |= (1 << verts[i]);
        int v2 = mask8 ^ v1;
        if (v2 == 0) continue;
        if (has_ok_alpha2(9, adj, v1) && has_ok_alpha2(9, adj, v2)) return true;
    }
    return false;
}

// Load non_sp_314.txt and see how many survive Theorem D & Lemma 2.1!
#include <fstream>
void inspect_non_sp_314() {
    std::ifstream fin("scratch/sqk-lane-audit-l271-and-seal-all-n9-alpha2/non_sp_314.txt");
    int adj[10];
    int tot = 0, pass_d_fast = 0, pass_d_full = 0, pass_lem21 = 0, has_b_c3 = 0;
    while (fin >> adj[0]) {
        for (int u = 1; u < 9; ++u) fin >> adj[u];
        tot++;
        // Check if B = {2,3,4} is C3
        bool bc3 = (((adj[2]>>3)&1) && ((adj[3]>>4)&1) && ((adj[4]>>2)&1));
        if (bc3) has_b_c3++;
        if (passes_thmD_fast(9, 3, adj)) pass_d_fast++;
        if (passes_thmD_full(9, adj)) pass_d_full++;
        if (!is_two_okp_8(adj, ((1<<9)-1) ^ 1)) pass_lem21++;
        else {
            std::cout << "  FOUND D-u* Two-OKP but D non-SP: adj=[";
            for (int u = 0; u < 9; ++u) std::cout << adj[u] << (u==8 ? "]\n" : ",");
        }
    }
    std::cout << "non_sp_314.txt: tot=" << tot << " (B=C3: " << has_b_c3 << ")"
              << " pass_ThmD_fast=" << pass_d_fast
              << " pass_ThmD_full=" << pass_d_full
              << " pass_Lem21(D-u* non-Two-OKP)=" << pass_lem21 << "\n";
}

// Also check: how many TOTAL 8-vertex oriented alpha<=2 non-Two-OKP digraphs H exist?!
// Wait: let's check how many (4,1,3) and (3,1,4) B x M^- configs (with B containing C3)
// even have NO out-kernel on D[B u M^-] \ {b}?!
// Wait: if D[(B \ {b}) u M^-] has an out-kernel K of size 1 or 2, that doesn't immediately force an OK of D - {u*, b}
// because of vertex a, UNLESS K also dominates a or K u {a} is independent!
// Actually, what about the 7-vertex graph G = D[B u M^-]:
// Every non-Two-OKP 8-vertex graph H = G + a MUST have G = H - a either:
//   - non-Two-OKP (so G is P_7 or N_7*!!), OR
//   - Two-OKP!
// Wait: let's check in non_sp_314.txt what G = D[B u M^-] looks like!

int main() {
    inspect_non_sp_314();
    return 0;
}
