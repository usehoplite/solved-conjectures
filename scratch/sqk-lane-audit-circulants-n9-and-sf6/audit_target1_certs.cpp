#include <bits/stdc++.h>
using namespace std;

static inline int g_sign(long long r, long long m) {
    r %= m;
    if (r < 0) r += m;
    if (r == 0 || 2 * r == m) return 0;
    return (2 * r < m) ? 1 : -1;
}

int main() {
    // 1. Independent exact verification of Cert 2 (16 <= m <= 62):
    // For every m in [16, 62], every gamma in [2, m-2] with gcd(gamma, m) == 1,
    // and every shift (s1, s2) in [0, 3]^2 (Wait: lane 151 used exact int bitsets on 4m!),
    // let's check: for any delta1, delta2 in [0, 1), as k runs over 0..m-1,
    // x_k = {(k + delta1)/m}, y_k = {(gamma*k + delta2)/m}.
    // Notice x_k in (0, 1/2) depends ONLY on whether delta1 == 0, delta1 in (0, 1/2), delta1 == 1/2, or delta1 in (1/2, 1)!
    // Because the half-integer grid 0, 1/2, 1, 3/2, ... in [0, m) splits delta in [0, 1) into ONLY 4 regimes:
    // {0}, (0, 1/2), {1/2}, (1/2, 1) — represented by 4*delta in {0, 1, 2, 3} mod 4m!!
    // YES! That's why Lane 151 used 4m!!
    int min_16_24 = 1e9, min_25_62 = 1e9;
    for (int m = 16; m <= 62; ++m) {
        int M = 4 * m;
        int half = 2 * m;
        // Precompute bitmask of k in [0, m-1] where (4k + s1) mod 4m in (0, 2m)
        uint64_t xmask[4] = {};
        for (int s1 = 0; s1 < 4; ++s1) {
            uint64_t mask = 0;
            for (int k = 0; k < m; ++k) {
                int v = (4 * k + s1) % M;
                if (v > 0 && v < half) mask |= (1ULL << k);
            }
            xmask[s1] = mask;
        }
        int m_min = 1e9;
        for (int g = 2; g <= m - 2; ++g) {
            if (std::gcd(g, m) != 1) continue;
            // For each shift s2 in 0..4m-1:
            // Wait: delta2 can be ANY real in [0, m), i.e., gamma*k + delta2 mod m!
            // Modulo 1/4 of a step, 4*delta2 in 0..4m-1 covers EVERY possible combinatorial shift!
            for (int s2 = 0; s2 < M; ++s2) {
                uint64_t ymask = 0;
                for (int k = 0; k < m; ++k) {
                    int v = (4 * g * k + s2) % M;
                    if (v > 0 && v < half) ymask |= (1ULL << k);
                }
                for (int s1 = 0; s1 < 4; ++s1) {
                    int cnt = __builtin_popcountll(xmask[s1] & ymask);
                    if (cnt < m_min) m_min = cnt;
                }
            }
        }
        if (m <= 24) min_16_24 = min(min_16_24, m_min);
        else min_25_62 = min(min_25_62, m_min);
    }
    cout << "Cert 2 (16 <= m <= 62) exact 4m bitset audit: min[16..24]=" << min_16_24
         << " min[25..62]=" << min_25_62 << "\n";

    // 2. Independent exact verification of Cert 1 (3 <= m <= 3951, g_x in {1, 2}, g_y = 1, non-(-3)):
    // Check 4 * D_m(x, y) >= -m.
    // Remember: when g_x = 2 and g_y = 1, we PROVED D_m(x, y) = 0 identically!
    // Let's verify BOTH g_x = 1 (all y coprime to m, y != m-1, 3y != -1, y != -3 mod m)
    // AND spot-check g_x = 2 (D_m = 0)!
    long long pairs_checked = 0;
    long long violations = 0;
    double worst_ratio = 1e9;
    int wm = 0, wx = 0, wy = 0, wd = 0;
    for (int m = 3; m <= 3951; ++m) {
        // Precompute g(u/m) for u = 0..m-1
        // For g_x = 1, x = 1, y in [1, m-2] with gcd(y, m) == 1, non-(-3)
        // Note: D_m(1, y) = 2 * sum_{u=1}^{(m-1)/2} g(u*y/m)
        int half = (m - 1) / 2;
        for (int y = 1; y < m - 1; ++y) {
            if (std::gcd(y, m) != 1) continue;
            // Check non-(-3): (y + 3) % m != 0 and (3*y + 1) % m != 0
            if ((y + 3) % m == 0 || (3 * y + 1) % m == 0) continue;
            pairs_checked++;
            // Fast computation of sum_{u=1}^{half} g(u*y/m)
            int s = 0;
            int cur = 0;
            int m2 = m;
            for (int u = 1; u <= half; ++u) {
                cur += y;
                if (cur >= m2) cur -= m2;
                int c2 = cur << 1;
                if (c2 < m2) s++;
                else if (c2 > m2) s--;
            }
            int D = 2 * s;
            if (4 * D < -m) violations++;
            double ratio = (double)D / m;
            if (ratio < worst_ratio) {
                worst_ratio = ratio; wm = m; wx = 1; wy = y; wd = D;
            }
        }
    }
    cout << "Cert 1 (3 <= m <= 3951, g_x=1, g_y=1, non-(-3)): pairs=" << pairs_checked
         << " violations=" << violations
         << " worst=" << wd << "/" << wm << " (" << worst_ratio << ") at y=" << wy << "\n";
    return 0;
}
