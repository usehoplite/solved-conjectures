#include <bits/stdc++.h>
using namespace std;

static inline bool has_hc_multiplier(int n, int a, int b, int c) {
    int half = n / 2;
    int ra = a, rb = b, rc = c;
    for (int u = 1; u < n; ++u) {
        if (ra >= 1 && ra <= half && rb >= 1 && rb <= half && rc >= 1 && rc <= half) {
            return true;
        }
        ra += a; if (ra >= n) ra -= n;
        rb += b; if (rb >= n) rb -= n;
        rc += c; if (rc >= n) rc -= n;
    }
    return false;
}

static inline int D_val_fast(int m, int x, int y) {
    int s = 0, rx = 0, ry = 0;
    int half = (m + 1) / 2;
    bool even = (m % 2 == 0);
    int mid = m / 2;
    for (int u = 0; u < m; ++u) {
        int gx = (rx == 0 || (even && rx == mid)) ? 0 : (rx < half ? 1 : -1);
        int gy = (ry == 0 || (even && ry == mid)) ? 0 : (ry < half ? 1 : -1);
        s += gx * gy;
        rx += x; if (rx >= m) rx -= m;
        ry += y; if (ry >= m) ry -= m;
    }
    return s;
}

int main() {
    auto t0 = chrono::steady_clock::now();

    // =========================================================================
    // CERT 1: For ALL 3 <= m <= 3780, ALL x in {1, 2} (x | m, 2x != m),
    //         and ALL y in {1..m-1} with gcd(y, m) = 1, 2y != m, x+y != m:
    //         if (x, y) is NOT a (-3)-pair (3x+y != 0 and x+3y != 0 mod m),
    //         verify 4 * D_m(x, y) >= -m (exact integer!).
    // =========================================================================
    long long cert1_checked = 0;
    long long cert1_violations = 0;
    double worst_ratio = 1e9;
    tuple<int,int,int,int> worst_rec;
    for (int m = 3; m <= 3951; ++m) {
        for (int x : {1, 2}) {
            if (m % x != 0 || 2 * x >= m) continue;
            int limit = (m - 1) / 2;
            for (int y = 1; y <= limit; ++y) {
                if (std::gcd(y, m) != 1) continue;
                int D = D_val_fast(m, x, y);
                if ((x + y) % m != 0) {
                    bool is_neg3 = ((3 * x + y) % m == 0) || ((x + 3 * y) % m == 0);
                    if (!is_neg3) {
                        cert1_checked++;
                        if (4 * D < -m) cert1_violations++;
                        double r = (double)D / m;
                        if (r < worst_ratio) { worst_ratio = r; worst_rec = {m, x, y, D}; }
                    }
                }
                int y2 = m - y;
                if (y2 != y && (x + y2) % m != 0) {
                    bool is_neg3 = ((3 * x + y2) % m == 0) || ((x + 3 * y2) % m == 0);
                    if (!is_neg3) {
                        cert1_checked++;
                        int D2 = -D;
                        if (4 * D2 < -m) cert1_violations++;
                        double r = (double)D2 / m;
                        if (r < worst_ratio) { worst_ratio = r; worst_rec = {m, x, y2, D2}; }
                    }
                }
            }
        }
    }
    auto t1 = chrono::steady_clock::now();
    cout << "[CERT 1] 3 <= m <= 3951 (g_x in {1,2}, g_y=1, non-(-3)): checked=" << cert1_checked
         << ", violations (4*D < -m)=" << cert1_violations
         << ", worst D/m=" << fixed << setprecision(6) << worst_ratio
         << " at (m=" << get<0>(worst_rec) << ",x=" << get<1>(worst_rec)
         << ",y=" << get<2>(worst_rec) << ",D=" << get<3>(worst_rec) << ")"
         << " [" << chrono::duration<double>(t1 - t0).count() << "s]\n";

    // =========================================================================
    // CERT 2: Shifted 2-variable (+1, +1) count >= 1 for ALL 16 <= m <= 62,
    //         ALL r in Z_m^* \ {1, m-1}, ALL shifts (a4 in 0..3, b4 in 0..4m-1).
    // =========================================================================
    int min_16_24 = 1e9, min_25_62 = 1e9;
    for (int m = 16; m <= 62; ++m) {
        int M4 = 4 * m;
        uint64_t a_masks[4] = {0, 0, 0, 0};
        for (int a4 = 0; a4 < 4; ++a4) {
            uint64_t mask = 0;
            for (int v = 0; v < m; ++v) {
                int t = (a4 + 4 * v) % M4;
                if (t > 0 && t < 2 * m) mask |= (1ULL << v);
            }
            a_masks[a4] = mask;
        }
        int min_m = 1e9;
        for (int r = 2; r < m - 1; ++r) {
            if (std::gcd(r, m) != 1) continue;
            int step_b = (4 * r) % M4;
            for (int b4 = 0; b4 < M4; ++b4) {
                uint64_t bmask = 0;
                int tb = b4;
                for (int v = 0; v < m; ++v) {
                    if (tb > 0 && tb < 2 * m) bmask |= (1ULL << v);
                    tb += step_b; if (tb >= M4) tb -= M4;
                }
                for (int a4 = 0; a4 < 4; ++a4) {
                    int c = __builtin_popcountll(a_masks[a4] & bmask);
                    if (c < min_m) min_m = c;
                }
            }
        }
        if (m <= 24) min_16_24 = min(min_16_24, min_m);
        else min_25_62 = min(min_25_62, min_m);
    }
    auto t2 = chrono::steady_clock::now();
    cout << "[CERT 2] Shifted 2-var (+1,+1) 16 <= m <= 62: min(16..24)=" << min_16_24
         << ", min(25..62)=" << min_25_62
         << " [" << chrono::duration<double>(t2 - t1).count() << "s]\n";

    // =========================================================================
    // CERT 3a: Exhaustive ALL pairwise-coprime triples for 7 <= n <= 650
    //          (deduplicating HC failures by Z_n^* orbits).
    // CERT 3b: Exhaustive Case B1 (g_a >= 5, g_b >= 3, g_a <= sqrt(n)) for 651 <= n <= 960.
    // =========================================================================
    long long c3a_checked = 0;
    set<tuple<int,int,int,int>> fail_orbits;
    for (int n = 7; n <= 650; ++n) {
        int half = n / 2;
        bool is_even = (n % 2 == 0);
        for (int ga = 1; 3 * ga <= n; ++ga) {
            if (n % ga != 0) continue;
            int a = ga;
            for (int b = 1; b < n; ++b) {
                if (b == a || (a + b) == n || (is_even && b == half)) continue;
                if (is_even && abs(a - b) == half) continue;
                int gb = std::gcd(b, n);
                if (gb > ga || std::gcd(ga, gb) != 1) continue;
                for (int c = b + 1; c < n; ++c) {
                    if (c == a || (a + c) == n || (b + c) == n || (is_even && c == half)) continue;
                    if (is_even && (abs(a - c) == half || abs(b - c) == half)) continue;
                    int gc = std::gcd(c, n);
                    if (gc > ga || std::gcd(ga, gc) != 1 || std::gcd(gb, gc) != 1) continue;
                    c3a_checked++;
                    if (!has_hc_multiplier(n, a, b, c)) {
                        tuple<int,int,int> best = {n, n, n};
                        for (int u = 1; u < n; ++u) {
                            if (std::gcd(u, n) != 1) continue;
                            int x1 = (u * a) % n, x2 = (u * b) % n, x3 = (u * c) % n;
                            if (x1 > x2) swap(x1, x2);
                            if (x2 > x3) swap(x2, x3);
                            if (x1 > x2) swap(x1, x2);
                            best = min(best, make_tuple(x1, x2, x3));
                        }
                        fail_orbits.insert({n, get<0>(best), get<1>(best), get<2>(best)});
                    }
                }
            }
        }
    }
    long long c3b_checked = 0, c3b_fails = 0;
    for (int n = 651; n <= 990; ++n) {
        int half = n / 2;
        bool is_even = (n % 2 == 0);
        for (int ga = 5; ga * ga <= n; ++ga) {
            if (n % ga != 0) continue;
            int a = ga;
            for (int b = 1; b < n; ++b) {
                if (b == a || (a + b) == n || (is_even && b == half)) continue;
                if (is_even && abs(a - b) == half) continue;
                int gb = std::gcd(b, n);
                if (gb < 3 || gb > ga || std::gcd(ga, gb) != 1) continue;
                for (int c = 1; c < n; ++c) {
                    if (c == a || c == b || (a + c) == n || (b + c) == n || (is_even && c == half)) continue;
                    if (is_even && (abs(a - c) == half || abs(b - c) == half)) continue;
                    int gc = std::gcd(c, n);
                    if (gc > gb || std::gcd(ga, gc) != 1 || std::gcd(gb, gc) != 1) continue;
                    c3b_checked++;
                    if (!has_hc_multiplier(n, a, b, c)) c3b_fails++;
                }
            }
        }
    }
    auto t3 = chrono::steady_clock::now();
    cout << "[CERT 3a] 7 <= n <= 650 pairwise-coprime triples: checked=" << c3a_checked
         << ", distinct Z_n^* HC-failure orbits=" << fail_orbits.size() << "\n";
    for (auto &[n, a, b, c] : fail_orbits) {
        cout << "    HC_FAIL_ORBIT: n=" << n << " S={" << a << "," << b << "," << c << "}\n";
    }
    cout << "[CERT 3b] 651 <= n <= 990 Case B1 (g_a>=5, g_b>=3): checked=" << c3b_checked
         << ", fails=" << c3b_fails
         << " [" << chrono::duration<double>(t3 - t2).count() << "s]\n";

    return (cert1_violations == 0 && min_16_24 >= 1 && min_25_62 >= 1 && fail_orbits.size() == 5 && c3b_fails == 0) ? 0 : 1;
}
