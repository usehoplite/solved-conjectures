#include <bits/stdc++.h>
using namespace std;

inline bool has_hc_multiplier(int n, int a, int b, int c) {
    int half = n / 2;
    // Fast check: try u = 1..n-1; most succeed at u = 1, 2, 3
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

inline int g_val(int r, int m) {
    if (r == 0 || 2 * r == m) return 0;
    return (2 * r < m) ? 1 : -1;
}

int D_val(int m, int x, int y) {
    int s = 0, rx = 0, ry = 0;
    for (int u = 0; u < m; ++u) {
        s += g_val(rx, m) * g_val(ry, m);
        rx += x; if (rx >= m) rx -= m;
        ry += y; if (ry >= m) ry -= m;
    }
    return s;
}

int main() {
    // Part 1: Verify exact lower bound of D_m(x, y) / m for all 3 <= m <= 950 (covers m > 900 threshold for -1/3)
    // and check worst non-(-3) value for m <= 600.
    // By Z_m^* scaling, WLOG x = d | m (with d <= m/3 since 2x != 0 mod m), and gcd(d, y) = 1.
    double worst_all = 1e9;
    double worst_non3 = 1e9;
    tuple<int,int,int,int> w_all_rec, w_non3_rec;
    long long pairs_checked = 0;
    for (int m = 3; m <= 950; ++m) {
        for (int d = 1; 3 * d <= m; ++d) {
            if (m % d != 0) continue;
            int x = d;
            for (int y = 1; y < m; ++y) {
                if (2 * y == m || (x + y) % m == 0) continue;
                if (std::gcd(d, y) != 1) continue;
                pairs_checked++;
                int D = D_val(m, x, y);
                double r = (double)D / m;
                if (r < worst_all) { worst_all = r; w_all_rec = {m, x, y, D}; }
                bool is3 = ((3 * x + y) % m == 0) || ((x + 3 * y) % m == 0);
                if (!is3 && r < worst_non3) { worst_non3 = r; w_non3_rec = {m, x, y, D}; }
            }
        }
    }
    cout << "[Part 1] Checked " << pairs_checked << " canonical pairs for 3 <= m <= 950\n";
    cout << "  Worst all D_m(x,y)/m = " << fixed << setprecision(6) << worst_all
         << " at m=" << get<0>(w_all_rec) << " x=" << get<1>(w_all_rec)
         << " y=" << get<2>(w_all_rec) << " D=" << get<3>(w_all_rec) << "\n";
    cout << "  Worst non-(-3) D_m(x,y)/m = " << fixed << setprecision(6) << worst_non3
         << " at m=" << get<0>(w_non3_rec) << " x=" << get<1>(w_non3_rec)
         << " y=" << get<2>(w_non3_rec) << " D=" << get<3>(w_non3_rec) << "\n";

    // Part 2: Exhaustive check of ALL pairwise-coprime 3-reg oriented circulants for 7 <= n <= 650
    // (Wait: for n >= 650, check what threshold Case A + Case B actually gives!)
    // Let's check ALL 7 <= n <= 650 with WLOG a = g_a | n, g_a >= g_b >= g_c, gcd(a,b,n)=gcd(a,c,n)=gcd(b,c,n)=1,
    // and no pair differing by n/2.
    // Even better: check ALL 7 <= n <= 1000! Let's time 7..650 first.
    vector<tuple<int,int,int,int>> fails;
    long long triples_checked = 0;
    for (int n = 7; n <= 650; ++n) {
        int half = n / 2;
        bool is_even = (n % 2 == 0);
        for (int ga = 1; 3 * ga <= n; ++ga) {
            if (n % ga != 0) continue;
            // If ga > sqrt(n) and ga >= 53, Case A already proves it!
            // Still check it for n <= 650 for 100% redundancy!
            int a = ga;
            for (int b = 1; b < n; ++b) {
                if (b == a || (a + b) == n || (is_even && b == half)) continue;
                if (is_even && abs(a - b) == half) continue;
                int gb = std::gcd(b, n);
                if (gb > ga) continue; // WLOG ga >= gb >= gc
                if (std::gcd(ga, gb) != 1) continue; // Pairwise-Coprime Reduction
                for (int c = b + 1; c < n; ++c) {
                    if (c == a || (a + c) == n || (b + c) == n || (is_even && c == half)) continue;
                    if (is_even && (abs(a - c) == half || abs(b - c) == half)) continue;
                    int gc = std::gcd(c, n);
                    if (gc > ga) continue;
                    if (std::gcd(ga, gc) != 1 || std::gcd(gb, gc) != 1) continue;
                    triples_checked++;
                    if (!has_hc_multiplier(n, a, b, c)) {
                        fails.push_back({n, a, b, c});
                    }
                }
            }
        }
    }
    cout << "[Part 2] Checked " << triples_checked << " canonical pairwise-coprime triples for 7 <= n <= 650\n";
    cout << "  Total HC failures in 7 <= n <= 650: " << fails.size() << "\n";
    for (auto &[n, a, b, c] : fails) {
        cout << "    FAIL: n=" << n << " S={" << a << "," << b << "," << c << "}\n";
    }
    return 0;
}
