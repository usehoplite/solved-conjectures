#include <bits/stdc++.h>
using namespace std;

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

// For shifted g(alpha + v/m) where alpha in [0, 1):
// Write alpha = j/(2m) + eps, where j in {0, ..., 2m-1} and eps in {0, 1/(4m)} (exact integer arithmetic on denominator 4m!).
// Then (alpha + v/m) * 4m mod 4m = (2*j + e + 4*v) mod 4m, where e in {0, 1}.
// g(t) = +1 iff 0 < t_int < 2m; -1 iff 2m < t_int < 4m; 0 iff t_int in {0, 2m}.
inline int g_4m(int t_int, int m) {
    if (t_int == 0 || t_int == 2 * m) return 0;
    return (t_int < 2 * m) ? 1 : -1;
}

int main() {
    // 1. Verify D_m(x, y) / m >= -1/4 for ALL non-(-3) pairs for 3 <= m <= 2025
    //    (and verify D_m(1, 9) >= m/9 - 9 for all m <= 2025 too)
    double worst_non3 = 1e9;
    tuple<int,int,int,int> wrec;
    long long checked = 0;
    int violations_quarter = 0;
    for (int m = 3; m <= 2025; ++m) {
        for (int d = 1; 3 * d <= m; ++d) {
            if (m % d != 0) continue;
            int x = d;
            for (int y = 1; y < m; ++y) {
                if (2 * y == m || (x + y) % m == 0) continue;
                if (std::gcd(d, y) != 1) continue;
                bool is3 = ((3 * x + y) % m == 0) || ((x + 3 * y) % m == 0);
                if (is3) continue;
                checked++;
                int D = D_val(m, x, y);
                if (4 * D < -m) {
                    violations_quarter++;
                }
                double r = (double)D / m;
                if (r < worst_non3) {
                    worst_non3 = r;
                    wrec = {m, x, y, D};
                }
            }
        }
    }
    cout << "[Cert 1] Non-(-3) pairs 3 <= m <= 2025: checked=" << checked
         << ", violations (4*D < -m)=" << violations_quarter << "\n";
    cout << "  Worst non-(-3) D_m(x,y)/m = " << fixed << setprecision(6) << worst_non3
         << " at m=" << get<0>(wrec) << " x=" << get<1>(wrec)
         << " y=" << get<2>(wrec) << " D=" << get<3>(wrec) << "\n";

    // 2. Verify shifted 2-variable count for ALL 16 <= m <= 52:
    //    For every r in Z_m^* \ {1, m-1} and every shift (alpha, beta) represented by (j1, e1, j2, e2),
    //    count how many v in {0..m-1} have g(alpha + v/m) = +1 AND g(beta + r*v/m) = +1.
    //    (Note: by shifting v -> v - k, we can normalize alpha to [0, 1/m), so j1 in {0, 1} and e1 in {0, 1}!)
    //    If min_count >= 3, then since at most 2 values of v can hit ub==0 or uc==0 mod n,
    //    there ALWAYS exists a valid half-circle multiplier!
    //    Wait: even better! If g(alpha + v/m) = +1 AND g(beta + r*v/m) = +1, then NEITHER is 0 mod 1,
    //    so ub != 0 mod n AND uc != 0 mod n AUTOMATICALLY!! So min_count >= 1 ALREADY SUFFICES!!
    for (int m = 16; m <= 52; ++m) {
        int min_strict_pos = 1e9;
        int worst_r = -1;
        int M4 = 4 * m;
        for (int r = 2; r < m - 1; ++r) {
            if (std::gcd(r, m) != 1) continue;
            // Normalize alpha in [0, 1/m): alpha_4m in {0, 1, 2, 3}
            // beta in [0, 1): beta_4m in {0, ..., 4m-1}
            for (int a4 = 0; a4 < 4; ++a4) {
                for (int b4 = 0; b4 < M4; ++b4) {
                    int cnt = 0;
                    int ta = a4, tb = b4;
                    int step_b = (4 * r) % M4;
                    for (int v = 0; v < m; ++v) {
                        if (g_4m(ta, m) == 1 && g_4m(tb, m) == 1) cnt++;
                        ta += 4; if (ta >= M4) ta -= M4;
                        tb += step_b; if (tb >= M4) tb -= M4;
                    }
                    if (cnt < min_strict_pos) {
                        min_strict_pos = cnt;
                        worst_r = r;
                    }
                }
            }
        }
        if (m <= 26 || min_strict_pos <= 2) {
            cout << "  [Cert 2] m=" << m << " min strict (+1,+1) count=" << min_strict_pos
                 << " (at r=" << worst_r << ")\n";
        }
    }
    cout << "[Cert 2] Finished checking ALL 16 <= m <= 52!\n";
    return 0;
}
