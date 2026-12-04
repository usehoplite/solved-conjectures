#include <bits/stdc++.h>
using namespace std;

inline int g_val(int r, int m) {
    if (r == 0) return 0;
    if (2 * r == m) return 0;
    return (2 * r < m) ? 1 : -1;
}

int D_val(int m, int x, int y) {
    int s = 0;
    int rx = 0, ry = 0;
    for (int u = 0; u < m; ++u) {
        s += g_val(rx, m) * g_val(ry, m);
        rx += x; if (rx >= m) rx -= m;
        ry += y; if (ry >= m) ry -= m;
    }
    return s;
}

int main() {
    double global_min = 1e9;
    struct Rec { double ratio; int m, x, y, D, gx, gy; };
    vector<Rec> bad;

    for (int m = 3; m <= 250; ++m) {
        for (int x = 1; x < m; ++x) {
            if (2 * x == m) continue;
            int gx = std::gcd(x, m);
            if (2 * x > m) continue;
            for (int y = 1; y < m; ++y) {
                if (2 * y == m || (x + y) % m == 0) continue;
                if (std::gcd(gx, y) != 1) continue;
                int D = D_val(m, x, y);
                double r = (double)D / m;
                if (r < -0.333333333333 - 1e-12) {
                    bad.push_back({r, m, x, y, D, gx, std::gcd(y, m)});
                }
                if (r < global_min) {
                    global_min = r;
                }
            }
        }
    }
    sort(bad.begin(), bad.end(), [](const Rec& a, const Rec& b) {
        if (fabs(a.ratio - b.ratio) > 1e-12) return a.ratio < b.ratio;
        return a.m < b.m;
    });
    cout << "Global min D_m(x,y)/m for m<=250: " << fixed << setprecision(6) << global_min << "\n";
    cout << "Count with D_m(x,y)/m < -1/3: " << bad.size() << "\n";
    for (size_t i = 0; i < min<size_t>(bad.size(), 30); ++i) {
        auto &r = bad[i];
        cout << "  m=" << r.m << " x=" << r.x << "(g=" << r.gx << ") y=" << r.y << "(g=" << r.gy
             << ") D=" << r.D << " D/m=" << r.ratio
             << " (3x+y)%m=" << (3*r.x+r.y)%r.m << " (x+3y)%m=" << (r.x+3*r.y)%r.m << "\n";
    }

    int non_minus3 = 0;
    for (auto &r : bad) {
        if ((3 * r.x + r.y) % r.m != 0 && (r.x + 3 * r.y) % r.m != 0) {
            non_minus3++;
            if (non_minus3 <= 20) {
                cout << "  NON-(-3): m=" << r.m << " x=" << r.x << " y=" << r.y
                     << " D=" << r.D << " D/m=" << r.ratio << "\n";
            }
        }
    }
    cout << "Total NON-(-3) with D/m < -1/3: " << non_minus3 << "\n";

    double min_minus3 = 1e9;
    int min_m = -1;
    for (int m = 4; m <= 250; ++m) {
        int x = 1, y = m - 3;
        if (y <= 0 || 2 * y == m || x + y == m) continue;
        int D = D_val(m, x, y);
        double r = (double)D / m;
        if (r < min_minus3) { min_minus3 = r; min_m = m; }
    }
    cout << "Min D_m(1, -3)/m for m<=250: " << min_minus3 << " at m=" << min_m << "\n";
    return 0;
}
