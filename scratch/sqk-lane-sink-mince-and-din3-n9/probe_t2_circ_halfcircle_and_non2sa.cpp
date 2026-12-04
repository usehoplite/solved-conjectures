#include <bits/stdc++.h>
using namespace std;

int main() {
    cout << "=== 1. Half-Circle Multiplier Test on ALL 3-reg oriented SC circulants (n=7..45) ===\n";
    int total_fail = 0;
    for (int n = 7; n <= 45; ++n) {
        int half = (n - 1) / 2;
        int total = 0, fail = 0;
        vector<tuple<int,int,int>> fails;
        for (int a = 1; a < n; ++a) {
            if (2*a == n) continue;
            for (int b = a + 1; b < n; ++b) {
                if (2*b == n || a + b == n) continue;
                for (int c = b + 1; c < n; ++c) {
                    if (2*c == n || a + c == n || b + c == n) continue;
                    if (__gcd(__gcd(a, b), __gcd(c, n)) != 1) continue;
                    total++;
                    bool ok = false;
                    for (int u = 1; u < n; ++u) {
                        int ua = (u * a) % n;
                        int ub = (u * b) % n;
                        int uc = (u * c) % n;
                        if (ua >= 1 && ua <= half && ub >= 1 && ub <= half && uc >= 1 && uc <= half) {
                            ok = true; break;
                        }
                    }
                    if (!ok) {
                        fail++;
                        total_fail++;
                        if (fails.size() < 4) fails.push_back({a, b, c});
                    }
                }
            }
        }
        if (fail > 0 || n <= 16) {
            cout << "  n=" << n << ": total=" << total << ", fail_halfcircle=" << fail;
            if (!fails.empty()) {
                cout << " ex:";
                for (auto [a,b,c] : fails) cout << " {" << a << "," << b << "," << c << "}";
            }
            cout << "\n";
        }
    }
    cout << "Total half-circle failures across n=7..45: " << total_fail << "\n";
    return 0;
}
