#include <bits/stdc++.h>
using namespace std;

// Search for abstract K_2+K_1 Farkas witnesses (P, w) on n=6..10 where:
// - 0 is non-adjacent to 1 and 2; 1 -> 2; all other pairs adjacent (tournament minus (0,1),(0,2))
// - Every singleton has w(N^+[v]) < W/2
// - Check m1 = min_{clique N0 <= X1} max_{x in N0 U {none}} w((X1 \ N0) U N^+[x])
//   and m2 = min_{clique N0 <= X2} max_{x in N0 U {none}} w((X2 \ N0) U N^+[x])
//   where X1 = N^+[0] U N^+[1], X2 = N^+[0] U N^+[2].

int n;
uint32_t outm[12];

double best_singleton_ratio(const vector<double>& w) {
    double W = 0; for (double x : w) W += x;
    double mx = 0;
    for (int u = 0; u < n; u++) {
        double s = w[u];
        uint32_t m = outm[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; s += w[v]; }
        if (s > mx) mx = s;
    }
    return mx / W;
}

int worst_z(const vector<int>& wi, uint32_t X) {
    int W = 0; for (int x : wi) W += x;
    vector<int> xv;
    for (int i = 0; i < n; i++) if ((X >> i) & 1) xv.push_back(i);
    int best_min = W + 1;
    // In tournament minus (0,1),(0,2), a subset C of X is a clique iff NOT (0 in C && (1 in C || 2 in C))
    int k = (int)xv.size();
    for (int mask = 0; mask < (1 << k); mask++) {
        uint32_t C = 0;
        for (int i = 0; i < k; i++) if ((mask >> i) & 1) C |= (1u << xv[i]);
        if ((C & 1u) && (C & 6u)) continue; // not a clique
        uint32_t cov0 = X & ~C;
        int val = 0;
        for (int i = 0; i < n; i++) if ((cov0 >> i) & 1) val += wi[i];
        uint32_t tmp = C;
        while (tmp) {
            int x = __builtin_ctz(tmp); tmp &= tmp - 1;
            uint32_t c = cov0 | (1u << x) | outm[x];
            int vx = 0;
            for (int i = 0; i < n; i++) if ((c >> i) & 1) vx += wi[i];
            if (vx > val) val = vx;
        }
        if (val < best_min) best_min = val;
    }
    return best_min;
}

int main() {
    mt19937 rng(19931);
    int total_wit = 0, one_fail = 0, both_fail = 0;
    double min_m1 = 1.0, min_m2 = 1.0, min_max = 1.0;
    for (n = 6; n <= 10; n++) {
        int n_wit = 0;
        for (int trial = 0; trial < 20000; trial++) {
            memset(outm, 0, sizeof(outm));
            outm[1] |= (1u << 2);
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    if (i == 0 && (j == 1 || j == 2)) continue;
                    if (i == 1 && j == 2) continue;
                    if (rng() & 1) outm[i] |= (1u << j);
                    else outm[j] |= (1u << i);
                }
            }
            vector<double> w(n, 1.0);
            w[0] = 3.0; w[1] = 2.0; w[2] = 2.0;
            bool ok = false;
            for (int step = 0; step < 60; step++) {
                double W = 0; for (double x : w) W += x;
                int bu = 0; double bval = -1;
                for (int u = 0; u < n; u++) {
                    double s = w[u];
                    uint32_t m = outm[u];
                    while (m) { int v = __builtin_ctz(m); m &= m - 1; s += w[v]; }
                    if (s > bval) { bval = s; bu = u; }
                }
                if (bval < 0.499 * W) { ok = true; break; }
                uint32_t cov = (1u << bu) | outm[bu];
                for (int v = 0; v < n; v++) if (!((cov >> v) & 1)) w[v] *= 1.25;
            }
            if (!ok) continue;
            double mxw = *max_element(w.begin(), w.end());
            vector<int> wi(n);
            int W = 0;
            for (int i = 0; i < n; i++) { wi[i] = max(1, (int)round(w[i] * 500.0 / mxw)); W += wi[i]; }
            bool strict = true;
            for (int u = 0; u < n; u++) {
                uint32_t cov = (1u << u) | outm[u];
                int s = 0;
                for (int v = 0; v < n; v++) if ((cov >> v) & 1) s += wi[v];
                if (2 * s >= W) { strict = false; break; }
            }
            if (!strict) continue;
            total_wit++; n_wit++;
            uint32_t X1 = 3u | outm[0] | outm[1];
            uint32_t X2 = 5u | outm[0] | outm[2];
            int m1 = worst_z(wi, X1);
            int m2 = worst_z(wi, X2);
            double r1 = (double)m1 / W, r2 = (double)m2 / W;
            if (r1 < min_m1) min_m1 = r1;
            if (r2 < min_m2) min_m2 = r2;
            if (max(r1, r2) < min_max) min_max = max(r1, r2);
            if (2 * m1 < W || 2 * m2 < W) {
                one_fail++;
                if (one_fail <= 3) cout << "  [ONE FAIL] n=" << n << " m1=" << m1 << "/" << W << " m2=" << m2 << "/" << W << "\n";
            }
            if (2 * m1 < W && 2 * m2 < W) {
                both_fail++;
                if (both_fail <= 3) cout << "  [BOTH FAIL] n=" << n << " m1=" << m1 << "/" << W << " m2=" << m2 << "/" << W << "\n";
            }
        }
        cout << "n=" << n << ": abstract K_2+K_1 witnesses found = " << n_wit << "\n";
    }
    cout << "TOTAL witnesses=" << total_wit << " one_fail=" << one_fail << " both_fail=" << both_fail << "\n";
    cout << "min_m1=" << min_m1 << " min_m2=" << min_m2 << " min_max(m1,m2)=" << min_max << "\n";
    return 0;
}
