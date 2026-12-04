#include <bits/stdc++.h>
using namespace std;

int cov_w(const uint32_t out[16], const int w[16], uint32_t Q, uint32_t mask) {
    uint32_t cov = Q, t = Q;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; cov |= (out[u] & mask); }
    int s = 0;
    while (cov) { int u = __builtin_ctz(cov); cov &= cov - 1; s += w[u]; }
    return s;
}

struct FullRes {
    double p0, r0, ex;
    int good_supp, total_supp, good_all;
};

FullRes eval_sc(int n, const uint32_t out[16], const int w[16]) {
    uint32_t all = (1u << n) - 1u;
    int W = 0;
    for (int i = 0; i < n; i++) W += w[i];
    double sp0 = 0, br0 = -1, bex = -1;
    int gs = 0, ts = 0, ga = 0;
    for (int v = 0; v < n; v++) {
        uint32_t H = all & ~((1u << v) | out[v]);
        double bl = 0.0;
        if (H == 0) bl = 1.0;
        else {
            int WH = 0;
            for (int i = 0; i < n; i++) if (H & (1u << i)) WH += w[i];
            uint32_t hm = H;
            while (hm) {
                int q = __builtin_ctz(hm); hm &= hm - 1;
                int cH = cov_w(out, w, 1u << q, H);
                if (2 * cH < WH) continue;
                uint32_t oq = out[q] & H, r2 = (1u << q) | oq, t = oq;
                while (t) { int y = __builtin_ctz(t); t &= t - 1; r2 |= (out[y] & H); }
                if (r2 == H) bl = max(bl, (double)cov_w(out, w, 1u << q, all) / W);
            }
        }
        sp0 += w[v] * bl;
        bex = max(bex, bl);
        if (bl >= 0.5 - 1e-12) ga++;
        if (w[v] > 0) {
            ts++;
            br0 = max(br0, bl);
            if (bl >= 0.5 - 1e-12) gs++;
        }
    }
    return {sp0 / W, br0, bex, gs, ts, ga};
}

int main() {
    mt19937 rng(202612046);
    for (int n = 3; n <= 6; n++) {
        double min_p0 = 1.0, min_r0 = 1.0, min_ex = 1.0;
        uint32_t best_out[16] = {0}; int best_w[16] = {0}; FullRes best_r{};
        bool found_r0_fail = false;
        for (int trial = 0; trial < 200000; trial++) {
            uint32_t out[16] = {0};
            int w[16];
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    int k = rng() % 3;
                    if (k == 0 || k == 2) out[i] |= (1u << j);
                    if (k == 1 || k == 2) out[j] |= (1u << i);
                }
            for (int i = 0; i < n; i++) w[i] = (rng() % 2 == 0) ? 0 : (1 + rng() % 3);
            if (accumulate(w, w + n, 0) == 0) w[0] = 1;
            FullRes r = eval_sc(n, out, w);
            if (r.p0 < min_p0) {
                min_p0 = r.p0;
                memcpy(best_out, out, sizeof(out));
                memcpy(best_w, w, sizeof(w));
                best_r = r;
            }
            if (r.r0 < min_r0) min_r0 = r.r0;
            if (r.ex < min_ex) min_ex = r.ex;
            if (r.r0 < 0.5 - 1e-9 && !found_r0_fail) {
                found_r0_fail = true;
                cout << "[R0 FAIL AT n=" << n << "] p0=" << r.p0 << " r0=" << r.r0 << " ex=" << r.ex
                     << " good_supp=" << r.good_supp << "/" << r.total_supp << " good_all=" << r.good_all << "/" << n << "\n";
                cout << "  w=["; for (int i = 0; i < n; i++) cout << (i?",":"") << w[i];
                cout << "] arcs=[";
                bool f = true;
                for (int i = 0; i < n; i++)
                    for (int j = 0; j < n; j++)
                        if ((out[i] >> j) & 1) { if (!f) cout << ","; f = false; cout << "(" << i << "," << j << ")"; }
                cout << "]\n";
            }
        }
        cout << "n=" << n << ": min_p0=" << fixed << setprecision(6) << min_p0
             << " min_r0=" << min_r0 << " min_ex=" << min_ex << "\n";
        if (min_p0 < 0.5 - 1e-9) {
            cout << "  BEST P0 FAIL n=" << n << " p0=" << best_r.p0 << " r0=" << best_r.r0 << " ex=" << best_r.ex
                 << " good_supp=" << best_r.good_supp << "/" << best_r.total_supp << " good_all=" << best_r.good_all << "/" << n << "\n";
            cout << "  w=["; for (int i = 0; i < n; i++) cout << (i?",":"") << best_w[i];
            cout << "] arcs=[";
            bool f = true;
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if ((best_out[i] >> j) & 1) { if (!f) cout << ","; f = false; cout << "(" << i << "," << j << ")"; }
            cout << "]\n";
            break;
        }
    }
    return 0;
}
