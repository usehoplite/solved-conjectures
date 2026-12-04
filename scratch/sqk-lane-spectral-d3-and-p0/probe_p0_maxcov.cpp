#include <bits/stdc++.h>
using namespace std;

int cov_w(const uint32_t out[16], const int w[16], uint32_t Q, uint32_t mask) {
    uint32_t cov = Q, t = Q;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; cov |= (out[u] & mask); }
    int s = 0;
    while (cov) { int u = __builtin_ctz(cov); cov &= cov - 1; s += w[u]; }
    return s;
}

// Compute P0_maxcovH (worst-case tiebreak among lex max (w(N^+_H[x]), |N^+_H[x]|))
// and also P0_best (best over all >=1/2-kings of H_v)
pair<double, double> eval_semicomplete(int n, const uint32_t out[16], const int w[16]) {
    uint32_t all = (1u << n) - 1u;
    int W = 0;
    for (int i = 0; i < n; i++) W += w[i];
    if (W == 0) return {1.0, 1.0};
    double s_mc = 0.0, s_best = 0.0;
    for (int v = 0; v < n; v++) {
        if (w[v] == 0) continue;
        uint32_t H = all & ~((1u << v) | out[v]);
        if (H == 0) { s_mc += w[v]; s_best += w[v]; continue; }
        int WH = 0;
        for (int i = 0; i < n; i++) if (H & (1u << i)) WH += w[i];
        int best_cH = -1, best_dH = -1;
        double lift_mc = 1.0, lift_best = 0.0;
        uint32_t hm = H;
        while (hm) {
            int q = __builtin_ctz(hm); hm &= hm - 1;
            int cH = cov_w(out, w, 1u << q, H);
            int dH = __builtin_popcount(out[q] & H);
            double cD = (double)cov_w(out, w, 1u << q, all) / W;
            if (cH > best_cH || (cH == best_cH && dH > best_dH)) {
                best_cH = cH; best_dH = dH; lift_mc = cD;
            } else if (cH == best_cH && dH == best_dH) {
                lift_mc = min(lift_mc, cD);
            }
            if (2 * cH >= WH) {
                // Check king of H
                uint32_t oq = out[q] & H;
                uint32_t r2 = (1u << q) | oq, t = oq;
                while (t) { int y = __builtin_ctz(t); t &= t - 1; r2 |= (out[y] & H); }
                if (r2 == H) lift_best = max(lift_best, cD);
            }
        }
        s_mc += w[v] * lift_mc;
        s_best += w[v] * lift_best;
    }
    return {s_mc / W, s_best / W};
}

int main() {
    mt19937 rng(202612045);
    double best_mc = 1.0, best_p0 = 1.0;
    int best_n = 0;
    uint32_t best_out[16] = {0};
    int best_w[16] = {0};
    long long evals = 0;

    for (int digons = 0; digons < 2; digons++) {
        for (int n : {6, 7, 8, 9, 10, 12, 14}) {
            for (int r = 0; r < 25; r++) {
                uint32_t out[16] = {0};
                int w[16];
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++) {
                        int k = digons ? (rng() % 3) : (rng() % 2);
                        if (k == 0 || k == 2) out[i] |= (1u << j);
                        if (k == 1 || k == 2) out[j] |= (1u << i);
                    }
                for (int i = 0; i < n; i++) w[i] = 1 + rng() % 20;
                auto cur = eval_semicomplete(n, out, w);
                for (int step = 0; step < 600; step++) {
                    uint32_t nout[16]; memcpy(nout, out, sizeof(out));
                    int nw[16]; memcpy(nw, w, sizeof(w));
                    if (rng() & 1) {
                        int u = rng() % n, v = rng() % n; if (u == v) continue;
                        if (!digons) {
                            nout[u] ^= (1u << v); nout[v] ^= (1u << u);
                        } else {
                            int k = rng() % 3;
                            nout[u] &= ~(1u<<v); nout[v] &= ~(1u<<u);
                            if (k == 0 || k == 2) nout[u] |= (1u<<v);
                            if (k == 1 || k == 2) nout[v] |= (1u<<u);
                        }
                    } else {
                        int u = rng() % n;
                        nw[u] = max(0, nw[u] + (int)(rng() % 9) - 4);
                        if (accumulate(nw, nw + n, 0) == 0) nw[u] = 1;
                    }
                    auto nxt = eval_semicomplete(n, nout, nw);
                    evals++;
                    if (nxt.first < best_mc) {
                        best_mc = nxt.first; best_n = n;
                        memcpy(best_out, nout, sizeof(best_out));
                        memcpy(best_w, nw, sizeof(best_w));
                        if (best_mc < 0.54) {
                            cout << "[NEW MIN P0_maxcovH] digons=" << digons << " n=" << n
                                 << " mc=" << fixed << setprecision(6) << nxt.first
                                 << " best=" << nxt.second << "\n";
                        }
                    }
                    best_p0 = min(best_p0, nxt.second);
                    double temp = 0.025 * (1.0 - (double)step / 600.0) + 0.001;
                    if (nxt.first <= cur.first || exp((cur.first - nxt.first) / temp) > (double)(rng() % 10000) / 10000.0) {
                        memcpy(out, nout, sizeof(out)); memcpy(w, nw, sizeof(w)); cur = nxt;
                    }
                }
            }
        }
    }
    cout << "\n=== SEMICOMPLETE P0_maxcovH SA SUMMARY (evals=" << evals << ") ===\n";
    cout << "Global min P0_maxcovH = " << fixed << setprecision(6) << best_mc << "\n";
    cout << "Global min P0_best    = " << best_p0 << "\n";
    cout << "Tightest instance n=" << best_n << " w=[";
    for (int i = 0; i < best_n; i++) cout << (i?",":"") << best_w[i];
    cout << "]\n";
    return 0;
}
