#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    int w[20];
};

bool has_alpha_gt2(const Digraph& g) {
    int n = g.n;
    uint32_t adj[20];
    for (int i = 0; i < n; i++) adj[i] = g.out[i] | g.in[i] | (1u << i);
    uint32_t full = (1u << n) - 1;
    for (int i = 0; i < n; i++) {
        uint32_t m1 = (full & ~adj[i]) >> (i + 1);
        for (int j = i + 1; m1; j++, m1 >>= 1) if (m1 & 1u) {
            if ((full & ~adj[i] & ~adj[j]) >> (j + 1)) return true;
        }
    }
    return false;
}

uint32_t reach1(const Digraph& g, uint32_t S) {
    uint32_t r1 = S;
    for (int u = 0; u < g.n; u++) if ((S >> u) & 1u) r1 |= g.out[u];
    return r1;
}

uint32_t reach2(const Digraph& g, uint32_t S) {
    uint32_t r1 = reach1(g, S), r2 = r1;
    for (int u = 0; u < g.n; u++) if ((r1 >> u) & 1u) r2 |= g.out[u];
    return r2;
}

struct Res {
    double phi_qk;
    double b12_qk;
    double all_qk;
    int s_in_vqk;
};

Res eval(const Digraph& g, int k) {
    int n = g.n;
    uint32_t full = (1u << n) - 1;
    double W = 0; for (int i = 0; i < n; i++) W += g.w[i];

    bool qk1[20] = {}, qk2[20][20] = {}, ind2[20][20] = {};
    double cov1[20] = {}, cov2[20][20] = {};
    double all_qk = 0;

    for (int i = 0; i < n; i++) {
        uint32_t c = reach1(g, 1u << i);
        for (int t = 0; t < n; t++) if ((c >> t) & 1u) cov1[i] += g.w[t];
        if (reach2(g, 1u << i) == full) { qk1[i] = true; all_qk = max(all_qk, cov1[i]); }
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (((g.out[i] | g.in[i]) >> j) & 1u) continue;
            ind2[i][j] = ind2[j][i] = true;
            uint32_t c = reach1(g, (1u << i) | (1u << j));
            double cw = 0;
            for (int t = 0; t < n; t++) if ((c >> t) & 1u) cw += g.w[t];
            cov2[i][j] = cov2[j][i] = cw;
            if (reach2(g, (1u << i) | (1u << j)) == full) {
                qk2[i][j] = qk2[j][i] = true;
                all_qk = max(all_qk, cw);
            }
        }
    }

    double phi_qk = 0;
    int s_in_vqk = 0;
    for (int i = 0; i < n; i++) {
        double phi = cov1[i];
        bool in_vqk = qk1[i];
        for (int j = 0; j < n; j++) {
            if (qk2[i][j]) { phi += 0.5 * g.w[j]; in_vqk = true; }
        }
        if (in_vqk) {
            phi_qk = max(phi_qk, phi);
            if (i < k) s_in_vqk++;
        }
    }

    auto best_qk_in_B = [&](uint32_t I) {
        uint32_t B = full & ~reach2(g, I);
        if (!B) return 0.0;
        double best = 0;
        for (int i = 0; i < n; i++) if ((B >> i) & 1u) {
            if (qk1[i]) best = max(best, cov1[i]);
            for (int j = i + 1; j < n; j++) if ((B >> j) & 1u) {
                if (qk2[i][j]) best = max(best, cov2[i][j]);
            }
        }
        return best;
    };

    double b12 = 0;
    for (int i = 0; i < n; i++) if (!qk1[i]) b12 = max(b12, best_qk_in_B(1u << i));
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (ind2[i][j] && !qk2[i][j]) b12 = max(b12, best_qk_in_B((1u << i) | (1u << j)));

    return {phi_qk / W, b12 / W, all_qk / W, s_in_vqk};
}

int main() {
    mt19937_64 rng(2026171ULL);
    for (int k : {3, 5}) {
        for (int n : {8, 9, 10, 11, 12}) {
            if (n <= k + 3) continue;
            double best = 1e9;
            Digraph best_g{};
            Res best_r{};
            int evals = 0;
            for (int rep = 0; rep < 300; rep++) {
                Digraph g{}; g.n = n;
                for (int i = 0; i < n; i++) g.w[i] = (i < k) ? 1 : 0;
                // Start with tournament (0..k-1 is regular tournament)
                for (int i = 0; i < k; i++)
                    for (int d = 1; d <= k / 2; d++) {
                        int j = (i + d) % k;
                        g.out[i] |= (1u << j); g.in[j] |= (1u << i);
                    }
                for (int i = 0; i < n; i++)
                    for (int j = max(i + 1, k); j < n; j++) {
                        if (rng() & 1) { g.out[i] |= (1u << j); g.in[j] |= (1u << i); }
                        else { g.out[j] |= (1u << i); g.in[i] |= (1u << j); }
                    }
                for (int t = 0; t < n * 2; t++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || !((g.out[u] >> v) & 1u)) continue;
                    g.out[u] &= ~(1u << v); g.in[v] &= ~(1u << u);
                    if (has_alpha_gt2(g)) { g.out[u] |= (1u << v); g.in[v] |= (1u << u); }
                }
                auto cr = eval(g, k);
                double cv = max(cr.phi_qk, cr.b12_qk) + 0.05 * cr.s_in_vqk;
                double T = 0.06;
                for (int step = 0; step < 1500; step++) {
                    evals++;
                    Digraph ng = g;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int st = rng() % 4;
                    ng.out[u] &= ~(1u << v); ng.in[v] &= ~(1u << u);
                    ng.out[v] &= ~(1u << u); ng.in[u] &= ~(1u << v);
                    if (st == 1 || st == 3) { ng.out[u] |= (1u << v); ng.in[v] |= (1u << u); }
                    if (st == 2 || st == 3) { ng.out[v] |= (1u << u); ng.in[u] |= (1u << v); }
                    if (has_alpha_gt2(ng)) continue;
                    auto nr = eval(ng, k);
                    double raw = max(nr.phi_qk, nr.b12_qk);
                    double nv = raw + 0.05 * nr.s_in_vqk;
                    if (nv <= cv || exp(-(nv - cv) / T) > (double)(rng() % 1000000) / 1e6) {
                        g = ng; cv = nv; cr = nr;
                        if (raw < best - 1e-12) { best = raw; best_g = g; best_r = nr; }
                    }
                    T *= 0.998;
                }
                if (best < 0.5 - 1e-9) break;
            }
            cout << "k=" << k << " n=" << n << " evals=" << evals
                 << " best max(Phi_QK,B12)/W=" << fixed << setprecision(6) << best
                 << " (Phi_QK=" << best_r.phi_qk << " B12=" << best_r.b12_qk
                 << " all_QK=" << best_r.all_qk << " S_in_VQK=" << best_r.s_in_vqk << ")\n";
            if (best < 0.5 - 1e-9) {
                cout << "  BREAK FOUND! arcs: ";
                for (int i = 0; i < n; i++) for (int j = 0; j < n; j++)
                    if ((best_g.out[i] >> j) & 1u) cout << "(" << i << "," << j << ") ";
                cout << "\n";
            }
        }
    }
    return 0;
}
