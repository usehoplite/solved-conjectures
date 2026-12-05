#include <bits/stdc++.h>
using namespace std;

struct Digraph { int n; uint32_t out[12], in[12]; int w[12]; };

bool has_alpha_gt2(const Digraph& g) {
    int n = g.n; uint32_t adj[12];
    for (int i = 0; i < n; i++) adj[i] = g.out[i] | g.in[i] | (1u << i);
    uint32_t full = (1u << n) - 1;
    for (int i = 0; i < n; i++) {
        uint32_t m1 = (full & ~adj[i]) >> (i + 1);
        for (int j = i + 1; m1; j++, m1 >>= 1) if (m1 & 1u)
            if ((full & ~adj[i] & ~adj[j]) >> (j + 1)) return true;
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

pair<double, double> eval_modes(const Digraph& g) {
    int n = g.n; uint32_t full = (1u << n) - 1;
    double W = 0; for (int i = 0; i < n; i++) W += g.w[i];
    bool qk1[12] = {}, qk2[12][12] = {}, ind2[12][12] = {};
    double cov1[12] = {}, cov2[12][12] = {};
    for (int i = 0; i < n; i++) {
        uint32_t c = reach1(g, 1u << i);
        for (int k = 0; k < n; k++) if ((c >> k) & 1u) cov1[i] += g.w[k];
        if (reach2(g, 1u << i) == full) qk1[i] = true;
    }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        if (((g.out[i] | g.in[i]) >> j) & 1u) continue;
        ind2[i][j] = ind2[j][i] = true;
        uint32_t c = reach1(g, (1u << i) | (1u << j));
        double cw = 0; for (int k = 0; k < n; k++) if ((c >> k) & 1u) cw += g.w[k];
        cov2[i][j] = cov2[j][i] = cw;
        if (reach2(g, (1u << i) | (1u << j)) == full) qk2[i][j] = qk2[j][i] = true;
    }
    double phi_qk = 0, best_psi = -1; int vstar = 0;
    for (int i = 0; i < n; i++) {
        double phi = cov1[i], psi = cov1[i]; bool in_v = qk1[i];
        for (int j = 0; j < n; j++) {
            if (ind2[i][j]) psi += 0.5 * g.w[j];
            if (qk2[i][j]) { phi += 0.5 * g.w[j]; in_v = true; }
        }
        if (in_v) phi_qk = max(phi_qk, phi);
        if (psi > best_psi) { best_psi = psi; vstar = i; }
    }
    uint32_t Istar = 1u << vstar, Mv = 0;
    for (int j = 0; j < n; j++) if (ind2[vstar][j]) Mv |= (1u << j);
    if (Mv) {
        int ustar = -1; double best_u = -1; int best_cnt = -1;
        for (int u = 0; u < n; u++) if ((Mv >> u) & 1u) {
            uint32_t c = reach1(g, 1u << u) & Mv;
            double cw = 0; int cnt = __builtin_popcount(c);
            for (int k = 0; k < n; k++) if ((c >> k) & 1u) cw += g.w[k];
            if (cw > best_u + 1e-12 || (fabs(cw - best_u) <= 1e-12 && cnt > best_cnt)) {
                best_u = cw; best_cnt = cnt; ustar = u;
            }
        }
        Istar |= (1u << ustar);
    }
    auto bestB = [&](uint32_t I) {
        uint32_t B = full & ~reach2(g, I);
        double best = 0;
        for (int i = 0; i < n; i++) if ((B >> i) & 1u) {
            if (qk1[i]) best = max(best, cov1[i]);
            for (int j = i + 1; j < n; j++) if ((B >> j) & 1u) if (qk2[i][j]) best = max(best, cov2[i][j]);
        }
        return best;
    };
    double b2 = 0;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++)
        if (ind2[i][j] && !qk2[i][j]) b2 = max(b2, bestB((1u << i) | (1u << j)));
    double bist = bestB(Istar);
    return {max(phi_qk, b2) / W, max(phi_qk, bist) / W};
}

int main() {
    mt19937_64 rng(777171ULL);
    int n = 7;
    for (int mode = 0; mode < 2; mode++) {
        double best = 1e9; Digraph bg{};
        for (int rep = 0; rep < 200 && best >= 0.48; rep++) {
            Digraph g{}; g.n = n;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (rng() & 1) { g.out[i] |= (1u << j); g.in[j] |= (1u << i); }
                else { g.out[j] |= (1u << i); g.in[i] |= (1u << j); }
            }
            for (int t = 0; t < 14; t++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !((g.out[u] >> v) & 1u)) continue;
                g.out[u] &= ~(1u << v); g.in[v] &= ~(1u << u);
                if (has_alpha_gt2(g)) { g.out[u] |= (1u << v); g.in[v] |= (1u << u); }
            }
            for (int i = 0; i < n; i++) g.w[i] = 1 + rng() % 10;
            auto cr = eval_modes(g);
            double cv = (mode == 0) ? cr.first : cr.second;
            double T = 0.05;
            for (int step = 0; step < 1500; step++) {
                Digraph ng = g;
                if ((rng() & 1) == 0) {
                    int u = rng() % n;
                    ng.w[u] = rng() % 12;
                    int W = 0; for (int i = 0; i < n; i++) W += ng.w[i];
                    if (W == 0) continue;
                } else {
                    int u = rng() % n, v = rng() % n; if (u == v) continue;
                    int st = rng() % 4;
                    ng.out[u] &= ~(1u << v); ng.in[v] &= ~(1u << u);
                    ng.out[v] &= ~(1u << u); ng.in[u] &= ~(1u << v);
                    if (st == 1 || st == 3) { ng.out[u] |= (1u << v); ng.in[v] |= (1u << u); }
                    if (st == 2 || st == 3) { ng.out[v] |= (1u << u); ng.in[u] |= (1u << v); }
                    if (has_alpha_gt2(ng)) continue;
                }
                auto nr = eval_modes(ng);
                double nv = (mode == 0) ? nr.first : nr.second;
                if (nv <= cv || exp(-(nv - cv) / T) > (double)(rng() % 1000000) / 1e6) {
                    g = ng; cv = nv;
                    if (cv < best) { best = cv; bg = g; }
                }
                T *= 0.998;
            }
        }
        cout << "MODE " << mode << " best=" << best << "\n  w=[";
        for (int i = 0; i < n; i++) cout << bg.w[i] << (i+1<n?",":"");
        cout << "]\n  arcs=[";
        bool first = true;
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++)
            if ((bg.out[i] >> j) & 1u) { if (!first) cout << ","; first = false; cout << "(" << i << "," << j << ")"; }
        cout << "]\n";
    }
}
