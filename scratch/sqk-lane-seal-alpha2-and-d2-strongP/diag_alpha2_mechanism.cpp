#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    double w[20];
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
    double b2_qk;
    double b_istar;
    double all_qk;
    bool all_in_vqk;
};

Res evaluate(const Digraph& g) {
    int n = g.n;
    uint32_t full = (1u << n) - 1;
    double W = 0; for (int i = 0; i < n; i++) W += g.w[i];

    bool qk1[20] = {}, qk2[20][20] = {}, ind2[20][20] = {};
    double cov1[20] = {}, cov2[20][20] = {};
    double all_qk = 0;

    for (int i = 0; i < n; i++) {
        uint32_t c = reach1(g, 1u << i);
        for (int k = 0; k < n; k++) if ((c >> k) & 1u) cov1[i] += g.w[k];
        if (reach2(g, 1u << i) == full) { qk1[i] = true; all_qk = max(all_qk, cov1[i]); }
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (((g.out[i] | g.in[i]) >> j) & 1u) continue;
            ind2[i][j] = ind2[j][i] = true;
            uint32_t c = reach1(g, (1u << i) | (1u << j));
            double cw = 0;
            for (int k = 0; k < n; k++) if ((c >> k) & 1u) cw += g.w[k];
            cov2[i][j] = cov2[j][i] = cw;
            if (reach2(g, (1u << i) | (1u << j)) == full) {
                qk2[i][j] = qk2[j][i] = true;
                all_qk = max(all_qk, cw);
            }
        }
    }

    double phi_qk = 0;
    bool all_vqk = true;
    int vstar = 0;
    double best_psi = -1;
    for (int i = 0; i < n; i++) {
        double phi = cov1[i], psi = cov1[i];
        bool in_vqk = qk1[i];
        for (int j = 0; j < n; j++) {
            if (ind2[i][j]) psi += 0.5 * g.w[j];
            if (qk2[i][j]) { phi += 0.5 * g.w[j]; in_vqk = true; }
        }
        if (in_vqk) phi_qk = max(phi_qk, phi);
        else if (g.w[i] > 0) all_vqk = false;
        if (psi > best_psi) { best_psi = psi; vstar = i; }
    }

    uint32_t Istar = 1u << vstar;
    uint32_t Mv = 0;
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

    double b12 = 0, b2 = 0;
    for (int i = 0; i < n; i++) if (!qk1[i]) b12 = max(b12, best_qk_in_B(1u << i));
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (ind2[i][j] && !qk2[i][j]) {
                double v = best_qk_in_B((1u << i) | (1u << j));
                b12 = max(b12, v);
                b2 = max(b2, v);
            }
    double bist = best_qk_in_B(Istar);
    return {phi_qk / W, b12 / W, b2 / W, bist / W, all_qk / W, all_vqk};
}

void run_attack(const string& name, int mode, int n, mt19937_64& rng) {
    double best = 1e9;
    Digraph best_g{};
    Res best_r{};
    int evals = 0;
    auto obj = [&](const Res& r) {
        if (mode == 0) return max(r.phi_qk, r.b2_qk);
        if (mode == 1) return max(r.phi_qk, r.b_istar);
        if (mode == 2) return max(r.phi_qk, r.b12_qk);
        return r.all_qk;
    };
    for (int rep = 0; rep < 150; rep++) {
        Digraph g{}; g.n = n;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                if (rng() & 1) { g.out[i] |= (1u << j); g.in[j] |= (1u << i); }
                else { g.out[j] |= (1u << i); g.in[i] |= (1u << j); }
            }
        for (int t = 0; t < n * 2; t++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || !((g.out[u] >> v) & 1u)) continue;
            g.out[u] &= ~(1u << v); g.in[v] &= ~(1u << u);
            if (has_alpha_gt2(g)) { g.out[u] |= (1u << v); g.in[v] |= (1u << u); }
        }
        for (int i = 0; i < n; i++) g.w[i] = (double)(1 + rng() % 10);
        auto cr = evaluate(g);
        double cv = obj(cr);
        double T = 0.05;
        for (int step = 0; step < 1500; step++) {
            evals++;
            Digraph ng = g;
            if ((rng() & 1) == 0) {
                int u = rng() % n;
                int op = rng() % 4;
                if (op == 0) ng.w[u] = 0.0;
                else if (op == 1) ng.w[u] = max(0.0, ng.w[u] + ((rng() & 1) ? 1.0 : -1.0));
                else if (op == 2) ng.w[u] = (double)(rng() % 15);
                else ng.w[u] *= ((rng() & 1) ? 1.7 : 0.6);
                double W = 0; for (int i = 0; i < n; i++) W += ng.w[i];
                if (W < 1e-9) continue;
            } else {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int st = rng() % 4;
                ng.out[u] &= ~(1u << v); ng.in[v] &= ~(1u << u);
                ng.out[v] &= ~(1u << u); ng.in[u] &= ~(1u << v);
                if (st == 1 || st == 3) { ng.out[u] |= (1u << v); ng.in[v] |= (1u << u); }
                if (st == 2 || st == 3) { ng.out[v] |= (1u << u); ng.in[u] |= (1u << v); }
                if (has_alpha_gt2(ng)) continue;
            }
            auto nr = evaluate(ng);
            double nv = obj(nr);
            if (nv <= cv || exp(-(nv - cv) / T) > (double)(rng() % 1000000) / 1e6) {
                g = ng; cv = nv; cr = nr;
                if (cv < best - 1e-12) { best = cv; best_g = g; best_r = nr; }
            }
            T *= 0.998;
        }
    }
    cout << "[" << name << "] n=" << n << " evals=" << evals
         << " best=" << fixed << setprecision(6) << best
         << " (Phi_QK=" << best_r.phi_qk << " B12=" << best_r.b12_qk
         << " B2=" << best_r.b2_qk << " B(I*)=" << best_r.b_istar
         << " all_QK=" << best_r.all_qk << ")\n";
}

int main() {
    mt19937_64 rng(777171ULL);
    for (int n : {7, 8, 9}) {
        run_attack("max(Phi_QK,B2-QK)", 0, n, rng);
        run_attack("max(Phi_QK,B(I*))", 1, n, rng);
        run_attack("max(Phi_QK,B12)  ", 2, n, rng);
        run_attack("max_all_QK       ", 3, n, rng);
    }
    return 0;
}
