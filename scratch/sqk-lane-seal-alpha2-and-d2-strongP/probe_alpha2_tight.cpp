#include <bits/stdc++.h>
using namespace std;

// Exact small-n alpha(D)<=2 analyzer + SA to find tight witnesses for max(Phi_QK, B-QK) / W
// and test structural lemmas on alpha(D) <= 2 digraphs.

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
    for (int i = 0; i < n; i++) {
        uint32_t m1 = ((1u << n) - 1) & ~adj[i];
        m1 >>= (i + 1);
        for (int j = i + 1; m1; j++, m1 >>= 1) {
            if (m1 & 1u) {
                uint32_t m2 = (((1u << n) - 1) & ~adj[i] & ~adj[j]) >> (j + 1);
                if (m2) return true;
            }
        }
    }
    return false;
}

bool is_sc(const Digraph& g) {
    int n = g.n;
    uint32_t full = (1u << n) - 1;
    for (int s = 0; s < n; s++) {
        uint32_t vis = 1u << s, q = 1u << s;
        while (q) {
            uint32_t nxt = 0;
            for (int u = 0; u < n; u++) if ((q >> u) & 1u) nxt |= g.out[u];
            nxt &= ~vis;
            vis |= nxt;
            q = nxt;
        }
        if (vis != full) return false;
    }
    return true;
}

uint32_t reach2_mask(const Digraph& g, uint32_t S) {
    uint32_t r1 = S;
    for (int u = 0; u < g.n; u++) if ((S >> u) & 1u) r1 |= g.out[u];
    uint32_t r2 = r1;
    for (int u = 0; u < g.n; u++) if ((r1 >> u) & 1u) r2 |= g.out[u];
    return r2;
}

uint32_t reach1_mask(const Digraph& g, uint32_t S) {
    uint32_t r1 = S;
    for (int u = 0; u < g.n; u++) if ((S >> u) & 1u) r1 |= g.out[u];
    return r1;
}

struct EvalRes {
    double max_phi_qk;
    double max_bqk_all;   // max w(N+[Q]) over QKs Q of D contained in B(I) for some non-QK IS I
    double max_qk;        // max w(N+[Q]) over all QKs Q of D
    double max_phi_all;   // max Phi_QK(v) over all v (even not in V_QK)
    int num_qks;
    int num_nonqk_pairs;
};

EvalRes eval_graph(const Digraph& g) {
    int n = g.n;
    uint32_t full = (1u << n) - 1;
    double W = 0;
    for (int i = 0; i < n; i++) W += g.w[i];

    bool is_qk1[20] = {};
    bool is_qk2[20][20] = {};
    bool is_ind2[20][20] = {};
    int num_qks = 0;
    int num_nonqk = 0;
    double max_qk = 0;

    for (int i = 0; i < n; i++) {
        if (reach2_mask(g, 1u << i) == full) {
            is_qk1[i] = true;
            num_qks++;
            uint32_t c = reach1_mask(g, 1u << i);
            double cw = 0;
            for (int k = 0; k < n; k++) if ((c >> k) & 1u) cw += g.w[k];
            max_qk = max(max_qk, cw);
        }
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (((g.out[i] | g.in[i]) >> j) & 1u) continue;
            is_ind2[i][j] = is_ind2[j][i] = true;
            if (reach2_mask(g, (1u << i) | (1u << j)) == full) {
                is_qk2[i][j] = is_qk2[j][i] = true;
                num_qks++;
                uint32_t c = reach1_mask(g, (1u << i) | (1u << j));
                double cw = 0;
                for (int k = 0; k < n; k++) if ((c >> k) & 1u) cw += g.w[k];
                max_qk = max(max_qk, cw);
            } else {
                num_nonqk++;
            }
        }
    }

    double max_phi_qk = 0, max_phi_all = 0;
    for (int i = 0; i < n; i++) {
        uint32_t c = reach1_mask(g, 1u << i);
        double phi = 0;
        for (int k = 0; k < n; k++) if ((c >> k) & 1u) phi += g.w[k];
        bool in_vqk = is_qk1[i];
        for (int j = 0; j < n; j++) {
            if (is_qk2[i][j]) {
                phi += 0.5 * g.w[j];
                in_vqk = true;
            }
        }
        max_phi_all = max(max_phi_all, phi);
        if (in_vqk) max_phi_qk = max(max_phi_qk, phi);
    }

    double max_bqk = 0;
    auto check_B = [&](uint32_t I) {
        uint32_t B = full & ~reach2_mask(g, I);
        if (!B) return;
        for (int i = 0; i < n; i++) {
            if (!((B >> i) & 1u)) continue;
            if (is_qk1[i]) {
                uint32_t c = reach1_mask(g, 1u << i);
                double cw = 0;
                for (int k = 0; k < n; k++) if ((c >> k) & 1u) cw += g.w[k];
                max_bqk = max(max_bqk, cw);
            }
            for (int j = i + 1; j < n; j++) {
                if (!((B >> j) & 1u)) continue;
                if (is_qk2[i][j]) {
                    uint32_t c = reach1_mask(g, (1u << i) | (1u << j));
                    double cw = 0;
                    for (int k = 0; k < n; k++) if ((c >> k) & 1u) cw += g.w[k];
                    max_bqk = max(max_bqk, cw);
                }
            }
        }
    };
    for (int i = 0; i < n; i++) if (!is_qk1[i]) check_B(1u << i);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (is_ind2[i][j] && !is_qk2[i][j]) check_B((1u << i) | (1u << j));

    return {max_phi_qk / W, max_bqk / W, max_qk / W, max_phi_all / W, num_qks, num_nonqk};
}

int main() {
    mt19937_64 rng(20261204ULL);
    for (int n : {7, 8, 9}) {
        double best_obj = 1e9;
        Digraph best_g{};
        EvalRes best_r{};
        int evals = 0;
        for (int rep = 0; rep < 300; rep++) {
            Digraph g{};
            g.n = n;
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    if (rng() & 1) { g.out[i] |= (1u << j); g.in[j] |= (1u << i); }
                    else { g.out[j] |= (1u << i); g.in[i] |= (1u << j); }
                }
            }
            for (int t = 0; t < n * 2; t++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((g.out[u] >> v) & 1u) {
                    g.out[u] &= ~(1u << v); g.in[v] &= ~(1u << u);
                    if (has_alpha_gt2(g)) { g.out[u] |= (1u << v); g.in[v] |= (1u << u); }
                }
            }
            for (int i = 0; i < n; i++) g.w[i] = (rng() % 5 == 0) ? 0.0 : (double)(1 + rng() % 10);
            double W = 0; for (int i = 0; i < n; i++) W += g.w[i];
            if (W == 0) g.w[0] = 1;

            auto cur_r = eval_graph(g);
            double cur = max(cur_r.max_phi_qk, cur_r.max_bqk_all);
            double T = 0.08;
            for (int step = 0; step < 2500; step++) {
                evals++;
                Digraph ng = g;
                int mv = rng() % 10;
                if (mv < 5) {
                    int u = rng() % n;
                    int op = rng() % 4;
                    if (op == 0) ng.w[u] = 0.0;
                    else if (op == 1) ng.w[u] = max(0.0, ng.w[u] + ((rng() & 1) ? 1.0 : -1.0));
                    else if (op == 2) ng.w[u] = (double)(rng() % 12);
                    else ng.w[u] *= ((rng() & 1) ? 1.5 : 0.5);
                    double W2 = 0; for (int i = 0; i < n; i++) W2 += ng.w[i];
                    if (W2 < 1e-9) continue;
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
                auto nr = eval_graph(ng);
                double nv = max(nr.max_phi_qk, nr.max_bqk_all);
                double diff = nv - cur;
                if (diff <= 0 || exp(-diff / T) > (double)(rng() % 1000000) / 1000000.0) {
                    g = ng; cur = nv; cur_r = nr;
                    if (cur < best_obj - 1e-12 || (fabs(cur - best_obj) < 1e-12 && nr.max_qk < best_r.max_qk)) {
                        best_obj = cur; best_g = g; best_r = nr;
                    }
                }
                T *= 0.9985;
            }
        }
        cout << "n=" << n << " evals=" << evals
             << " best max(Phi_QK,B-QK)/W=" << fixed << setprecision(6) << best_obj
             << " (Phi_QK=" << best_r.max_phi_qk << " B-QK=" << best_r.max_bqk_all
             << " max_QK=" << best_r.max_qk << " nonQK_pairs=" << best_r.num_nonqk_pairs
             << " SC=" << is_sc(best_g) << ")\n";
        cout << "  w: ";
        for (int i = 0; i < n; i++) cout << best_g.w[i] << " ";
        cout << "\n  arcs: ";
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if ((best_g.out[i] >> j) & 1u) cout << "(" << i << "," << j << ") ";
        cout << "\n";
    }
    return 0;
}
