#include <bits/stdc++.h>
using namespace std;

// Test copositivity of full H (w^T H w >= 0 for w >= 0) on B-covered-irreducible Delta<=3 alpha<=2 digraphs
// Also test 4-cycle of blockers in T!

struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in_[32];
    uint32_t M[32];
};

static inline void compute_in_M(Digraph &g) {
    uint32_t all = (g.n == 32) ? ~0u : ((1u << g.n) - 1u);
    for (int i = 0; i < g.n; i++) g.in_[i] = 0;
    for (int i = 0; i < g.n; i++) {
        uint32_t o = g.out[i];
        while (o) {
            int j = __builtin_ctz(o);
            o &= o - 1;
            g.in_[j] |= (1u << i);
        }
    }
    for (int i = 0; i < g.n; i++)
        g.M[i] = all & ~(g.out[i] | g.in_[i] | (1u << i));
}

// Compute min_{w >= 0, sum w = 1} w^T H w via projected gradient descent (fast & accurate for n <= 24)
double min_copositive(int n, const double H[32][32]) {
    double best = 1e9;
    // Try several starting points: uniform, plus each negative-entry pair
    vector<array<double, 32>> starts;
    {
        array<double, 32> w{};
        for (int i = 0; i < n; i++) w[i] = 1.0 / n;
        starts.push_back(w);
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (H[i][j] < -1e-9) {
                array<double, 32> w{};
                w[i] = 0.5; w[j] = 0.5;
                starts.push_back(w);
                if (starts.size() >= 8) break;
            }
        }
        if (starts.size() >= 8) break;
    }
    for (auto w : starts) {
        double lr = 0.25;
        for (int it = 0; it < 120; it++) {
            double grad[32];
            double val = 0.0;
            for (int i = 0; i < n; i++) {
                double s = 0.0;
                for (int j = 0; j < n; j++) s += H[i][j] * w[j];
                grad[i] = 2.0 * s;
                val += w[i] * s;
            }
            best = min(best, val);
            // Frank-Wolfe step on simplex: move toward argmin grad[i]
            int argm = 0;
            for (int i = 1; i < n; i++) if (grad[i] < grad[argm]) argm = i;
            double alpha = 2.0 / (it + 3.0);
            for (int i = 0; i < n; i++) w[i] = (1.0 - alpha) * w[i] + (i == argm ? alpha : 0.0);
        }
    }
    return best;
}

struct EvalH {
    bool valid = false;
    int bcov = 0;
    int T_cnt = 0;
    int min_Brep_Sok = 99;
    double min_quad = 1.0;
    double lmax_N = 0.0;
    bool has_4cyc_B = false;
};

EvalH eval_H(const Digraph &g) {
    EvalH res;
    int n = g.n;
    uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1u);
    for (int u = 0; u < n; u++) {
        if (__builtin_popcount(g.M[u]) > 3) return res;
        uint32_t m = g.M[u];
        while (m) {
            int x = __builtin_ctz(m); m &= m - 1;
            if (g.M[u] & g.M[x]) return res;
        }
    }
    uint32_t n2[32], B[32];
    for (int u = 0; u < n; u++) {
        uint32_t r = (1u << u) | g.out[u];
        uint32_t o = g.out[u];
        while (o) { int y = __builtin_ctz(o); o &= o - 1; r |= g.out[y]; }
        n2[u] = r;
        B[u] = all & ~(r | g.M[u]);
    }
    for (int u = 0; u < n; u++) {
        uint32_t bm = B[u];
        while (bm) {
            int b = __builtin_ctz(bm); bm &= bm - 1;
            if ((g.M[u] & g.in_[b]) == 0) res.bcov++;
        }
    }
    res.valid = true;
    if (res.bcov > 0) return res;

    // Check 4-cycle of blockers anywhere
    for (int a = 0; a < n && !res.has_4cyc_B; a++) {
        uint32_t ba = B[a];
        while (ba && !res.has_4cyc_B) {
            int b = __builtin_ctz(ba); ba &= ba - 1;
            uint32_t bb = B[b];
            while (bb && !res.has_4cyc_B) {
                int c = __builtin_ctz(bb); bb &= bb - 1;
                uint32_t bc = B[c];
                while (bc) {
                    int d = __builtin_ctz(bc); bc &= bc - 1;
                    if (B[d] & (1u << a)) { res.has_4cyc_B = true; break; }
                }
            }
        }
    }

    uint32_t T_mask = 0, Sok_mask = 0;
    for (int u = 0; u < n; u++) {
        if (g.M[u] == 0) {
            if (B[u] == 0) Sok_mask |= (1u << u); else T_mask |= (1u << u);
        } else {
            uint32_t mq = 0, m = g.M[u];
            while (m) {
                int x = __builtin_ctz(m); m &= m - 1;
                if ((n2[u] | n2[x]) == all) mq |= (1u << x);
            }
            bool ok = false;
            uint32_t m1 = mq;
            while (m1 && !ok) {
                int a = __builtin_ctz(m1); m1 &= m1 - 1;
                uint32_t c1 = (1u << a) | g.out[a];
                if ((g.M[u] & ~c1) == 0) { ok = true; break; }
                uint32_t m2 = m1;
                while (m2) {
                    int b = __builtin_ctz(m2); m2 &= m2 - 1;
                    if ((g.M[u] & ~(c1 | (1u << b) | g.out[b])) == 0) { ok = true; break; }
                }
            }
            if (ok) Sok_mask |= (1u << u); else T_mask |= (1u << u);
        }
    }
    res.T_cnt = __builtin_popcount(T_mask);
    if (res.T_cnt == 0) return res;

    vector<int> rep[32];
    for (int u = 0; u < n; u++) {
        if (!(T_mask & (1u << u))) continue;
        uint32_t seen = 0, bm = B[u] & Sok_mask;
        while (bm) {
            int b = __builtin_ctz(bm); bm &= bm - 1;
            uint32_t inm = g.M[u] & g.in_[b];
            if (__builtin_popcount(inm) == 1 && !(inm & seen)) {
                rep[u].push_back(b); seen |= inm;
            }
        }
        res.min_Brep_Sok = min(res.min_Brep_Sok, (int)rep[u].size());
    }
    if (res.min_Brep_Sok < 2) return res;

    auto Fh = [&](int v, int x) -> double {
        if (v == x || (g.out[x] & (1u << v))) return 0.5;
        if (g.M[x] & (1u << v)) return 0.0;
        return -0.5;
    };
    double Q[32][32], H[32][32];
    for (int v = 0; v < n; v++) {
        for (int u = 0; u < n; u++) {
            if (Sok_mask & (1u << u)) Q[v][u] = Fh(v, u);
            else {
                double s = 0.0;
                for (int b : rep[u]) s += Fh(v, b);
                Q[v][u] = s / rep[u].size();
            }
        }
    }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            H[i][j] = Q[i][j] + Q[j][i];

    res.min_quad = min_copositive(n, H);
    return res;
}

// Seed from K33_SingleT or two-T gadget
Digraph seed_k33(int n, mt19937 &rng) {
    Digraph g; g.n = n;
    for (int i = 0; i < n; i++) g.out[i] = 0;
    // Build K33 on {0,1,2} x {3,4,5} and K23 on {6,10} x {7,8,9}, plus extra vertices
    uint32_t non[32] = {0};
    for (int i = 0; i < 3; i++)
        for (int j = 3; j < 6; j++) { non[i] |= (1u << j); non[j] |= (1u << i); }
    for (int u : {6, 10})
        for (int m : {7, 8, 9}) { non[u] |= (1u << m); non[m] |= (1u << u); }
    // If n >= 16, add second K23 on {11, 15} x {12, 13, 14}
    if (n >= 16) {
        for (int u : {11, 15})
            for (int m : {12, 13, 14}) { non[u] |= (1u << m); non[m] |= (1u << u); }
    }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (!(non[i] & (1u << j))) {
                if (rng() & 1) g.out[i] |= (1u << j); else g.out[j] |= (1u << i);
            }
    compute_in_M(g);
    return g;
}

int main() {
    mt19937 rng(202612043);
    double gmin_quad = 1e9;
    int valid_cnt = 0;
    int found_4cyc = 0;
    for (int n : {11, 13, 16}) {
        for (int restart = 0; restart < 40; restart++) {
            Digraph cur = seed_k33(n, rng);
            EvalH curE = eval_H(cur);
            auto score = [&](const EvalH &e) -> double {
                if (!e.valid) return -1e9;
                if (e.bcov > 0) return -50.0 * e.bcov;
                if (e.T_cnt == 0) return -10.0;
                if (e.min_Brep_Sok < 2) return -5.0;
                return -20.0 * e.min_quad + 0.5 * e.T_cnt;
            };
            double curS = score(curE);
            for (int step = 0; step < 1500; step++) {
                Digraph nxt = cur;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int op = rng() % 3;
                if (op == 0) {
                    bool uv = (nxt.out[u] >> v) & 1;
                    bool vu = (nxt.out[v] >> u) & 1;
                    if (uv && !vu) { nxt.out[u] ^= (1u<<v); nxt.out[v] |= (1u<<u); }
                    else if (!uv && vu) { nxt.out[v] ^= (1u<<u); nxt.out[u] |= (1u<<v); }
                    else nxt.out[u] ^= (1u<<v);
                } else if (op == 1) {
                    nxt.out[u] &= ~(1u<<v); nxt.out[v] &= ~(1u<<u);
                } else {
                    nxt.out[u] |= (1u<<v); nxt.out[v] &= ~(1u<<u);
                }
                compute_in_M(nxt);
                EvalH nxtE = eval_H(nxt);
                if (nxtE.valid && nxtE.bcov == 0 && nxtE.T_cnt > 0 && nxtE.min_Brep_Sok >= 2) {
                    valid_cnt++;
                    if (nxtE.has_4cyc_B) found_4cyc++;
                    if (nxtE.min_quad < gmin_quad) {
                        gmin_quad = nxtE.min_quad;
                        if (gmin_quad < 0.08) {
                            cout << "[LOW QUAD] n=" << n << " |T|=" << nxtE.T_cnt
                                 << " min_quad=" << fixed << setprecision(6) << nxtE.min_quad
                                 << " 4cycB=" << nxtE.has_4cyc_B << "\n";
                        }
                    }
                }
                double nxtS = score(nxtE);
                double temp = 0.5 * (1.0 - (double)step / 1500.0) + 0.02;
                if (nxtS >= curS || exp((nxtS - curS) / temp) > (double)(rng() % 10000) / 10000.0) {
                    cur = nxt; curE = nxtE; curS = nxtS;
                }
            }
        }
    }
    cout << "\n=== H COPOSITIVITY SA SUMMARY ===\n";
    cout << "Valid evals: " << valid_cnt << "\n";
    cout << "Global min w^T H w: " << fixed << setprecision(6) << gmin_quad << "\n";
    cout << "4-cycles of blockers observed: " << found_4cyc << "\n";
    return 0;
}
