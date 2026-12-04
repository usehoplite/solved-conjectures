#include <bits/stdc++.h>
using namespace std;

// Test P0, R0, R1 on GENERAL digraphs (oriented & digons, n=6..11) and TOURNAMENTS (n=7..11)
// For general digraphs, Q(H_v) is the set of all quasi-kernels of H_v.
struct Result {
    double p0 = 1.0;        // sum_v w(v) * best_lift(v) / W^2
    double r0 = 1.0;        // max_{v in supp(w)} best_lift(v) / W
    double r1 = 1.0;        // max_{v in N^+[k*]} best_lift(v) / W (k* = max-cov QK of D)
    double exist_cl = 1.0;  // max_{v in V} best_lift(v) / W
};

// Enumerate all quasi-kernels of induced subgraph on mask
void enum_qks(int n, const uint32_t out[16], uint32_t mask, vector<uint32_t> &qks) {
    qks.clear();
    // Recursive IS enumeration with pruning
    int verts[16], nv = 0;
    for (int i = 0; i < n; i++) if (mask & (1u << i)) verts[nv++] = i;

    uint32_t adj[16];
    uint32_t n2[16];
    for (int i = 0; i < nv; i++) {
        int u = verts[i];
        uint32_t ou = out[u] & mask;
        uint32_t r = (1u << u) | ou;
        uint32_t t = ou;
        while (t) {
            int y = __builtin_ctz(t);
            t &= t - 1;
            r |= (out[y] & mask);
        }
        n2[i] = r;
    }
    for (int i = 0; i < nv; i++) {
        int u = verts[i];
        uint32_t a = 0;
        for (int j = 0; j < nv; j++) {
            int v = verts[j];
            if (i != j && (((out[u] >> v) & 1) || ((out[v] >> u) & 1))) a |= (1u << j);
        }
        adj[i] = a;
    }

    // DFS over independent sets
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur_is, uint32_t avail, uint32_t cov2) {
        if (cov2 == mask) {
            qks.push_back(cur_is);
            // Can still add vertices? No, if we add a vertex it might still be IS & QK, so continue!
        }
        for (int i = idx; i < nv; i++) {
            if (!(avail & (1u << i))) continue;
            dfs(i + 1, cur_is | (1u << verts[i]), avail & ~adj[i], cov2 | n2[i]);
        }
    };
    dfs(0, 0, (1u << nv) - 1u, 0);
}

int cov_weight(int n, const uint32_t out[16], const int w[16], uint32_t Q, uint32_t mask) {
    uint32_t cov = Q;
    uint32_t t = Q;
    while (t) {
        int u = __builtin_ctz(t);
        t &= t - 1;
        cov |= (out[u] & mask);
    }
    int s = 0;
    while (cov) {
        int u = __builtin_ctz(cov);
        cov &= cov - 1;
        s += w[u];
    }
    return s;
}

Result eval_instance(int n, const uint32_t out[16], const int w[16]) {
    Result res;
    uint32_t all = (1u << n) - 1u;
    int W = 0;
    for (int i = 0; i < n; i++) W += w[i];
    if (W == 0) return res;

    // Find best QK of D for R1
    vector<uint32_t> qksD;
    enum_qks(n, out, all, qksD);
    uint32_t bestQD = 0;
    int bestCovD = -1;
    for (uint32_t Q : qksD) {
        int c = cov_weight(n, out, w, Q, all);
        if (c > bestCovD) { bestCovD = c; bestQD = Q; }
    }
    uint32_t r1_mask = bestQD;
    {
        uint32_t t = bestQD;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; r1_mask |= out[u]; }
    }

    double sum_w_best = 0.0;
    double best_r0 = -1.0, best_r1 = -1.0, best_all = -1.0;

    vector<uint32_t> qksH;
    for (int v = 0; v < n; v++) {
        uint32_t Npv = (1u << v) | out[v];
        uint32_t H = all & ~Npv;
        double best_lift_v = 0.0;
        if (H == 0) {
            best_lift_v = 1.0;
        } else {
            int WH = 0;
            for (int i = 0; i < n; i++) if (H & (1u << i)) WH += w[i];
            enum_qks(n, out, H, qksH);
            bool found = false;
            for (uint32_t Qp : qksH) {
                int cH = cov_weight(n, out, w, Qp, H);
                if (2 * cH >= WH) {
                    found = true;
                    // Check if v in N^+_D(Qp)
                    bool hit = false;
                    uint32_t t = Qp;
                    while (t) {
                        int u = __builtin_ctz(t);
                        t &= t - 1;
                        if ((out[u] >> v) & 1) { hit = true; break; }
                    }
                    uint32_t Qlift = hit ? Qp : (Qp | (1u << v));
                    int cD = cov_weight(n, out, w, Qlift, all);
                    best_lift_v = max(best_lift_v, (double)cD / W);
                }
            }
            if (!found) best_lift_v = 0.0;
        }
        sum_w_best += w[v] * best_lift_v;
        best_all = max(best_all, best_lift_v);
        if (w[v] > 0) best_r0 = max(best_r0, best_lift_v);
        if (r1_mask & (1u << v)) best_r1 = max(best_r1, best_lift_v);
    }

    res.p0 = sum_w_best / W;
    res.r0 = best_r0;
    res.r1 = best_r1;
    res.exist_cl = best_all;
    return res;
}

int main() {
    mt19937 rng(202612042);

    // Part A: General digraphs (oriented & digons, sparse to dense, n=6..9)
    double min_p0_gen = 1.0, min_r0_gen = 1.0, min_r1_gen = 1.0, min_ex_gen = 1.0;
    int fails_p0_gen = 0, fails_r0_gen = 0, fails_r1_gen = 0;
    int total_gen = 0;

    for (int n = 6; n <= 9; n++) {
        for (int trial = 0; trial < 3000; trial++) {
            uint32_t out[16] = {0};
            int w[16];
            int p_edge = 30 + (rng() % 65); // 30%..94%
            bool digons = (trial % 3 == 0);
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    if ((int)(rng() % 100) < p_edge) {
                        int r = digons ? (rng() % 5) : (rng() % 2);
                        if (r == 0 || r == 2) out[i] |= (1u << j);
                        if (r == 1 || r == 3) out[j] |= (1u << i);
                        if (r == 4) { out[i] |= (1u << j); out[j] |= (1u << i); }
                    }
                }
            }
            for (int i = 0; i < n; i++) w[i] = (rng() % 3 == 0) ? 0 : (1 + rng() % 10);
            if (accumulate(w, w + n, 0) == 0) w[0] = 1;

            Result res = eval_instance(n, out, w);
            total_gen++;
            if (res.p0 < min_p0_gen) {
                min_p0_gen = res.p0;
                if (res.p0 < 0.5 - 1e-9) {
                    fails_p0_gen++;
                    if (fails_p0_gen <= 3) {
                        cout << "[GENERAL P0 FAIL] n=" << n << " p0=" << res.p0
                             << " r0=" << res.r0 << " r1=" << res.r1 << " ex=" << res.exist_cl << "\n";
                        cout << "  w=[";
                        for (int i = 0; i < n; i++) cout << (i?",":"") << w[i];
                        cout << "] arcs=[";
                        bool first = true;
                        for (int i = 0; i < n; i++)
                            for (int j = 0; j < n; j++)
                                if ((out[i] >> j) & 1) {
                                    if (!first) cout << ",";
                                    first = false;
                                    cout << "(" << i << "," << j << ")";
                                }
                        cout << "]\n";
                    }
                }
            }
            if (res.p0 < 0.5 - 1e-9 && res.p0 >= min_p0_gen) fails_p0_gen++;
            min_r0_gen = min(min_r0_gen, res.r0);
            min_r1_gen = min(min_r1_gen, res.r1);
            min_ex_gen = min(min_ex_gen, res.exist_cl);
            if (res.r0 < 0.5 - 1e-9) fails_r0_gen++;
            if (res.r1 < 0.5 - 1e-9) fails_r1_gen++;
        }
    }

    cout << "\n=== GENERAL DIGRAPHS RANDOM (total=" << total_gen << ") ===\n";
    cout << "min_p0=" << fixed << setprecision(6) << min_p0_gen << " (fails=" << fails_p0_gen << ")\n";
    cout << "min_r0=" << min_r0_gen << " (fails=" << fails_r0_gen << ")\n";
    cout << "min_r1=" << min_r1_gen << " (fails=" << fails_r1_gen << ")\n";
    cout << "min_ex=" << min_ex_gen << "\n";

    // Part B: Aggressive SA minimizing P0 on TOURNAMENTS (n=7..11)
    double min_p0_tourn = 1.0;
    long long evals_tourn = 0;
    for (int n = 7; n <= 11; n++) {
        for (int restart = 0; restart < 30; restart++) {
            uint32_t out[16] = {0};
            int w[16];
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (rng() & 1) out[i] |= (1u << j); else out[j] |= (1u << i);
            for (int i = 0; i < n; i++) w[i] = 1 + rng() % 15;
            Result cur = eval_instance(n, out, w);
            for (int step = 0; step < 500; step++) {
                uint32_t nout[16]; memcpy(nout, out, sizeof(out));
                int nw[16]; memcpy(nw, w, sizeof(w));
                if (rng() % 2 == 0) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    nout[u] ^= (1u << v);
                    nout[v] ^= (1u << u);
                } else {
                    int u = rng() % n;
                    nw[u] = max(0, nw[u] + (int)(rng() % 7) - 3);
                    if (accumulate(nw, nw + n, 0) == 0) nw[u] = 1;
                }
                Result nxt = eval_instance(n, nout, nw);
                evals_tourn++;
                if (nxt.p0 < min_p0_tourn) {
                    min_p0_tourn = nxt.p0;
                    if (min_p0_tourn < 0.56) {
                        cout << "[TOURN SA MIN P0] n=" << n << " p0=" << nxt.p0
                             << " r0=" << nxt.r0 << " r1=" << nxt.r1 << "\n";
                    }
                }
                double temp = 0.03 * (1.0 - (double)step / 500.0) + 0.002;
                if (nxt.p0 <= cur.p0 || exp((cur.p0 - nxt.p0) / temp) > (double)(rng() % 10000) / 10000.0) {
                    memcpy(out, nout, sizeof(out));
                    memcpy(w, nw, sizeof(w));
                    cur = nxt;
                }
            }
        }
    }
    cout << "\n=== TOURNAMENT SA FOR P0 (evals=" << evals_tourn << ") ===\n";
    cout << "min_p0_tourn=" << fixed << setprecision(6) << min_p0_tourn << "\n";
    return 0;
}
