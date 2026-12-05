#include <bits/stdc++.h>
using namespace std;

// Test on SC, unguarded Heavy-IS-free, alpha(D) <= 2 digraphs (D, w):
// 1) Can I* fail to be a QK? (Yes, obviously.)
// 2) When I* is NOT a QK, can max_{Q in QK, Q cap B(I*) != empty} w(N^+[Q]) < W/2?
// 3) Can max(Phi_QK, B(I*)-hit-QK) < W/2 under Heavy-IS-free?
// 4) Can max(Phi_QK, B12-QK) < W/2 under Heavy-IS-free?
// 5) Can ALL 1-QKs have w(N^+[q]) < W/2 under Heavy-IS-free? (when 1-QKs exist, or no 1-QKs exist)

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    vector<double> w;
};

bool is_alpha_le_2(const Digraph& D) {
    int n = D.n;
    vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i] | (1u << i);
    for (int i = 0; i < n; i++) {
        uint32_t non_i = (((1u << n) - 1) ^ adj[i]) & ~((1u << (i + 1)) - 1);
        while (non_i) {
            int j = __builtin_ctz(non_i); non_i &= non_i - 1;
            if ((((1u << n) - 1) ^ (adj[i] | adj[j])) & ~((1u << (j + 1)) - 1)) return false;
        }
    }
    return true;
}

bool is_sc(const Digraph& D) {
    int n = D.n; uint32_t all = (1u << n) - 1;
    uint32_t vis = 1u, q = 1u;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) return false;
    vis = 1u; q = 1u;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.in[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == all;
}

double his_penalty(const Digraph& D, double W) {
    int n = D.n;
    double pen = 0.0;
    for (int i = 0; i < n; i++) {
        double wo = 0; uint32_t m = D.out[i];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; wo += D.w[v]; }
        if (wo <= D.w[i] + 1e-9) pen += (D.w[i] - wo + 1e-3) / W;
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (((D.out[i] >> j) & 1) || ((D.out[j] >> i) & 1)) continue;
            double wo = 0; uint32_t m = D.out[i] | D.out[j];
            while (m) { int v = __builtin_ctz(m); m &= m - 1; wo += D.w[v]; }
            if (wo <= D.w[i] + D.w[j] + 1e-9) pen += (D.w[i] + D.w[j] - wo + 1e-3) / W;
        }
    }
    return pen;
}

struct Metrics {
    bool is_his;
    bool istar_is_qk;
    double phi_qk;
    double b_istar_hit; // max w(N^+[Q])/W over QK intersecting B(I*)
    double b_istar_sub; // max w(N^+[Q])/W over QK subset of B(I*)
    double max_1qk;
    double max_qk;
};

Metrics eval_metrics(const Digraph& D) {
    int n = D.n; uint32_t all = (1u << n) - 1;
    double W = 0; for (int i = 0; i < n; i++) W += D.w[i];
    Metrics res;
    res.is_his = (his_penalty(D, W) == 0.0);

    vector<uint32_t> r2(n, 0);
    for (int i = 0; i < n; i++) {
        uint32_t r = (1u << i) | D.out[i], m = D.out[i];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; r |= D.out[v]; }
        r2[i] = r;
    }

    // Find lex-max I* maximizing (w(N^+[I]), |N^+[I]|)
    double best_w = -1; int best_cnt = -1; uint32_t best_I = 0, best_r2 = 0;
    auto check_I = [&](uint32_t mask, uint32_t np, uint32_t rr) {
        double s = 0; uint32_t m = np;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; s += D.w[v]; }
        int cnt = __builtin_popcount(np);
        if (s > best_w + 1e-12 || (fabs(s - best_w) <= 1e-12 && cnt > best_cnt)) {
            best_w = s; best_cnt = cnt; best_I = mask; best_r2 = rr;
        }
    };
    for (int i = 0; i < n; i++) check_I(1u << i, (1u << i) | D.out[i], r2[i]);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (!((D.out[i] >> j) & 1) && !((D.out[j] >> i) & 1))
                check_I((1u << i) | (1u << j), (1u << i) | (1u << j) | D.out[i] | D.out[j], r2[i] | r2[j]);

    uint32_t B_mask = all ^ best_r2;
    res.istar_is_qk = (B_mask == 0);

    // Collect QKs and compute Phi_QK, B(I*)-hit, B(I*)-sub, max_1qk, max_qk
    double phi_num = 0.0;
    res.b_istar_hit = 0.0;
    res.b_istar_sub = 0.0;
    res.max_1qk = 0.0;
    res.max_qk = 0.0;

    // Phi_QK = (1/W) * sum_{v in V_QK} w(v) * max_{Q ni v} w(N^+[Q]) / W?
    // Actually standard Phi_QK = (1/W^2) * sum_v w(v) * w(N^+[v]) over 1-QKs? No, over V_QK:
    // Let's compute the exact Phi_QK = sum_{v in V_QK} (w(v)/W) * (w(N^+[v])/W) (which is <= max_1qk)
    // AND the general max_Q_ni_v version!
    vector<double> best_containing(n, 0.0);
    for (int i = 0; i < n; i++) {
        if (r2[i] == all) {
            uint32_t np = (1u << i) | D.out[i];
            double s = 0; uint32_t m = np;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; s += D.w[v]; }
            double val = s / W;
            res.max_1qk = max(res.max_1qk, val);
            res.max_qk = max(res.max_qk, val);
            best_containing[i] = max(best_containing[i], val);
            if ((B_mask >> i) & 1) {
                res.b_istar_hit = max(res.b_istar_hit, val);
                res.b_istar_sub = max(res.b_istar_sub, val);
            }
        }
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (((D.out[i] >> j) & 1) || ((D.out[j] >> i) & 1)) continue;
            if ((r2[i] | r2[j]) == all) {
                uint32_t np = (1u << i) | (1u << j) | D.out[i] | D.out[j];
                double s = 0; uint32_t m = np;
                while (m) { int v = __builtin_ctz(m); m &= m - 1; s += D.w[v]; }
                double val = s / W;
                res.max_qk = max(res.max_qk, val);
                best_containing[i] = max(best_containing[i], val);
                best_containing[j] = max(best_containing[j], val);
                uint32_t qm = (1u << i) | (1u << j);
                if (qm & B_mask) res.b_istar_hit = max(res.b_istar_hit, val);
                if ((qm & B_mask) == qm) res.b_istar_sub = max(res.b_istar_sub, val);
            }
        }
    }
    for (int i = 0; i < n; i++) phi_num += (D.w[i] / W) * best_containing[i];
    res.phi_qk = phi_num;
    return res;
}

int main() {
    mt19937_64 rng(777);
    for (int n : {6, 7, 8, 9}) {
        double min_phi_and_bhit = 2.0;
        double min_bhit = 2.0;
        double min_1qk = 2.0;
        int his_nonqk_cnt = 0;
        Digraph best_D;
        for (int r = 0; r < 400; r++) {
            Digraph D; D.n = n; D.out.assign(n, 0); D.in.assign(n, 0); D.w.assign(n, 1.0);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    int m = rng() % 5;
                    if (m == 0 || m == 2 || m == 4) { D.out[i] |= 1u<<j; D.in[j] |= 1u<<i; }
                    if (m == 1 || m == 3 || m == 4) { D.out[j] |= 1u<<i; D.in[i] |= 1u<<j; }
                }
            for (int t = 0; t < n * 2; t++) {
                int i = rng() % n, j = rng() % n; if (i == j) continue;
                bool a = (D.out[i]>>j)&1, b = (D.out[j]>>i)&1;
                D.out[i] &= ~(1u<<j); D.in[j] &= ~(1u<<i);
                D.out[j] &= ~(1u<<i); D.in[i] &= ~(1u<<j);
                if (!is_alpha_le_2(D)) {
                    if (a) { D.out[i] |= 1u<<j; D.in[j] |= 1u<<i; }
                    if (b) { D.out[j] |= 1u<<i; D.in[i] |= 1u<<j; }
                }
            }
            for (int i = 0; i < n; i++) D.w[i] = 1.0 + (rng() % 100) / 10.0;

            auto score = [&](const Digraph& G) -> double {
                double W = 0; for (int i = 0; i < n; i++) W += G.w[i];
                double pen = (is_sc(G) ? 0.0 : 3.0) + 8.0 * his_penalty(G, W);
                Metrics M = eval_metrics(G);
                if (M.istar_is_qk) pen += 0.5;
                return max(M.phi_qk, M.b_istar_hit) + pen;
            };
            double cur = score(D);
            for (int s = 0; s < 500; s++) {
                double temp = 0.08 * pow(0.01, (double)s / 500.0);
                Digraph cand = D;
                if (rng() % 2 == 0) {
                    int u = rng() % n;
                    cand.w[u] = max(0.01, min(1000.0, cand.w[u] * exp(((double)(rng()%1000)/1000.0 - 0.5)*1.0)));
                } else {
                    int i = rng() % n, j = rng() % n; if (i == j) continue;
                    int op = rng() % 4;
                    if (op == 0) { cand.out[i] ^= 1u<<j; cand.in[j] ^= 1u<<i; }
                    else if (op == 1) { cand.out[i] &= ~(1u<<j); cand.in[j] &= ~(1u<<i); cand.out[j] &= ~(1u<<i); cand.in[i] &= ~(1u<<j); }
                    else if (op == 2) { cand.out[i] |= 1u<<j; cand.in[j] |= 1u<<i; cand.out[j] &= ~(1u<<i); cand.in[i] &= ~(1u<<j); }
                    else { cand.out[i] |= 1u<<j; cand.in[j] |= 1u<<i; cand.out[j] |= 1u<<i; cand.in[i] |= 1u<<j; }
                    if (!is_alpha_le_2(cand)) continue;
                }
                double nxt = score(cand);
                if (nxt < cur || ((double)(rng()%1000000)/1e6 < exp((cur - nxt)/temp))) {
                    D = cand; cur = nxt;
                    if (is_sc(D)) {
                        Metrics M = eval_metrics(D);
                        if (M.is_his && !M.istar_is_qk) {
                            his_nonqk_cnt++;
                            if (max(M.phi_qk, M.b_istar_hit) < min_phi_and_bhit) {
                                min_phi_and_bhit = max(M.phi_qk, M.b_istar_hit);
                                best_D = D;
                            }
                            if (M.b_istar_hit < min_bhit) min_bhit = M.b_istar_hit;
                            if (M.max_1qk < min_1qk) min_1qk = M.max_1qk;
                        }
                    }
                }
            }
        }
        cout << "n=" << n << " HIS+nonQK_I* states=" << his_nonqk_cnt
             << " min_max(Phi_QK,B_hit)=" << fixed << setprecision(5) << min_phi_and_bhit
             << " min_B_hit=" << min_bhit << " min_1QK=" << min_1qk << "\n";
        if (min_phi_and_bhit < 0.5) {
            cout << "  BREAK! arcs: ";
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if ((best_D.out[i]>>j)&1) cout << i << "->" << j << " ";
            cout << "\n  w: ";
            for (int i = 0; i < n; i++) cout << setprecision(3) << best_D.w[i] << " ";
            cout << "\n";
        }
    }
    return 0;
}
