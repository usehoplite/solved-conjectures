#include <bits/stdc++.h>
using namespace std;

// Dedicated SA to try to break B(I*)_hit >= W/2 on alpha(D) <= 2 digraphs (both unconstrained and SC+HIS).
// We test BOTH:
//  (1) General SC alpha<=2 (no HIS)
//  (2) SC + Heavy-IS-free alpha<=2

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
    int n = D.n; double pen = 0.0;
    for (int i = 0; i < n; i++) {
        double wo = 0; uint32_t m = D.out[i];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; wo += D.w[v]; }
        if (wo <= D.w[i] + 1e-9) pen += (D.w[i] - wo + 1e-3) / W;
    }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            if (((D.out[i] >> j) & 1) || ((D.out[j] >> i) & 1)) continue;
            double wo = 0; uint32_t m = D.out[i] | D.out[j];
            while (m) { int v = __builtin_ctz(m); m &= m - 1; wo += D.w[v]; }
            if (wo <= D.w[i] + D.w[j] + 1e-9) pen += (D.w[i] + D.w[j] - wo + 1e-3) / W;
        }
    return pen;
}

void eval_bhit(const Digraph& D, uint32_t& B_mask, double& b_hit, double& max_qk) {
    int n = D.n; uint32_t all = (1u << n) - 1;
    double W = 0; for (int i = 0; i < n; i++) W += D.w[i];
    vector<uint32_t> r2(n, 0);
    for (int i = 0; i < n; i++) {
        uint32_t r = (1u << i) | D.out[i], m = D.out[i];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; r |= D.out[v]; }
        r2[i] = r;
    }
    double best_w = -1; int best_cnt = -1; uint32_t best_r2 = 0;
    auto check_I = [&](uint32_t np, uint32_t rr) {
        double s = 0; uint32_t m = np;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; s += D.w[v]; }
        int cnt = __builtin_popcount(np);
        if (s > best_w + 1e-12 || (fabs(s - best_w) <= 1e-12 && cnt > best_cnt)) {
            best_w = s; best_cnt = cnt; best_r2 = rr;
        }
    };
    for (int i = 0; i < n; i++) check_I((1u << i) | D.out[i], r2[i]);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (!((D.out[i] >> j) & 1) && !((D.out[j] >> i) & 1))
                check_I((1u << i) | (1u << j) | D.out[i] | D.out[j], r2[i] | r2[j]);

    B_mask = all ^ best_r2;
    b_hit = 0.0; max_qk = 0.0;
    for (int i = 0; i < n; i++) {
        if (r2[i] == all) {
            uint32_t np = (1u << i) | D.out[i];
            double s = 0; uint32_t m = np;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; s += D.w[v]; }
            double val = s / W;
            max_qk = max(max_qk, val);
            if ((B_mask >> i) & 1) b_hit = max(b_hit, val);
        }
    }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            if (((D.out[i] >> j) & 1) || ((D.out[j] >> i) & 1)) continue;
            if ((r2[i] | r2[j]) == all) {
                uint32_t np = (1u << i) | (1u << j) | D.out[i] | D.out[j];
                double s = 0; uint32_t m = np;
                while (m) { int v = __builtin_ctz(m); m &= m - 1; s += D.w[v]; }
                double val = s / W;
                max_qk = max(max_qk, val);
                if (((1u << i) | (1u << j)) & B_mask) b_hit = max(b_hit, val);
            }
        }
}

int main() {
    mt19937_64 rng(99991);
    for (int mode = 0; mode < 2; mode++) {
        cout << (mode == 0 ? "=== UNCONSTRAINED SC alpha<=2 ===\n" : "=== SC + HEAVY-IS-FREE alpha<=2 ===\n");
        for (int n : {6, 7, 8, 9}) {
            double best = 2.0;
            Digraph best_D;
            int valid = 0;
            for (int r = 0; r < 600; r++) {
                // Seed with explicit 0 -> L1 -> L2 -> B -> 0 WITHOUT b -> L1!
                Digraph D; D.n = n; D.out.assign(n, 0); D.in.assign(n, 0); D.w.assign(n, 1.0);
                auto add_arc = [&](int u, int v) { D.out[u] |= 1u<<v; D.in[v] |= 1u<<u; };
                int k = 1 + (rng() % (n - 3));
                int b = n - 1;
                for (int v = 1; v <= k; v++) add_arc(0, v);
                add_arc(b, 0);
                for (int u = k+1; u < b; u++) {
                    add_arc(1 + (rng() % k), u);
                    add_arc(u, b);
                    if (rng() % 2) add_arc(u, 0);
                }
                for (int u = 1; u < b; u++)
                    for (int v = u+1; v < b; v++)
                        if (!((D.out[u]>>v)&1) && !((D.out[v]>>u)&1)) {
                            if (rng() % 2) add_arc(u, v); else add_arc(v, u);
                        }
                if (!is_alpha_le_2(D)) continue;
                for (int i = 0; i < n; i++) D.w[i] = 1.0;
                for (int v = 1; v <= k; v++) D.w[v] = 5.0;

                auto score = [&](const Digraph& G) -> double {
                    double W = 0; for (int i = 0; i < n; i++) W += G.w[i];
                    double pen = is_sc(G) ? 0.0 : 3.0;
                    if (mode == 1) pen += 8.0 * his_penalty(G, W);
                    uint32_t bm; double bh, mq;
                    eval_bhit(G, bm, bh, mq);
                    if (bm == 0) pen += 2.0;
                    return bh + pen;
                };
                double cur = score(D);
                for (int s = 0; s < 400; s++) {
                    double temp = 0.08 * pow(0.01, (double)s / 400.0);
                    Digraph cand = D;
                    if (rng() % 2 == 0) {
                        int u = rng() % n;
                        cand.w[u] = max(0.001, min(500.0, cand.w[u] * exp(((double)(rng()%1000)/1000.0 - 0.5)*1.5)));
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
                        double W = 0; for (int i = 0; i < n; i++) W += D.w[i];
                        if (is_sc(D) && (mode == 0 || his_penalty(D, W) == 0.0)) {
                            uint32_t bm; double bh, mq;
                            eval_bhit(D, bm, bh, mq);
                            if (bm != 0) {
                                valid++;
                                if (bh < best) { best = bh; best_D = D; }
                            }
                        }
                    }
                }
            }
            cout << "  n=" << n << " valid=" << valid << " min_B_hit=" << fixed << setprecision(5) << best << "\n";
            if (best < 0.5) {
                uint32_t bm; double bh, mq;
                eval_bhit(best_D, bm, bh, mq);
                cout << "    BREAK! B_mask=" << bm << " B_hit=" << bh << " max_QK=" << mq << "\n    arcs: ";
                for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if ((best_D.out[i]>>j)&1) cout << i << "->" << j << " ";
                cout << "\n    w: ";
                for (int i = 0; i < n; i++) cout << setprecision(3) << best_D.w[i] << " ";
                cout << "\n";
            }
        }
    }
    return 0;
}
