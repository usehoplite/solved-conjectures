#include <bits/stdc++.h>
using namespace std;

// Targeted SA starting from explicit non-QK I* structure (I*, L1, L2, B != empty)
// to test if B(I*)_hit < 1/2 or max(Phi_QK, B(I*)_hit) < 1/2 can happen under SC + Heavy-IS-free!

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

void eval_all(const Digraph& D, bool& istar_qk, double& b_hit, double& phi_qk, double& max_qk) {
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

    uint32_t B_mask = all ^ best_r2;
    istar_qk = (B_mask == 0);
    b_hit = 0.0; max_qk = 0.0;
    vector<double> best_c(n, 0.0);
    for (int i = 0; i < n; i++) {
        if (r2[i] == all) {
            uint32_t np = (1u << i) | D.out[i];
            double s = 0; uint32_t m = np;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; s += D.w[v]; }
            double val = s / W;
            max_qk = max(max_qk, val);
            best_c[i] = max(best_c[i], val);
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
                best_c[i] = max(best_c[i], val);
                best_c[j] = max(best_c[j], val);
                if (((1u << i) | (1u << j)) & B_mask) b_hit = max(b_hit, val);
            }
        }
    phi_qk = 0.0;
    for (int i = 0; i < n; i++) phi_qk += (D.w[i] / W) * best_c[i];
}

int main() {
    mt19937_64 rng(31415);
    for (int n : {6, 7, 8, 9}) {
        double best_bhit = 2.0, best_both = 2.0;
        Digraph D_bhit, D_both;
        int valid = 0;
        for (int r = 0; r < 500; r++) {
            // Seed with explicit layered structure: 0 -> {1,2} -> {3..n-2} -> {n-1} -> 0
            // so 0 does NOT 2-reach n-1!
            Digraph D; D.n = n; D.out.assign(n, 0); D.in.assign(n, 0); D.w.assign(n, 1.0);
            auto add_arc = [&](int u, int v) { D.out[u] |= 1u<<v; D.in[v] |= 1u<<u; };
            // 0 is in I*, 1..k in L1, k+1..n-2 in L2, n-1 in B
            int k = 2;
            for (int v = 1; v <= k; v++) add_arc(0, v);
            for (int v = 1; v <= k; v++)
                for (int u = k+1; u < n-1; u++)
                    if (rng() % 2 == 0) add_arc(v, u);
            for (int u = k+1; u < n-1; u++) add_arc(u, n-1);
            add_arc(n-1, 0);
            // Make sure alpha <= 2 by adding tournament arcs within {1..k}, {k+1..n-2}, and back arcs from n-1 to {1..k}
            for (int u = 1; u <= k; u++) add_arc(n-1, u);
            for (int u = 1; u < n-1; u++)
                for (int v = u+1; v < n-1; v++) {
                    if (!((D.out[u]>>v)&1) && !((D.out[v]>>u)&1)) {
                        if (rng()%2) add_arc(u, v); else add_arc(v, u);
                    }
                }
            // Also arcs from L2 to 0 or L1
            for (int u = k+1; u < n-1; u++) {
                if (rng()%2) add_arc(u, 0);
                for (int v = 1; v <= k; v++) if (rng()%3 == 0) add_arc(u, v);
            }
            if (!is_alpha_le_2(D)) continue;
            // Weight L1 heavily so I* = {0} or similar
            D.w[0] = 2.0;
            for (int v = 1; v <= k; v++) D.w[v] = 10.0;
            for (int u = k+1; u < n-1; u++) D.w[u] = 4.0;
            D.w[n-1] = 2.0;

            auto score = [&](const Digraph& G) -> double {
                double W = 0; for (int i = 0; i < n; i++) W += G.w[i];
                double pen = (is_sc(G) ? 0.0 : 3.0) + 10.0 * his_penalty(G, W);
                bool iqk; double bh, ph, mq;
                eval_all(G, iqk, bh, ph, mq);
                if (iqk) pen += 2.0;
                return (r % 2 == 0 ? bh : max(bh, ph)) + pen;
            };
            double cur = score(D);
            for (int s = 0; s < 500; s++) {
                double temp = 0.08 * pow(0.01, (double)s / 500.0);
                Digraph cand = D;
                if (rng() % 2 == 0) {
                    int u = rng() % n;
                    cand.w[u] = max(0.05, min(500.0, cand.w[u] * exp(((double)(rng()%1000)/1000.0 - 0.5)*1.0)));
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
                    if (is_sc(D) && his_penalty(D, W) == 0.0) {
                        bool iqk; double bh, ph, mq;
                        eval_all(D, iqk, bh, ph, mq);
                        if (!iqk) {
                            valid++;
                            if (bh < best_bhit) { best_bhit = bh; D_bhit = D; }
                            if (max(bh, ph) < best_both) { best_both = max(bh, ph); D_both = D; }
                        }
                    }
                }
            }
        }
        cout << "n=" << n << " HIS+nonQK_I* states=" << valid
             << " min_B_hit=" << fixed << setprecision(5) << best_bhit
             << " min_max(B_hit,Phi_QK)=" << best_both << "\n";
        if (best_bhit < 0.5) {
            bool iqk; double bh, ph, mq;
            eval_all(D_bhit, iqk, bh, ph, mq);
            cout << "  B_hit BREAK! B_hit=" << bh << " Phi_QK=" << ph << " max_QK=" << mq << "\n  arcs: ";
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if ((D_bhit.out[i]>>j)&1) cout << i << "->" << j << " ";
            cout << "\n  w: ";
            for (int i = 0; i < n; i++) cout << setprecision(3) << D_bhit.w[i] << " ";
            cout << "\n";
        }
        if (best_both < 0.5) {
            bool iqk; double bh, ph, mq;
            eval_all(D_both, iqk, bh, ph, mq);
            cout << "  BOTH BREAK! B_hit=" << bh << " Phi_QK=" << ph << " max_QK=" << mq << "\n  arcs: ";
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if ((D_both.out[i]>>j)&1) cout << i << "->" << j << " ";
            cout << "\n  w: ";
            for (int i = 0; i < n; i++) cout << setprecision(3) << D_both.w[i] << " ";
            cout << "\n";
        }
    }
    return 0;
}
