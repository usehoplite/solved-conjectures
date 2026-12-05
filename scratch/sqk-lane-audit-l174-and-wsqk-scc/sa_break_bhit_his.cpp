#include <bits/stdc++.h>
using namespace std;

// Push HARD to see if B(I*)_hit < 1/2 (or max(B(I*)_hit, Phi_QK) < 1/2) is possible
// under SC + Heavy-IS-free (strict w(N^+(S)) > w(S), or weak w(N^+(S)) >= w(S)) on alpha(D) <= 2!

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
        if (wo <= D.w[i] + 1e-12) pen += (D.w[i] - wo + 1e-5) / W;
    }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            if (((D.out[i] >> j) & 1) || ((D.out[j] >> i) & 1)) continue;
            double wo = 0; uint32_t m = D.out[i] | D.out[j];
            while (m) { int v = __builtin_ctz(m); m &= m - 1; wo += D.w[v]; }
            if (wo <= D.w[i] + D.w[j] + 1e-12) pen += (D.w[i] + D.w[j] - wo + 1e-5) / W;
        }
    return pen;
}

void eval_bhit(const Digraph& D, uint32_t& B_mask, double& b_hit, double& phi_qk, double& max_qk) {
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
    mt19937_64 rng(54321);
    for (int n : {7, 8, 9, 10}) {
        double best = 2.0, best_both = 2.0;
        Digraph best_D, best_both_D;
        int valid = 0;
        for (int r = 0; r < 800; r++) {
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
            for (int i = 0; i < n; i++) D.w[i] = 1.0 + (rng() % 20);
            auto score = [&](const Digraph& G) -> double {
                double W = 0; for (int i = 0; i < n; i++) W += G.w[i];
                double pen = (is_sc(G) ? 0.0 : 3.0) + 12.0 * his_penalty(G, W);
                uint32_t bm; double bh, ph, mq;
                eval_bhit(G, bm, bh, ph, mq);
                if (bm == 0) pen += 2.0;
                return bh + pen;
            };
            double cur = score(D);
            for (int s = 0; s < 500; s++) {
                double temp = 0.08 * pow(0.01, (double)s / 500.0);
                Digraph cand = D;
                if (rng() % 2 == 0) {
                    int u = rng() % n;
                    if (rng() % 12 == 0) cand.w[u] = 0.001;
                    else cand.w[u] = max(0.001, min(500.0, cand.w[u] * exp(((double)(rng()%1000)/1000.0 - 0.5)*1.5)));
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
                        uint32_t bm; double bh, ph, mq;
                        eval_bhit(D, bm, bh, ph, mq);
                        if (bm != 0) {
                            valid++;
                            if (bh < best) { best = bh; best_D = D; }
                            if (max(bh, ph) < best_both) { best_both = max(bh, ph); best_both_D = D; }
                        }
                    }
                }
            }
        }
        cout << "n=" << n << " valid_HIS=" << valid << " min_B_hit=" << fixed << setprecision(5) << best
             << " min_max(B_hit,Phi)=" << best_both << "\n";
        if (best < 0.5) {
            uint32_t bm; double bh, ph, mq;
            eval_bhit(best_D, bm, bh, ph, mq);
            cout << "  HIS B_hit BREAK! B_mask=" << bm << " B_hit=" << bh << " Phi=" << ph << " max_QK=" << mq << "\n  arcs: ";
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if ((best_D.out[i]>>j)&1) cout << i << "->" << j << " ";
            cout << "\n  w: ";
            for (int i = 0; i < n; i++) cout << setprecision(3) << best_D.w[i] << " ";
            cout << "\n";
        }
    }
    return 0;
}
