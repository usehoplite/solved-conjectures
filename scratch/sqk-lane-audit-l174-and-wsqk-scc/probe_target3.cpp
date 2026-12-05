#include <bits/stdc++.h>
using namespace std;

// Fast probe for strongly connected, unguarded Heavy-IS-free, alpha(D) <= 2 digraphs
// minimizing max_{Q in QK(D)} w(N^+[Q]) / W.
// Also checks whether W7_break_BIstar or similar survives Heavy-IS-free!

struct Digraph {
    int n;
    vector<uint32_t> out;
    vector<uint32_t> in;
    vector<double> w;
};

bool is_alpha_le_2(const Digraph& D) {
    int n = D.n;
    vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i] | (1u << i);
    for (int i = 0; i < n; i++) {
        uint32_t non_i = ((1u << n) - 1) ^ adj[i];
        non_i &= ~((1u << (i + 1)) - 1);
        while (non_i) {
            int j = __builtin_ctz(non_i);
            non_i &= non_i - 1;
            uint32_t non_ij = (((1u << n) - 1) ^ (adj[i] | adj[j])) & ~((1u << (j + 1)) - 1);
            if (non_ij) return false;
        }
    }
    return true;
}

bool is_strongly_connected(const Digraph& D) {
    int n = D.n;
    uint32_t vis = 1u, q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != ((1u << n) - 1)) return false;
    vis = 1u; q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == ((1u << n) - 1);
}

bool is_heavy_is_free(const Digraph& D) {
    int n = D.n;
    for (int i = 0; i < n; i++) {
        double w_out = 0;
        uint32_t m = D.out[i];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; w_out += D.w[v]; }
        if (w_out <= D.w[i] + 1e-12) return false;
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (((D.out[i] >> j) & 1) || ((D.out[j] >> i) & 1)) continue;
            uint32_t m = D.out[i] | D.out[j];
            double w_out = 0;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; w_out += D.w[v]; }
            if (w_out <= D.w[i] + D.w[j] + 1e-12) return false;
        }
    }
    return true;
}

double eval_wlqk(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    double W = 0;
    for (int i = 0; i < n; i++) W += D.w[i];
    if (W <= 0) return 1.0;

    vector<uint32_t> r2(n, 0);
    for (int i = 0; i < n; i++) {
        uint32_t r = (1u << i) | D.out[i];
        uint32_t m = D.out[i];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; r |= D.out[v]; }
        r2[i] = r;
    }

    double best = 0.0;
    // Size 1 QKs
    for (int i = 0; i < n; i++) {
        if (r2[i] == all) {
            uint32_t np = (1u << i) | D.out[i];
            double s = 0;
            while (np) { int v = __builtin_ctz(np); np &= np - 1; s += D.w[v]; }
            best = max(best, s / W);
        }
    }
    // Size 2 QKs
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (((D.out[i] >> j) & 1) || ((D.out[j] >> i) & 1)) continue;
            if ((r2[i] | r2[j]) == all) {
                uint32_t np = (1u << i) | (1u << j) | D.out[i] | D.out[j];
                double s = 0;
                while (np) { int v = __builtin_ctz(np); np &= np - 1; s += D.w[v]; }
                best = max(best, s / W);
            }
        }
    }
    return best;
}

// Compute LP lower bound for Plain WLQK on a fixed digraph D with Heavy-IS-free constraint?
// Here we just do SA over (D, w) directly!
int main() {
    mt19937_64 rng(42);
    for (int n : {5, 6, 7, 8, 9, 10}) {
        double best_val = 2.0;
        Digraph best_D;
        int valid_cnt = 0;
        int restarts = (n <= 8) ? 600 : 300;
        for (int r = 0; r < restarts; r++) {
            // Generate random alpha <= 2 digraph by starting from tournament + removing some arcs
            Digraph D;
            D.n = n;
            D.out.assign(n, 0);
            D.in.assign(n, 0);
            D.w.assign(n, 1.0);
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    int mode = rng() % 5; // 0: i->j, 1: j->i, 2: i->j, 3: j->i, 4: digon
                    if (mode == 0 || mode == 2 || mode == 4) { D.out[i] |= 1u<<j; D.in[j] |= 1u<<i; }
                    if (mode == 1 || mode == 3 || mode == 4) { D.out[j] |= 1u<<i; D.in[i] |= 1u<<j; }
                }
            }
            // Try removing random edges while preserving alpha <= 2
            int rem_tries = rng() % (n * 2);
            for (int t = 0; t < rem_tries; t++) {
                int i = rng() % n, j = rng() % n;
                if (i == j) continue;
                bool had_ij = (D.out[i] >> j) & 1;
                bool had_ji = (D.out[j] >> i) & 1;
                if (!had_ij && !had_ji) continue;
                D.out[i] &= ~(1u<<j); D.in[j] &= ~(1u<<i);
                D.out[j] &= ~(1u<<i); D.in[i] &= ~(1u<<j);
                if (!is_alpha_le_2(D)) {
                    if (had_ij) { D.out[i] |= 1u<<j; D.in[j] |= 1u<<i; }
                    if (had_ji) { D.out[j] |= 1u<<i; D.in[i] |= 1u<<j; }
                }
            }
            for (int i = 0; i < n; i++) D.w[i] = 1.0 + (rng() % 100) / 10.0;

            auto score = [&](const Digraph& G) -> double {
                double pen = 0.0;
                if (!is_strongly_connected(G)) pen += 2.0;
                // Heavy-IS penalty
                double W = 0;
                for (int i = 0; i < n; i++) W += G.w[i];
                for (int i = 0; i < n; i++) {
                    double w_out = 0;
                    uint32_t m = G.out[i];
                    while (m) { int v = __builtin_ctz(m); m &= m - 1; w_out += G.w[v]; }
                    if (w_out <= G.w[i]) pen += (G.w[i] - w_out + 1e-4) / W * 5.0;
                }
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (((G.out[i] >> j) & 1) || ((G.out[j] >> i) & 1)) continue;
                        uint32_t m = G.out[i] | G.out[j];
                        double w_out = 0;
                        while (m) { int v = __builtin_ctz(m); m &= m - 1; w_out += G.w[v]; }
                        if (w_out <= G.w[i] + G.w[j]) pen += (G.w[i] + G.w[j] - w_out + 1e-4) / W * 5.0;
                    }
                }
                return eval_wlqk(G) + pen;
            };

            double cur = score(D);
            for (int step = 0; step < 800; step++) {
                double temp = 0.08 * pow(0.01, (double)step / 800.0);
                Digraph cand = D;
                if (rng() % 2 == 0) {
                    // perturb weight
                    int u = rng() % n;
                    double mult = exp(((double)(rng() % 1000) / 1000.0 - 0.5) * 0.8);
                    cand.w[u] = max(0.01, min(1000.0, cand.w[u] * mult));
                } else {
                    // perturb arc
                    int i = rng() % n, j = rng() % n;
                    if (i == j) continue;
                    int op = rng() % 4;
                    if (op == 0) { cand.out[i] ^= (1u<<j); cand.in[j] ^= (1u<<i); }
                    else if (op == 1) {
                        cand.out[i] &= ~(1u<<j); cand.in[j] &= ~(1u<<i);
                        cand.out[j] &= ~(1u<<i); cand.in[i] &= ~(1u<<j);
                    } else if (op == 2) {
                        cand.out[i] |= (1u<<j); cand.in[j] |= (1u<<i);
                        cand.out[j] &= ~(1u<<i); cand.in[i] &= ~(1u<<j);
                    } else {
                        cand.out[i] |= (1u<<j); cand.in[j] |= (1u<<i);
                        cand.out[j] |= (1u<<i); cand.in[i] |= (1u<<j);
                    }
                    if (!is_alpha_le_2(cand)) continue;
                }
                double nxt = score(cand);
                if (nxt < cur || ((double)(rng() % 1000000) / 1e6 < exp((cur - nxt) / temp))) {
                    D = cand;
                    cur = nxt;
                    if (is_strongly_connected(D) && is_heavy_is_free(D)) {
                        valid_cnt++;
                        double v = eval_wlqk(D);
                        if (v < best_val) {
                            best_val = v;
                            best_D = D;
                        }
                    }
                }
            }
        }
        cout << "n=" << n << " valid_states=" << valid_cnt << " min_WLQK=" << fixed << setprecision(6) << best_val << "\n";
        if (best_val < 0.55) {
            cout << "  best arcs: ";
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if ((best_D.out[i] >> j) & 1) cout << i << "->" << j << " ";
            cout << "\n  best w: ";
            for (int i = 0; i < n; i++) cout << setprecision(3) << best_D.w[i] << " ";
            cout << "\n";
        }
    }
    return 0;
}
