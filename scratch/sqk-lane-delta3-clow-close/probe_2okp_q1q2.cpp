#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0): n(n), out(n,0), in(n,0) {}
    void add(int u, int v) { out[u] |= (1u<<v); in[v] |= (1u<<u); }
    void rem(int u, int v) { out[u] &= ~(1u<<v); in[v] &= ~(1u<<u); }
    bool has(int u, int v) const { return (out[u]>>v)&1u; }
    int dp(int u) const { return __builtin_popcount(out[u]); }
};

// Compute out-kernel of an acyclic induced subgraph (vertices ordered L..R-1, arcs only u->v with u<v)
uint32_t acyclic_out_kernel(const Digraph& g, uint32_t mask) {
    uint32_t K = 0, dom = 0;
    for (int u = 0; u < g.n; u++) {
        if (!(mask & (1u<<u))) continue;
        if (dom & (1u<<u)) continue;
        K |= (1u<<u);
        dom |= (1u<<u) | (g.out[u] & mask);
    }
    return K;
}

vector<uint32_t> all_qks(const Digraph& g) {
    int n = g.n;
    uint32_t all = (1u<<n) - 1;
    vector<uint32_t> qks;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t banned) {
        if (idx == n) {
            if (Q == 0) return;
            uint32_t cov1 = Q, t = Q;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; cov1 |= g.out[u]; }
            uint32_t cov2 = cov1; t = cov1;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; cov2 |= g.out[u]; }
            if (cov2 == all) qks.push_back(Q);
            return;
        }
        dfs(idx + 1, Q, banned);
        if (!(banned & (1u<<idx))) {
            dfs(idx + 1, Q | (1u<<idx), banned | g.out[idx] | g.in[idx] | (1u<<idx));
        }
    };
    dfs(0, 0, 0);
    return qks;
}

// Test: given Q1 = (K1 \ N+(K2)) u K2 on 2-acyclic, does there ALWAYS exist Q2 disjoint from Q1
// with N+[Q1] u N+[Q2] = V? Also check if K1_drop <= Q2 works!
void test_q1_to_q2(int n, int k, bool dig, int trials, uint32_t seed) {
    mt19937 rng(seed);
    int tested = 0, fail_q2_exists = 0, fail_k1drop_in_q2 = 0, fail_swap_order = 0;
    uint32_t all = (1u<<n) - 1;
    uint32_t A1 = (1u<<k) - 1;
    uint32_t A2 = all ^ A1;
    for (int tr = 0; tr < trials; tr++) {
        Digraph g(n);
        for (int u = 0; u < k; u++)
            for (int v = u + 1; v < k; v++) if (rng() % 2) g.add(u, v);
        for (int u = k; u < n; u++)
            for (int v = u + 1; v < n; v++) if (rng() % 2) g.add(u, v);
        for (int u = 0; u < k; u++)
            for (int v = k; v < n; v++) {
                int rv = rng() % (dig ? 4 : 3);
                if (rv == 1) g.add(u, v);
                else if (rv == 2) g.add(v, u);
                else if (rv == 3) { g.add(u, v); g.add(v, u); }
            }
        bool sf = true;
        for (int v = 0; v < n; v++) if (g.in[v] == 0) { sf = false; break; }
        if (!sf) continue;
        tested++;
        uint32_t K1 = acyclic_out_kernel(g, A1);
        uint32_t NK1 = 0;
        for (int u = 0; u < n; u++) if (K1 & (1u<<u)) NK1 |= g.out[u];
        uint32_t K2 = acyclic_out_kernel(g, A2 & ~NK1);
        uint32_t NK2 = 0;
        for (int u = 0; u < n; u++) if (K2 & (1u<<u)) NK2 |= g.out[u];
        uint32_t Q1 = (K1 & ~NK2) | K2;
        uint32_t K1drop = K1 & NK2;
        uint32_t NpQ1 = Q1;
        for (int u = 0; u < n; u++) if (Q1 & (1u<<u)) NpQ1 |= g.out[u];

        // Also try building Q1_swap (A2 first, then A1)
        uint32_t L2 = acyclic_out_kernel(g, A2);
        uint32_t NL2 = 0;
        for (int u = 0; u < n; u++) if (L2 & (1u<<u)) NL2 |= g.out[u];
        uint32_t L1 = acyclic_out_kernel(g, A1 & ~NL2);
        uint32_t NL1 = 0;
        for (int u = 0; u < n; u++) if (L1 & (1u<<u)) NL1 |= g.out[u];
        uint32_t Qswap = (L2 & ~NL1) | L1;
        uint32_t NpQswap = Qswap;
        for (int u = 0; u < n; u++) if (Qswap & (1u<<u)) NpQswap |= g.out[u];
        if ((Q1 & Qswap) != 0 || (NpQ1 | NpQswap) != all) fail_swap_order++;

        auto qks = all_qks(g);
        bool ok_q2 = false, ok_k1drop = false;
        for (uint32_t Q2 : qks) {
            if (Q1 & Q2) continue;
            uint32_t NpQ2 = Q2;
            for (int u = 0; u < n; u++) if (Q2 & (1u<<u)) NpQ2 |= g.out[u];
            if ((NpQ1 | NpQ2) == all) {
                ok_q2 = true;
                if ((Q2 & K1drop) == K1drop) ok_k1drop = true;
            }
        }
        if (!ok_q2) fail_q2_exists++;
        if (!ok_k1drop) fail_k1drop_in_q2++;
    }
    cout << "2-ACYCLIC Q1->Q2 n=" << n << " dig=" << dig << " tested=" << tested
         << " fail_q2=" << fail_q2_exists
         << " fail_k1drop_in_q2=" << fail_k1drop_in_q2
         << " fail_swap=" << fail_swap_order << "\n";
}

// Also test SA on b_max=1 Delta^+<=3 trying to break argmin_W (|S|-d+) or ANY v in W!
void sa_bmax1_dplus3(int nw, int nz, bool oriented, int restarts, int steps, uint32_t seed) {
    mt19937 rng(seed);
    int n = nw + nz;
    int best_argmin_m = 999, best_max_m = 999;
    for (int r = 0; r < restarts; r++) {
        Digraph g(n);
        bool init_ok = false;
        for (int tries = 0; tries < 2000; tries++) {
            g = Digraph(n);
            for (int u = 0; u < nw; u++) {
                int a = 2 + (rng() % 2);
                int b = (a == 2 && nz > 0) ? (rng() % 2) : 0;
                vector<int> cand;
                for (int v = 0; v < nw; v++) if (v != u && (!oriented || !g.has(v, u))) cand.push_back(v);
                if ((int)cand.size() < a) goto retry;
                shuffle(cand.begin(), cand.end(), rng);
                for (int i = 0; i < a; i++) g.add(u, cand[i]);
                if (b == 1) g.add(u, nw + (rng() % nz));
            }
            init_ok = true;
            for (int v = 0; v < n; v++) if (g.in[v] == 0) { init_ok = false; break; }
            if (init_ok) break;
            retry:;
        }
        if (!init_ok) continue;
        auto eval_all = [&](const Digraph& h) -> pair<int,int> {
            int min_d = 999, max_m = -999;
            vector<int> ds(nw), ms(nw);
            for (int v = 0; v < nw; v++) {
                uint32_t Np = h.out[v], Npc = Np | (1u<<v), S = 0;
                for (int u = 0; u < n; u++) {
                    if (Npc & (1u<<u)) continue;
                    if (h.in[u] != 0 && (h.in[u] & ~Np) == 0) S |= (1u<<u);
                }
                uint32_t NS = 0, tmp = S;
                while (tmp) { int s = __builtin_ctz(tmp); tmp &= tmp - 1; NS |= h.out[s]; }
                uint32_t T = NS & ~(Npc | S);
                bool vin = (NS >> v) & 1u;
                int d = __builtin_popcount(S) - h.dp(v);
                int m = __builtin_popcount(T) - d - 1 + (vin ? 2 : 0);
                ds[v] = d; ms[v] = m;
                min_d = min(min_d, d);
                max_m = max(max_m, m);
            }
            int best_at_min = -999;
            for (int v = 0; v < nw; v++) if (ds[v] == min_d) best_at_min = max(best_at_min, ms[v]);
            return {best_at_min, max_m};
        };
        auto cur = eval_all(g);
        best_argmin_m = min(best_argmin_m, cur.first);
        best_max_m = min(best_max_m, cur.second);
        for (int st = 0; st < steps; st++) {
            Digraph h = g;
            int u = rng() % nw;
            // Rewire one non-sink arc or toggle sink arc
            int op = rng() % 3;
            uint32_t wmask = (1u<<nw) - 1;
            uint32_t zmask = ((1u<<n) - 1) ^ wmask;
            int a = __builtin_popcount(h.out[u] & wmask);
            int b = __builtin_popcount(h.out[u] & zmask);
            if (op == 0) {
                vector<int> outs, nonouts;
                for (int v = 0; v < nw; v++) if (v != u) {
                    if (h.has(u, v)) outs.push_back(v);
                    else if (!oriented || !h.has(v, u)) nonouts.push_back(v);
                }
                if (outs.empty() || nonouts.empty()) continue;
                h.rem(u, outs[rng()%outs.size()]);
                h.add(u, nonouts[rng()%nonouts.size()]);
            } else if (op == 1 && b == 1) {
                int z = __builtin_ctz(h.out[u] & zmask);
                h.rem(u, z);
                h.add(u, nw + (rng() % nz));
            } else if (op == 2 && a == 2 && b == 0 && nz > 0) {
                h.add(u, nw + (rng() % nz));
            } else if (op == 2 && a == 2 && b == 1) {
                int z = __builtin_ctz(h.out[u] & zmask);
                h.rem(u, z);
            } else continue;
            bool ok = true;
            for (int v = 0; v < n; v++) if (h.in[v] == 0) { ok = false; break; }
            if (!ok) continue;
            auto nxt = eval_all(h);
            int sc_cur = cur.first * 10 + cur.second;
            int sc_nxt = nxt.first * 10 + nxt.second;
            double T = max(0.2, 3.0 * (1.0 - (double)st / steps));
            if (sc_nxt <= sc_cur || uniform_real_distribution<>(0,1)(rng) < exp((sc_cur - sc_nxt)/T)) {
                g = h; cur = nxt;
                best_argmin_m = min(best_argmin_m, cur.first);
                best_max_m = min(best_max_m, cur.second);
            }
        }
    }
    cout << "SA b_max=1 Delta+<=3 " << (oriented?"ORI":"DIG") << " nw=" << nw << " nz=" << nz
         << " best_argmin_m=" << best_argmin_m << " best_max_m=" << best_max_m << "\n";
}

int main() {
    for (int n : {6, 7, 8, 9, 10}) {
        test_q1_to_q2(n, n/2, false, 3000, 100 + n);
        test_q1_to_q2(n, n/2, true,  3000, 200 + n);
    }
    for (int nw : {7, 9, 11}) {
        sa_bmax1_dplus3(nw, 2, true,  20, 2500, 300 + nw);
        sa_bmax1_dplus3(nw, 2, false, 20, 2500, 400 + nw);
    }
    return 0;
}
