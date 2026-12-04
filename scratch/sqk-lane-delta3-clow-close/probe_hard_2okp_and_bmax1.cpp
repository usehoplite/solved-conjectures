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

// Part 1: Hard SA on 2-OKP (2-bipartite and 2-acyclic, dense & sparse) for 2-disjoint-QK N+-cover!
void sa_2okp_hard(int n, int k, bool use_bip, bool dig, int restarts, int steps, uint32_t seed) {
    mt19937 rng(seed);
    int best_pairs = 999999;
    Digraph best_g;
    int m1 = k / 2, m2 = k + (n - k) / 2;
    for (int r = 0; r < restarts; r++) {
        Digraph g(n);
        for (int tries = 0; tries < 200; tries++) {
            g = Digraph(n);
            auto fill = [&](int L, int M, int R) {
                if (!use_bip) {
                    for (int u = L; u < R; u++)
                        for (int v = u + 1; v < R; v++) if (rng() % 2) g.add(u, v);
                } else {
                    for (int u = L; u < M; u++)
                        for (int v = M; v < R; v++) {
                            int rv = rng() % (dig ? 4 : 3);
                            if (rv == 1) g.add(u, v);
                            else if (rv == 2) g.add(v, u);
                            else if (rv == 3) { g.add(u, v); g.add(v, u); }
                        }
                }
            };
            fill(0, m1, k);
            fill(k, m2, n);
            for (int u = 0; u < k; u++)
                for (int v = k; v < n; v++) {
                    int rv = rng() % (dig ? 4 : 3);
                    if (rv == 1) g.add(u, v);
                    else if (rv == 2) g.add(v, u);
                    else if (rv == 3) { g.add(u, v); g.add(v, u); }
                }
            bool sf = true;
            for (int v = 0; v < n; v++) if (g.in[v] == 0) sf = false;
            if (sf) break;
        }
        bool sf = true;
        for (int v = 0; v < n; v++) if (g.in[v] == 0) sf = false;
        if (!sf) continue;

        auto count_pairs = [&](const Digraph& h) -> int {
            auto qks = all_qks(h);
            uint32_t all = (1u<<n) - 1;
            vector<uint32_t> np(qks.size());
            for (size_t i = 0; i < qks.size(); i++) {
                uint32_t c = qks[i], t = qks[i];
                while (t) { int u = __builtin_ctz(t); t &= t - 1; c |= h.out[u]; }
                np[i] = c;
            }
            int cnt = 0;
            for (size_t i = 0; i < qks.size(); i++)
                for (size_t j = i + 1; j < qks.size(); j++)
                    if ((qks[i] & qks[j]) == 0 && (np[i] | np[j]) == all) cnt++;
            return cnt;
        };

        int cur = count_pairs(g);
        if (cur < best_pairs) { best_pairs = cur; best_g = g; }
        for (int st = 0; st < steps && best_pairs > 0; st++) {
            Digraph h = g;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool p1 = (u < k), p2 = (v < k);
            if (p1 == p2) {
                if (!use_bip) {
                    if (u > v) swap(u, v);
                    if (h.has(u, v)) h.rem(u, v); else h.add(u, v);
                } else {
                    int mid = p1 ? m1 : m2;
                    if ((u < mid) == (v < mid)) continue;
                    if (!dig) {
                        int rv = rng() % 3;
                        h.rem(u, v); h.rem(v, u);
                        if (rv == 1) h.add(u, v);
                        else if (rv == 2) h.add(v, u);
                    } else {
                        if (h.has(u, v)) h.rem(u, v); else h.add(u, v);
                    }
                }
            } else {
                if (!dig) {
                    int rv = rng() % 3;
                    h.rem(u, v); h.rem(v, u);
                    if (rv == 1) h.add(u, v);
                    else if (rv == 2) h.add(v, u);
                } else {
                    if (h.has(u, v)) h.rem(u, v); else h.add(u, v);
                }
            }
            bool ok = true;
            for (int w = 0; w < n; w++) if (h.in[w] == 0) { ok = false; break; }
            if (!ok) continue;
            int nxt = count_pairs(h);
            double T = max(0.3, 3.0 * (1.0 - (double)st / steps));
            if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt)/T)) {
                g = h; cur = nxt;
                if (cur < best_pairs) { best_pairs = cur; best_g = g; }
            }
        }
    }
    cout << "SA " << (use_bip ? "2-BIP" : "2-ACYC") << " n=" << n << " k=" << k << " dig=" << dig
         << " min_disj_pairs=" << best_pairs << "\n";
    if (best_pairs == 0 && best_g.n > 0) {
        cout << "  !!! COUNTEREXAMPLE TO 2-DISJOINT-QK N+-COVER ON 2-OKP !!!\n";
        for (int u = 0; u < best_g.n; u++) {
            cout << "    " << u << ":";
            for (int v = 0; v < best_g.n; v++) if (best_g.has(u, v)) cout << " " << v;
            cout << "\n";
        }
    }
}

// Part 2: Specifically test b_max=1 Delta^+<=3 with nz = nw (1 private sink per non-sink or subset)
// targeting Delta* = 0!
void test_bmax1_delta0(int nw, int nz, bool oriented, int restarts, int steps, uint32_t seed) {
    mt19937 rng(seed);
    int n = nw + nz;
    int best_argmin_m = 999, best_max_m = 999;
    Digraph best_g;
    for (int r = 0; r < restarts; r++) {
        Digraph g(n);
        bool ok = false;
        for (int tries = 0; tries < 500; tries++) {
            g = Digraph(n);
            for (int u = 0; u < nw; u++) {
                int a = 2 + (rng() % 2);
                int b = (a == 2 && u < nz) ? 1 : 0;
                vector<int> cand;
                for (int v = 0; v < nw; v++) if (v != u && (!oriented || !g.has(v, u))) cand.push_back(v);
                if ((int)cand.size() < a) goto retry;
                shuffle(cand.begin(), cand.end(), rng);
                for (int i = 0; i < a; i++) g.add(u, cand[i]);
                if (b == 1) g.add(u, nw + u);
            }
            ok = true;
            for (int v = 0; v < n; v++) if (g.in[v] == 0) { ok = false; break; }
            if (ok) break;
            retry:;
        }
        if (!ok) continue;
        auto eval = [&](const Digraph& h) -> tuple<int,int,int> {
            int min_d = 999, max_m = -999, sum_neg_d = 0;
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
                if (d < 0) sum_neg_d += (-d);
            }
            int best_at_min = -999;
            for (int v = 0; v < nw; v++) if (ds[v] == min_d) best_at_min = max(best_at_min, ms[v]);
            return {sum_neg_d, best_at_min, max_m};
        };
        auto cur = eval(g);
        if (get<1>(cur) < best_argmin_m) { best_argmin_m = get<1>(cur); best_g = g; }
        best_max_m = min(best_max_m, get<2>(cur));
        uint32_t wmask = (1u<<nw) - 1;
        for (int st = 0; st < steps; st++) {
            Digraph h = g;
            int u = rng() % nw;
            int a = __builtin_popcount(h.out[u] & wmask);
            int b = __builtin_popcount(h.out[u] & ~wmask);
            int op = rng() % 3;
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
                int z = __builtin_ctz(h.out[u] & ~wmask);
                h.rem(u, z);
                h.add(u, nw + (rng() % nz));
            } else if (op == 2 && a == 2 && b == 0) {
                h.add(u, nw + (rng() % nz));
            } else if (op == 2 && a == 2 && b == 1) {
                int z = __builtin_ctz(h.out[u] & ~wmask);
                h.rem(u, z);
            } else continue;
            bool valid = true;
            for (int v = 0; v < n; v++) if (h.in[v] == 0) { valid = false; break; }
            if (!valid) continue;
            auto nxt = eval(h);
            int sc_cur = get<0>(cur) * 20 + get<1>(cur) * 5 + get<2>(cur);
            int sc_nxt = get<0>(nxt) * 20 + get<1>(nxt) * 5 + get<2>(nxt);
            double T = max(0.2, 3.0 * (1.0 - (double)st / steps));
            if (sc_nxt <= sc_cur || uniform_real_distribution<>(0,1)(rng) < exp((sc_cur - sc_nxt)/T)) {
                g = h; cur = nxt;
                if (get<1>(cur) < best_argmin_m) { best_argmin_m = get<1>(cur); best_g = g; }
                best_max_m = min(best_max_m, get<2>(cur));
            }
        }
    }
    cout << "b_max=1 Delta*=0 SA " << (oriented?"ORI":"DIG") << " nw=" << nw << " nz=" << nz
         << " best_argmin_m=" << best_argmin_m << " best_max_m=" << best_max_m << "\n";
    if (best_argmin_m < 0 && best_g.n > 0) {
        cout << "  !!! COUNTEREXAMPLE TO ARGMIN ON b_max=1 !!!\n";
        for (int u = 0; u < best_g.n; u++) {
            cout << "    " << u << (u>=nw?"(Z)":"(W)") << ":";
            for (int v = 0; v < best_g.n; v++) if (best_g.has(u, v)) cout << " " << v;
            cout << "\n";
        }
    }
}

int main() {
    for (int n : {8, 9, 10, 11}) {
        sa_2okp_hard(n, n/2, true,  false, 12, 1500, 100 + n);
        sa_2okp_hard(n, n/2, true,  true,  12, 1500, 200 + n);
        sa_2okp_hard(n, n/2, false, false, 12, 1500, 300 + n);
    }
    for (int nw : {6, 8, 10}) {
        test_bmax1_delta0(nw, nw/2, true,  20, 3000, 400 + nw);
        test_bmax1_delta0(nw, nw/2, false, 20, 3000, 500 + nw);
        test_bmax1_delta0(nw, nw,   true,  20, 3000, 600 + nw);
        test_bmax1_delta0(nw, nw,   false, 20, 3000, 700 + nw);
    }
    return 0;
}
