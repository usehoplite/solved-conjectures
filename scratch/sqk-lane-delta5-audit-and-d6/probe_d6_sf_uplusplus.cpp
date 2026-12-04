#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (!in[i]) return false;
        return true;
    }
    bool sink_free() const {
        for (int i = 0; i < n; i++) if (!out[i]) return false;
        return true;
    }
};

int greedy_rep(const Digraph& D, uint64_t S_pool, uint64_t r1, uint64_t r2) {
    int k = 0;
    int sv[64];
    uint64_t c1[64], c2[64];
    for (uint64_t m = S_pool; m; m &= m - 1) {
        int s = __builtin_ctzll(m);
        sv[k] = s;
        c1[k] = D.out[s] & r1;
        uint64_t n2 = (1ULL << s);
        for (uint64_t o = D.out[s]; o; o &= o - 1) n2 |= D.out[__builtin_ctzll(o)];
        c2[k] = n2 & r2;
        k++;
    }
    int cnt = 0;
    while (r1 || r2) {
        int best = -1, bg = 0;
        for (int i = 0; i < k; i++) {
            int g = __builtin_popcountll(c1[i] & r1) + __builtin_popcountll(c2[i] & r2);
            if (g > bg) { bg = g; best = i; }
        }
        if (best == -1) return 100000;
        cnt++;
        r1 &= ~c1[best];
        r2 &= ~c2[best];
    }
    return cnt;
}

int single_upp(const Digraph& D, int v) {
    uint64_t np = (1ULL << v) | D.out[v];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++)
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t T = nS & ~(np | S);
    int U_sz = __builtin_popcountll(np | S | T);
    int a1 = ((nS >> v) & 1ULL) ? 0 : 1;
    int m_in = U_sz - 2 * greedy_rep(D, S, T, S);
    int m_out = (a1 == 0)
        ? (U_sz - 2 * greedy_rep(D, S, T | (1ULL << v), S))
        : (U_sz - 2 * (1 + greedy_rep(D, S, T, 0)));
    return min(m_in, m_out);
}

int arc_upp(const Digraph& D, int u, int x1) {
    uint64_t np = (1ULL << u) | D.out[u] | D.out[x1];
    uint64_t S = 0;
    for (int w = 0; w < D.n; w++)
        if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
    uint64_t nS = 0;
    for (uint64_t m = S; m; m &= m - 1) nS |= D.out[__builtin_ctzll(m)];
    uint64_t T = nS & ~(np | S);
    int U_sz = __builtin_popcountll(np | S | T);
    int au = ((nS >> u) & 1ULL) ? 0 : 1;
    int ax = ((nS >> x1) & 1ULL) ? 0 : 1;
    uint64_t S1 = 0, S2 = 0;
    for (uint64_t m = S; m; m &= m - 1) {
        int s = __builtin_ctzll(m);
        if ((D.in[s] & D.out[x1]) == 0) S1 |= (1ULL << s);
        if ((D.in[s] & D.out[u]) == 0) S2 |= (1ULL << s);
    }
    int m11 = U_sz - 2 * greedy_rep(D, S, T, S);
    int m10 = (ax == 0) ? (U_sz - 2 * greedy_rep(D, S, T | (1ULL << x1), S))
                        : (U_sz - 2 * (1 + greedy_rep(D, S, T, S1)));
    int m01 = (au == 0) ? (U_sz - 2 * greedy_rep(D, S, T | (1ULL << u), S))
                        : (U_sz - 2 * (1 + greedy_rep(D, S, T, S2)));
    int m00;
    if (au == 1) m00 = U_sz - 2 * (1 + greedy_rep(D, S, T, S2));
    else if (ax == 0) m00 = U_sz - 2 * greedy_rep(D, S, T | (1ULL << u) | (1ULL << x1), S);
    else m00 = U_sz - 2 * (1 + greedy_rep(D, S, T | (1ULL << u), S1));
    return min({m11, m10, m01, m00});
}

// Test sink-free Cay(Z_12, {1,3,7}) + 3 partners per hub where partners go to a SINGLE shared partner-target
// Wait: to prevent target from having good U++, make the partner-targets a second copy of hubs?
// Let's test: 12 hubs in Cay(Z_12, {1,3,7}), each has 3 partners p(u,0..2).
// Try partner of u -> u + step (mod 12) for EVERY step in 0..11!
int main() {
    cout << "=== Sink-free Cay(Z_12, {1,3,7}) + 3 partners (p(u,j) -> u + step) ===\n";
    for (int step = 0; step < 12; step++) {
        if (step == 0 || step == 1 || step == 3 || step == 7) continue; // keep oriented
        Digraph D(48);
        for (int u = 0; u < 12; u++) {
            for (int st : {1, 3, 7}) D.add_arc(u, (u + st) % 12);
            for (int j = 0; j < 3; j++) {
                int p = 12 + 3 * u + j;
                D.add_arc(u, p);
                D.add_arc(p, (u + step) % 12);
            }
        }
        int b_upp = -1e9, b_aupp = -1e9;
        for (int v = 0; v < 48; v++) {
            b_upp = max(b_upp, single_upp(D, v));
            for (uint64_t m = D.out[v]; m; m &= m - 1)
                b_aupp = max(b_aupp, arc_upp(D, v, __builtin_ctzll(m)));
        }
        cout << "  step=" << setw(2) << step << ": max_U++=" << setw(3) << b_upp
             << " max_ArcU++=" << setw(3) << b_aupp << "\n";
    }

    // Also test: partner of u -> (u % 4) (Wait: then only 4 targets, but those 4 hubs have high in-degree, fine for Delta+<=6!)
    // Wait: if partner of u -> (u % 2) or (u % 3), check!
    cout << "\n=== Sink-free Cay(Z_12, {1,3,7}) + 3 partners -> (u % k) ===\n";
    for (int k : {1, 2, 3, 4, 6}) {
        Digraph D(48);
        for (int u = 0; u < 12; u++) {
            for (int st : {1, 3, 7}) D.add_arc(u, (u + st) % 12);
            for (int j = 0; j < 3; j++) {
                int p = 12 + 3 * u + j;
                D.add_arc(u, p);
                int tgt = u % k;
                if (tgt == u) tgt = (u + 2) % 12;
                D.add_arc(p, tgt);
            }
        }
        int b_upp = -1e9, b_aupp = -1e9;
        for (int v = 0; v < 48; v++) {
            b_upp = max(b_upp, single_upp(D, v));
            for (uint64_t m = D.out[v]; m; m &= m - 1)
                b_aupp = max(b_aupp, arc_upp(D, v, __builtin_ctzll(m)));
        }
        cout << "  mod k=" << k << ": max_U++=" << setw(3) << b_upp
             << " max_ArcU++=" << setw(3) << b_aupp << "\n";
    }

    // Test 2-step partner-hubs: partner p(u, j) -> {12 + ...}? No, test SA on sink-free Delta^+<=6!
    cout << "\n=== SA on Sink-Free Delta^+ <= 6 (seeking max_U++ < 0) ===\n";
    mt19937_64 rng(424242ULL);
    for (int digons = 0; digons <= 1; digons++) {
        int best_upp = 100;
        for (int r = 0; r < 100; r++) {
            int n = 14 + (r % 26);
            Digraph D(n);
            for (int v = 0; v < n; v++) D.add_arc(v, (v + 1) % n);
            for (int u = 0; u < n; u++) {
                int tgt = 2 + (rng() % 5);
                for (int t = 0; t < 25 && D.d_out(u) < tgt; t++) {
                    int v = rng() % n;
                    if (v == u || D.has_arc(u, v)) continue;
                    if (!digons && D.has_arc(v, u)) continue;
                    D.add_arc(u, v);
                }
            }
            auto eval_upp = [&](const Digraph& G) -> pair<int, double> {
                int mx = -100, cnt = 0;
                for (int v = 0; v < G.n; v++) {
                    int m = single_upp(G, v);
                    if (m > mx) { mx = m; cnt = 1; }
                    else if (m == mx) cnt++;
                }
                return {mx, mx * 100.0 + cnt * 0.5};
            };
            auto [cm, cs] = eval_upp(D);
            best_upp = min(best_upp, cm);
            for (int step = 0; step < 3000; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool had = D.has_arc(u, v);
                if (had) {
                    if (D.d_in(v) <= 1 || D.d_out(u) <= 1) continue;
                    D.del_arc(u, v);
                } else {
                    if (D.d_out(u) >= 6) continue;
                    if (!digons && D.has_arc(v, u)) continue;
                    D.add_arc(u, v);
                }
                auto [nm, ns] = eval_upp(D);
                best_upp = min(best_upp, nm);
                double temp = 1.5 * (1.0 - (double)step / 3000.0) + 0.05;
                if (ns <= cs || exp((cs - ns) / temp) > (double)(rng() % 1000000) / 1e6) {
                    cm = nm; cs = ns;
                } else {
                    if (had) D.add_arc(u, v);
                    else D.del_arc(u, v);
                }
            }
        }
        cout << (digons ? "  digons_sf" : "  ori_sf   ") << ": min max_U++ = " << best_upp << "\n";
    }
    return 0;
}
