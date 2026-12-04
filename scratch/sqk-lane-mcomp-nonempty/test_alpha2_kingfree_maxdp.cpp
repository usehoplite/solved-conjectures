#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], all_mask;
    void init(int N) {
        n = N; all_mask = (1u << N) - 1u;
        for (int i = 0; i < N; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

inline uint32_t npp_vertex(const Digraph &D, int u) {
    uint32_t r = (1u << u) | D.out[u], o = D.out[u];
    while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= D.out[v]; }
    return r;
}

inline uint32_t nmm_vertex(const Digraph &D, int b) {
    uint32_t r = (1u << b) | D.in[b], i = D.in[b];
    while (i) { int v = __builtin_ctz(i); i &= i - 1; r |= D.in[v]; }
    return r;
}

inline bool is_qk_induced(const Digraph &D, uint32_t sub, uint32_t S) {
    uint32_t cov = S, x = S;
    while (x) {
        int v = __builtin_ctz(x); x &= x - 1;
        uint32_t o1 = D.out[v] & sub; cov |= o1;
        uint32_t y = o1;
        while (y) { int w = __builtin_ctz(y); y &= y - 1; cov |= (D.out[w] & sub); }
    }
    return (cov & sub) == sub;
}

bool has_alpha_le_2(const Digraph &D) {
    uint32_t nonadj[32];
    for (int i = 0; i < D.n; ++i) nonadj[i] = D.all_mask & ~((1u << i) | D.out[i] | D.in[i]);
    for (int i = 0; i < D.n; ++i) {
        uint32_t m = nonadj[i] & ~((1u << (i + 1)) - 1u);
        while (m) {
            int j = __builtin_ctz(m); m &= m - 1;
            if (nonadj[i] & nonadj[j] & ~((1u << (j + 1)) - 1u)) return false;
        }
    }
    return true;
}

bool valid_seed_alpha2(const Digraph &D, int u, const uint32_t *nmm) {
    uint32_t B = D.in[u] & ~npp_vertex(D, u);
    if (B == 0) return true;
    uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
    if (M == 0) return false;
    uint32_t t = M;
    while (t) {
        int v = __builtin_ctz(t); t &= t - 1;
        if (!is_qk_induced(D, M, 1u << v)) continue;
        bool ok = true;
        uint32_t bt = B;
        while (bt) {
            int b = __builtin_ctz(bt); bt &= bt - 1;
            if (((1u << v) & nmm[b]) == 0) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}

int main() {
    mt19937_64 rng(202612045ULL);
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };

    // Attack: king-free alpha(D)<=2 where vertex 0 has max d+(0) AND fails M-Completion!
    for (int dig = 0; dig <= 1; ++dig) {
        for (int n : {8, 10, 12, 14, 16}) {
            bool found = false;
            Digraph bestD;
            for (int r = 0; r < 30 && !found; ++r) {
                Digraph D; D.init(n);
                int split = n / 2;
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        bool same = (i < split) == (j < split);
                        if (same || rand_real() < 0.45) {
                            if (dig && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                            else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                    }
                auto eval = [&](const Digraph &G, bool &hit) -> double {
                    uint32_t nmm[32];
                    for (int b = 0; b < G.n; ++b) nmm[b] = nmm_vertex(G, b);
                    int kings = 0;
                    int d0 = __builtin_popcount(G.out[0]);
                    int deg_pen = 0;
                    for (int v = 0; v < G.n; ++v) {
                        if (npp_vertex(G, v) == G.all_mask) kings++;
                        int dv = __builtin_popcount(G.out[v]);
                        if (dv > d0) deg_pen += (dv - d0);
                    }
                    bool ok0 = valid_seed_alpha2(G, 0, nmm);
                    hit = (kings == 0 && deg_pen == 0 && !ok0);
                    int b0 = __builtin_popcount(G.in[0] & ~npp_vertex(G, 0));
                    return 80.0 * kings + 40.0 * deg_pen + (ok0 ? 100.0 : 0.0) + (b0 < 2 ? 20.0 * (2 - b0) : 0.0);
                };
                bool hit = false;
                double curE = eval(D, hit);
                if (hit) { found = true; bestD = D; break; }
                for (int s = 0; s < 3000; ++s) {
                    double T = 20.0 * pow(0.01, (double)s / 3000);
                    int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    int mode = dig ? (rng() % 4) : (rng() % 3);
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (mode == 1) D.add_arc(u, v);
                    else if (mode == 2) D.add_arc(v, u);
                    else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                    if (mode == 0 && !has_alpha_le_2(D)) {
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                        continue;
                    }
                    bool h2 = false;
                    double nxtE = eval(D, h2);
                    if (h2) { found = true; bestD = D; break; }
                    if (nxtE <= curE || rand_real() < exp(-(nxtE - curE) / T)) curE = nxtE;
                    else { D.del_arc(u, v); D.del_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
                }
            }
            cout << (dig ? "[dig] " : "[ori] ") << "kingfree alpha<=2 max d+ n=" << n
                 << (found ? " FOUND FAIL!" : " NO FAIL") << "\n";
            if (found) {
                cout << "  adj=[";
                for (int i = 0; i < n; ++i) { if (i) cout << ","; cout << bestD.out[i]; }
                cout << "]\n";
            }
        }
    }
    return 0;
}
