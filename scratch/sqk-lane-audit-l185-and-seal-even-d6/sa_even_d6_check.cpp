#include <bits/stdc++.h>
using namespace std;

// Oriented digraph on n <= 64 vertices using uint64_t bitmasks
struct Digraph {
    int n;
    uint64_t out[64], in[64];
};

int eval_score(const Digraph &G) {
    int n = G.n;
    uint64_t S[64], U[64];
    int deg[64], Ssz[64], Usz[64];
    int pen = 0;
    for (int v = 0; v < n; ++v) {
        deg[v] = __builtin_popcountll(G.out[v]);
        if (deg[v] < 3) pen += (3 - deg[v]) * 20;
        if (deg[v] > 6) pen += (deg[v] - 6) * 20;
        if (G.in[v] == 0) pen += 30;
        uint64_t Np = G.out[v] | (1ULL << v);
        uint64_t Sv = 0;
        for (int u = 0; u < n; ++u) {
            if (!((Np >> u) & 1ULL) && G.in[u] != 0 && (G.in[u] & ~Np) == 0) {
                Sv |= (1ULL << u);
            }
        }
        S[v] = Sv;
        Ssz[v] = __builtin_popcountll(Sv);
        uint64_t Uv = 0;
        uint64_t tmp = Sv;
        while (tmp) {
            int s = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            Uv |= (G.out[s] & ~Np);
        }
        U[v] = Uv;
        Usz[v] = __builtin_popcountll(Uv);
        // Theorem 3.B (even n, e=1): |U(v)| <= |S(v)| - d+(v) - 3
        int def3b = Usz[v] - (Ssz[v] - deg[v] - 3);
        if (def3b > 0) pen += def3b * 2;
    }
    // Super-Sharpened Theorem 1.1+ (even n, e=1):
    // |S(v)| >= 2 d+(s) + 5 + Delta_free(v,s) + |S(s) cap S(v)|
    for (int v = 0; v < n; ++v) {
        uint64_t Np_v = G.out[v] | (1ULL << v);
        uint64_t tmp = S[v];
        if (!tmp) { pen += 15; continue; }
        while (tmp) {
            int s = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            uint64_t cov_s = G.out[s] | (1ULL << s) | S[s];
            int df = __builtin_popcountll(Np_v & ~cov_s);
            int inter = __builtin_popcountll(S[s] & S[v]);
            int need = 2 * deg[s] + 5 + df + inter;
            if (Ssz[v] < need) pen += (need - Ssz[v]);
        }
    }
    // Lemma B1 (no dominated vertices: in[x]==in[y] && (out[x] & ~out[y])==0)
    for (int x = 0; x < n; ++x) {
        for (int y = x + 1; y < n; ++y) {
            if (G.in[x] == G.in[y]) {
                if ((G.out[x] & ~G.out[y]) == 0 || (G.out[y] & ~G.out[x]) == 0) {
                    pen += 3;
                }
            }
        }
    }
    return pen;
}

int main() {
    mt19937_64 rng(1872026);
    vector<int> ns = {24, 30, 36, 48};
    for (int n : ns) {
        Digraph G;
        G.n = n;
        for (int i = 0; i < n; ++i) G.out[i] = G.in[i] = 0;
        // Init oriented with out-degree 4..6
        for (int i = 0; i < n; ++i) {
            for (int k = 1; k <= 5; ++k) {
                int j = (i + k) % n;
                if (!((G.out[j] >> i) & 1ULL)) {
                    G.out[i] |= (1ULL << j);
                    G.in[j] |= (1ULL << i);
                }
            }
        }
        int cur = eval_score(G);
        int best = cur;
        int steps = 15000;
        for (int st = 0; st < steps && best > 0; ++st) {
            double T = 6.0 * pow(0.02, (double)st / steps);
            int u = rng() % n;
            int v = rng() % n;
            if (u == v) continue;
            bool has_uv = (G.out[u] >> v) & 1ULL;
            bool has_vu = (G.out[v] >> u) & 1ULL;
            int mode = 0; // 0: toggle uv, 1: flip uv<->vu
            if (has_uv) {
                if (__builtin_popcountll(G.out[u]) <= 3) continue;
                G.out[u] ^= (1ULL << v);
                G.in[v] ^= (1ULL << u);
                mode = 0;
            } else if (has_vu) {
                if (__builtin_popcountll(G.out[v]) <= 3 || __builtin_popcountll(G.out[u]) >= 6) continue;
                G.out[v] ^= (1ULL << u); G.in[u] ^= (1ULL << v);
                G.out[u] |= (1ULL << v); G.in[v] |= (1ULL << u);
                mode = 1;
            } else {
                if (__builtin_popcountll(G.out[u]) >= 6) continue;
                G.out[u] |= (1ULL << v);
                G.in[v] |= (1ULL << u);
                mode = 2;
            }
            int nxt = eval_score(G);
            int diff = nxt - cur;
            if (diff <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-diff / T)) {
                cur = nxt;
                if (cur < best) best = cur;
            } else {
                // revert
                if (mode == 0) {
                    G.out[u] |= (1ULL << v); G.in[v] |= (1ULL << u);
                } else if (mode == 1) {
                    G.out[u] ^= (1ULL << v); G.in[v] ^= (1ULL << u);
                    G.out[v] |= (1ULL << u); G.in[u] |= (1ULL << v);
                } else {
                    G.out[u] ^= (1ULL << v); G.in[v] ^= (1ULL << u);
                }
            }
        }
        cout << "n=" << n << " steps=" << steps << " best_pen=" << best << "\n";
    }
    return 0;
}
