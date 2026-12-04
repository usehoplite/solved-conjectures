#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], all_mask;
    void init(int N) {
        n = N;
        all_mask = (N == 32) ? ~0u : ((1u << N) - 1u);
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
        uint32_t o1 = D.out[v] & sub;
        cov |= o1;
        uint32_t y = o1;
        while (y) { int w = __builtin_ctz(y); y &= y - 1; cov |= (D.out[w] & sub); }
    }
    return (cov & sub) == sub;
}

struct CheckRes { int valid_cnt, total_cnt, bcnt; bool capped; };

void dfs_qks(const Digraph &D, uint32_t sub, uint32_t cur, uint32_t avail,
             const uint32_t *nmm_B, int bcnt, CheckRes &res, int cap) {
    if (res.total_cnt >= cap) { res.capped = true; return; }
    if (avail == 0) {
        if (is_qk_induced(D, sub, cur)) {
            res.total_cnt++;
            bool ok = true;
            for (int i = 0; i < bcnt; ++i) if ((cur & nmm_B[i]) == 0) { ok = false; break; }
            if (ok) res.valid_cnt++;
        }
        return;
    }
    int v = __builtin_ctz(avail);
    uint32_t rest = avail & ~(1u << v);
    dfs_qks(D, sub, cur, rest, nmm_B, bcnt, res, cap);
    if (res.capped) return;
    uint32_t adj_v = (D.out[v] | D.in[v]) & sub;
    dfs_qks(D, sub, cur | (1u << v), rest & ~adj_v, nmm_B, bcnt, res, cap);
}

CheckRes eval_vertex_fast(const Digraph &D, int u, const uint32_t *nmm, int cap = 5000) {
    uint32_t npp_u = npp_vertex(D, u);
    uint32_t B = D.in[u] & ~npp_u;
    int bcnt = __builtin_popcount(B);
    if (B == 0) return {1, 1, 0, false};
    uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
    if (M == 0) return {0, 1, bcnt, false};
    uint32_t nmm_B[32];
    int bi = 0;
    uint32_t bt = B;
    while (bt) {
        int b = __builtin_ctz(bt); bt &= bt - 1;
        uint32_t nm = nmm[b] & M;
        if (nm == 0) return {0, 1, bcnt, false};
        nmm_B[bi++] = nm;
    }
    CheckRes res = {0, 0, bcnt, false};
    bool semi = true;
    uint32_t tmp = M;
    while (tmp) {
        int v = __builtin_ctz(tmp); tmp &= tmp - 1;
        if (((D.out[v] | D.in[v] | (1u << v)) & M) != M) { semi = false; break; }
    }
    if (semi) {
        uint32_t t = M;
        while (t) {
            int v = __builtin_ctz(t); t &= t - 1;
            if (is_qk_induced(D, M, 1u << v)) {
                res.total_cnt++;
                bool ok = true;
                for (int i = 0; i < bi; ++i) if (((1u << v) & nmm_B[i]) == 0) { ok = false; break; }
                if (ok) res.valid_cnt++;
            }
        }
        return res;
    }
    dfs_qks(D, M, 0, M, nmm_B, bi, res, cap);
    return res;
}

// 1. Attack d-(0) == delta-(D) == 2 failing M-Completion!
void attack_delta2(int n, int digons, mt19937_64 &rng) {
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };
    for (int r = 0; r < 50; ++r) {
        Digraph D; D.init(n);
        // Fix N^-(0) = {1, 2} so d^-(0) = 2!
        D.add_arc(1, 0); D.add_arc(2, 0);
        double p = 0.35 + 0.35 * (r % 4) / 3.0;
        for (int i = 1; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (rand_real() < p) {
                    if (digons && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }
        auto eval = [&](const Digraph &G, bool &hit) -> double {
            uint32_t nmm[32];
            for (int b = 0; b < G.n; ++b) nmm[b] = nmm_vertex(G, b);
            int low_deg = 0;
            for (int v = 1; v < G.n; ++v) {
                int dv = __builtin_popcount(G.in[v]);
                if (dv < 2) low_deg += (2 - dv);
            }
            CheckRes c = eval_vertex_fast(G, 0, nmm, 5000);
            hit = (!c.capped && low_deg == 0 && c.valid_cnt == 0);
            return 80.0 * low_deg + (c.valid_cnt > 0 ? 100.0 : 0.0)
                   + 30.0 * ((double)c.valid_cnt / max(1, c.total_cnt))
                   + (c.bcnt < 2 ? 50.0 * (2 - c.bcnt) : 0.0);
        };
        bool hit = false;
        double curE = eval(D, hit);
        if (hit) {
            cout << "!!! FOUND delta-=2 FAIL (u=0) " << (digons ? "[dig]" : "[ori]") << " n=" << n << " adj=[";
            for (int i = 0; i < n; ++i) { if (i) cout << ","; cout << D.out[i]; }
            cout << "]\n";
            return;
        }
        for (int s = 0; s < 3000; ++s) {
            double T = 15.0 * pow(0.01, (double)s / 3000);
            // Mutate any pair not changing in[0] == {1, 2}
            int u = 1 + rng() % (n - 1);
            int v = 1 + rng() % (n - 2); if (v >= u) v++;
            bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
            int mode = digons ? (rng() % 4) : (rng() % 3);
            D.del_arc(u, v); D.del_arc(v, u);
            if (mode == 1) D.add_arc(u, v);
            else if (mode == 2) D.add_arc(v, u);
            else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }
            bool h2 = false;
            double nxtE = eval(D, h2);
            if (h2) {
                cout << "!!! FOUND delta-=2 FAIL (u=0) " << (digons ? "[dig]" : "[ori]") << " n=" << n << " adj=[";
                for (int i = 0; i < n; ++i) { if (i) cout << ","; cout << D.out[i]; }
                cout << "]\n";
                return;
            }
            if (nxtE <= curE || rand_real() < exp(-(nxtE - curE) / T)) curE = nxtE;
            else { D.del_arc(u, v); D.del_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
        }
    }
    cout << (digons ? "[dig] " : "[ori] ") << "delta-=2 n=" << n << " NO FAIL\n";
}

// 2. Attack ANY argmin |B(u)|
void attack_any_minB(int n, int digons, mt19937_64 &rng) {
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };
    for (int r = 0; r < 30; ++r) {
        Digraph D; D.init(n);
        double p = 0.3 + 0.4 * (r % 4) / 3.0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (rand_real() < p) {
                    if (digons && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }
        auto eval = [&](const Digraph &G, bool &hit) -> double {
            uint32_t nmm[32];
            for (int b = 0; b < G.n; ++b) nmm[b] = nmm_vertex(G, b);
            int bc[32], minB = G.n;
            for (int v = 0; v < G.n; ++v) {
                bc[v] = __builtin_popcount(G.in[v] & ~npp_vertex(G, v));
                minB = min(minB, bc[v]);
            }
            int val_min = 0;
            double rat_sum = 0.0;
            bool cap = false;
            for (int v = 0; v < G.n; ++v) {
                if (bc[v] == minB) {
                    CheckRes c = eval_vertex_fast(G, v, nmm, 3000);
                    if (c.capped) cap = true;
                    if (c.valid_cnt > 0) val_min++;
                    rat_sum += (double)c.valid_cnt / max(1, c.total_cnt);
                }
            }
            hit = (!cap && val_min == 0);
            return (minB < 2 ? 200.0 * (2 - minB) : 0.0) + 100.0 * val_min + 20.0 * rat_sum;
        };
        bool hit = false;
        double curE = eval(D, hit);
        if (hit) {
            cout << "!!! FOUND ANY argmin |B| FAIL " << (digons ? "[dig]" : "[ori]") << " n=" << n << " adj=[";
            for (int i = 0; i < n; ++i) { if (i) cout << ","; cout << D.out[i]; }
            cout << "]\n";
            return;
        }
        for (int s = 0; s < 3000; ++s) {
            double T = 20.0 * pow(0.01, (double)s / 3000);
            int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
            bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
            int mode = digons ? (rng() % 4) : (rng() % 3);
            D.del_arc(u, v); D.del_arc(v, u);
            if (mode == 1) D.add_arc(u, v);
            else if (mode == 2) D.add_arc(v, u);
            else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }
            bool h2 = false;
            double nxtE = eval(D, h2);
            if (h2) {
                cout << "!!! FOUND ANY argmin |B| FAIL " << (digons ? "[dig]" : "[ori]") << " n=" << n << " adj=[";
                for (int i = 0; i < n; ++i) { if (i) cout << ","; cout << D.out[i]; }
                cout << "]\n";
                return;
            }
            if (nxtE <= curE || rand_real() < exp(-(nxtE - curE) / T)) curE = nxtE;
            else { D.del_arc(u, v); D.del_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
        }
    }
    cout << (digons ? "[dig] " : "[ori] ") << "ANY argmin |B| n=" << n << " NO FAIL\n";
}

int main() {
    mt19937_64 rng(5551212);
    cout << "=== 1. Attacking delta-(D) = 2 (u=0 fails M-Completion) ===\n";
    for (int dig = 0; dig <= 1; ++dig)
        for (int n : {7, 8, 9, 10, 11, 12})
            attack_delta2(n, dig, rng);

    cout << "\n=== 2. Attacking ANY argmin |B(u)| ===\n";
    for (int dig = 0; dig <= 1; ++dig)
        for (int n : {8, 9, 10, 11, 12})
            attack_any_minB(n, dig, rng);
    return 0;
}
