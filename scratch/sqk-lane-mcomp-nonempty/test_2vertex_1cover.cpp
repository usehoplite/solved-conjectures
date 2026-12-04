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

inline bool is_qk(const Digraph &D, uint32_t S) {
    uint32_t cov = S, x = S;
    while (x) {
        int v = __builtin_ctz(x); x &= x - 1;
        uint32_t o1 = D.out[v];
        cov |= o1;
        uint32_t y = o1;
        while (y) { int w = __builtin_ctz(y); y &= y - 1; cov |= D.out[w]; }
    }
    return cov == D.all_mask;
}

// Check if there is a QK Q of D with x1 in N+[Q] and x2 in N+[Q]
// i.e. Q intersects (1<<x1)|in[x1] AND Q intersects (1<<x2)|in[x2]
void dfs_qks(const Digraph &D, uint32_t cur, uint32_t avail, uint32_t m1, uint32_t m2, int &vcnt, int &tcnt, int cap) {
    if (tcnt >= cap) return;
    if (avail == 0) {
        if (is_qk(D, cur)) {
            tcnt++;
            if ((cur & m1) && (cur & m2)) vcnt++;
        }
        return;
    }
    int v = __builtin_ctz(avail);
    uint32_t rest = avail & ~(1u << v);
    dfs_qks(D, cur, rest, m1, m2, vcnt, tcnt, cap);
    if (tcnt >= cap) return;
    uint32_t adj_v = D.out[v] | D.in[v];
    dfs_qks(D, cur | (1u << v), rest & ~adj_v, m1, m2, vcnt, tcnt, cap);
}

int main() {
    mt19937_64 rng(999);
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };

    // SA attack on Two-Vertex 1-Cover for x1=0, x2=1, 0->1
    for (int dig = 0; dig <= 1; ++dig) {
        for (int n : {4, 5, 6, 7, 8, 9, 10}) {
            bool found = false;
            Digraph bestD;
            for (int r = 0; r < 60 && !found; ++r) {
                Digraph D; D.init(n);
                D.add_arc(0, 1);
                double p = 0.3 + 0.4 * (r % 4) / 3.0;
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (!(i == 0 && j == 1) && rand_real() < p) {
                            if (dig && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                            else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                auto eval = [&](const Digraph &G, bool &hit) -> double {
                    uint32_t m1 = (1u << 0) | G.in[0];
                    uint32_t m2 = (1u << 1) | G.in[1];
                    int vc = 0, tc = 0;
                    dfs_qks(G, 0, G.all_mask, m1, m2, vc, tc, 5000);
                    hit = (tc < 5000 && vc == 0);
                    return (vc > 0 ? 100.0 : 0.0) + 50.0 * ((double)vc / max(1, tc));
                };
                bool hit = false;
                double curE = eval(D, hit);
                if (hit) { found = true; bestD = D; break; }
                for (int s = 0; s < 1500; ++s) {
                    double T = 10.0 * pow(0.01, (double)s / 1500);
                    int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
                    if ((u == 0 && v == 1) || (u == 1 && v == 0)) continue;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    int mode = dig ? (rng() % 4) : (rng() % 3);
                    D.del_arc(u, v); D.del_arc(v, u);
                    if (mode == 1) D.add_arc(u, v);
                    else if (mode == 2) D.add_arc(v, u);
                    else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }
                    bool h2 = false;
                    double nxtE = eval(D, h2);
                    if (h2) { found = true; bestD = D; break; }
                    if (nxtE <= curE || rand_real() < exp(-(nxtE - curE) / T)) curE = nxtE;
                    else { D.del_arc(u, v); D.del_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
                }
            }
            if (found) {
                cout << (dig ? "[dig] " : "[ori] ") << "n=" << n << " COUNTEREXAMPLE! adj=[";
                for (int i = 0; i < n; ++i) { if (i) cout << ","; cout << bestD.out[i]; }
                cout << "]\n";
            } else {
                cout << (dig ? "[dig] " : "[ori] ") << "n=" << n << " NO CE\n";
            }
        }
    }
    return 0;
}
