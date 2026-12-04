#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

inline int eval_t1_peel(const Digraph& D, int u0) {
    u64 full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1ULL));
    u64 I_mask = 1ULL << u0;
    u64 NpI = I_mask | D.out[u0];
    u64 rem0 = full & ~NpI, S_mask = 0, tmp = rem0;
    while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((D.in[v] & rem0) == 0) S_mask |= (1ULL << v); }
    u64 outS = 0; tmp = S_mask;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; outS |= D.out[s]; }
    u64 U = NpI | S_mask | outS;
    int S_cnt = __builtin_popcountll(S_mask);
    u64 H = full & ~U, Qp = 0, outQp = 0;
    while (H) {
        u64 srcs = 0, t = H;
        while (t) { int v = __builtin_ctzll(t); t &= t - 1; if ((D.in[v] & H) == 0) srcs |= (1ULL << v); }
        if (!srcs) break;
        u64 iso = 0; t = srcs;
        while (t) { int v = __builtin_ctzll(t); t &= t - 1; if ((D.out[v] & H) == 0) iso |= (1ULL << v); }
        if (iso) { H &= ~iso; continue; }
        int best_v = -1, best_d = -1; t = srcs;
        while (t) { int v = __builtin_ctzll(t); t &= t - 1; int d = __builtin_popcountll(D.out[v] & H); if (d > best_d) { best_d = d; best_v = v; } }
        Qp |= (1ULL << best_v); outQp |= D.out[best_v];
        H &= ~((1ULL << best_v) | (D.out[best_v] & H));
    }
    int a_peel = ((I_mask & (outS | outQp)) ? 0 : 1);
    return (D.n - __builtin_popcountll(H)) - 2 * (S_cnt + __builtin_popcountll(Qp) + a_peel);
}

pair<int, double> score_t1(const Digraph& D) {
    int mx = -1e9; double sm = 0;
    for (int u = 0; u < D.n; ++u) {
        int m = eval_t1_peel(D, u);
        if (m > mx) mx = m;
        if (m >= 0) sm += (m + 1) * (m + 1);
    }
    return {mx, mx * 100.0 + sm * 0.1};
}

int main() {
    mt19937_64 rng(424242);
    for (int n : {12, 15, 18, 21, 24}) {
        int gbest = 1e9;
        long long evals = 0;
        for (int r = 0; r < 16; ++r) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            for (int k = 0; k < n * 2; ++k) {
                int u = rng() % n, v = rng() % n;
                if (u != v && !D.has_arc(u, v) && !D.has_arc(v, u) && __builtin_popcountll(D.in[v]) < 4)
                    D.add_arc(u, v);
            }
            auto cur = score_t1(D); evals++;
            gbest = min(gbest, cur.first);
            for (int st = 0; st < 5000; ++st) {
                double T = 30.0 * pow(0.15 / 30.0, (double)st / 5000);
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                int op = -1;
                if (!D.has_arc(u, v) && !D.has_arc(v, u)) {
                    if (__builtin_popcountll(D.in[v]) < 4) { D.add_arc(u, v); op = 0; }
                    else continue;
                } else if (D.has_arc(u, v)) {
                    if (__builtin_popcountll(D.out[u]) >= 2 && __builtin_popcountll(D.in[v]) >= 2) {
                        if ((rng() & 1) || __builtin_popcountll(D.in[u]) >= 4) { D.del_arc(u, v); op = 1; }
                        else { D.del_arc(u, v); D.add_arc(v, u); op = 2; }
                    } else continue;
                } else continue;
                auto nxt = score_t1(D); evals++;
                double diff = nxt.second - cur.second;
                if (diff <= 0 || exp(-diff / T) > (double)(rng() % 1000000) / 1000000.0) {
                    cur = nxt;
                    if (cur.first < gbest) gbest = cur.first;
                } else {
                    if (op == 0) D.del_arc(u, v);
                    else if (op == 1) D.add_arc(u, v);
                    else if (op == 2) { D.del_arc(v, u); D.add_arc(u, v); }
                }
            }
        }
        cout << "[Delta^-<=4 ori sf snkF t1_peel] n=" << n << " evals=" << evals << " min_best=" << gbest << "\n";
    }
    return 0;
}
