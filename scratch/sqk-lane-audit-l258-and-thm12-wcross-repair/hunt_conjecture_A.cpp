#include <iostream>
#include <vector>
#include <cstdint>
#include <random>
#include <algorithm>

using namespace std;

// Bitmask digraph up to n <= 32
struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

inline int popcnt(uint32_t x) { return __builtin_popcount(x); }

// Returns min_u (f(u) - d^+(u)), or -1000 if not SF or not sink-free
int min_f_minus_d(const Digraph& D) {
    int n = D.n;
    for (int u = 0; u < n; ++u) {
        if (D.out[u] == 0 || D.in[u] == 0) return -1000;
    }
    int mn = 1000;
    for (int u = 0; u < n; ++u) {
        uint32_t A = D.out[u] | (1u << u);
        uint32_t S = 0;
        uint32_t notA = ((1u << n) - 1u) & ~A;
        for (uint32_t m = notA; m; m &= m - 1) {
            int x = __builtin_ctz(m);
            if ((D.in[x] & ~A) == 0) S |= (1u << x);
        }
        uint32_t AS = A | S;
        uint32_t U = 0;
        uint32_t notAS = ((1u << n) - 1u) & ~AS;
        for (uint32_t m = notAS; m; m &= m - 1) {
            int x = __builtin_ctz(m);
            if ((D.in[x] & ~AS) == 0) U |= (1u << x);
        }
        int val = popcnt(S) - popcnt(U) - popcnt(D.out[u]);
        if (val < mn) mn = val;
    }
    return mn;
}

// Sum of max(0, -(f(u) - d^+(u))) as smoother objective for SA
int deficit_sum(const Digraph& D) {
    int n = D.n;
    for (int u = 0; u < n; ++u) {
        if (D.out[u] == 0 || D.in[u] == 0) return 10000;
    }
    int def = 0;
    for (int u = 0; u < n; ++u) {
        uint32_t A = D.out[u] | (1u << u);
        uint32_t S = 0;
        uint32_t notA = ((1u << n) - 1u) & ~A;
        for (uint32_t m = notA; m; m &= m - 1) {
            int x = __builtin_ctz(m);
            if ((D.in[x] & ~A) == 0) S |= (1u << x);
        }
        uint32_t AS = A | S;
        uint32_t U = 0;
        uint32_t notAS = ((1u << n) - 1u) & ~AS;
        for (uint32_t m = notAS; m; m &= m - 1) {
            int x = __builtin_ctz(m);
            if ((D.in[x] & ~AS) == 0) U |= (1u << x);
        }
        int val = popcnt(S) - popcnt(U) - popcnt(D.out[u]);
        if (val < 0) def += -val;
    }
    return def;
}

bool is_weakly_connected(const Digraph& D) {
    int n = D.n;
    uint32_t vis = 1u;
    uint32_t q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nbr = (D.out[u] | D.in[u]) & ~vis;
        vis |= nbr;
        q |= nbr;
    }
    return vis == ((1u << n) - 1u);
}

int main() {
    // 1. Exhaustive check for n = 4 (all 2^12 = 4096 digraphs)
    {
        int n = 4;
        int cnt_sf = 0, hits = 0;
        vector<pair<int,int>> arcs;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (u != v) arcs.push_back({u, v});
        for (uint32_t mask = 0; mask < (1u << 12); ++mask) {
            Digraph D(n);
            for (int i = 0; i < 12; ++i)
                if ((mask >> i) & 1u) D.add_arc(arcs[i].first, arcs[i].second);
            int m = min_f_minus_d(D);
            if (m > -1000) {
                cnt_sf++;
                if (m >= 0 && is_weakly_connected(D)) hits++;
            }
        }
        cout << "Exhaustive n=4: SF+sink-free=" << cnt_sf << ", connected hits (f>=d^+)=" << hits << "\n";
    }

    // 2. Exhaustive check for n = 5 (all 2^20 = 1,048,576 digraphs)
    {
        int n = 5;
        int cnt_sf = 0, hits = 0;
        vector<pair<int,int>> arcs;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (u != v) arcs.push_back({u, v});
        for (uint32_t mask = 0; mask < (1u << 20); ++mask) {
            Digraph D(n);
            for (int i = 0; i < 20; ++i)
                if ((mask >> i) & 1u) D.add_arc(arcs[i].first, arcs[i].second);
            int m = min_f_minus_d(D);
            if (m > -1000) {
                cnt_sf++;
                if (m >= 0 && is_weakly_connected(D)) {
                    hits++;
                    if (hits <= 3) {
                        cout << "  HIT n=5! mask=" << mask << " m=" << m << "\n";
                    }
                }
            }
        }
        cout << "Exhaustive n=5: SF+sink-free=" << cnt_sf << ", connected hits (f>=d^+)=" << hits << "\n";
    }

    // 3. Simulated annealing for n = 6..18
    mt19937 rng(20261205);
    for (int n = 6; n <= 18; ++n) {
        int best_def = 10000;
        Digraph best_D(n);
        for (int restart = 0; restart < 120; ++restart) {
            Digraph D(n);
            // start with a random functional + cycle or C_3 chain
            if (restart % 3 == 0) {
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            } else if (restart % 3 == 1) {
                // disjoint 3-cycles + connecting arcs
                for (int i = 0; i + 2 < n; i += 3) {
                    D.add_arc(i, i + 1); D.add_arc(i + 1, i + 2); D.add_arc(i + 2, i);
                }
                for (int i = (n / 3) * 3; i < n; ++i) {
                    D.add_arc(i, (i + 1) % n);
                    D.add_arc((i - 1 + n) % n, i);
                }
                for (int i = 0; i + 3 < n; i += 3) D.add_arc(i, i + 3);
            } else {
                for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
                for (int k = 0; k < n; ++k) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v) D.add_arc(u, v);
                }
            }
            int cur = deficit_sum(D);
            for (int step = 0; step < 600; ++step) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool had = D.has_arc(u, v);
                if (had) D.rem_arc(u, v);
                else D.add_arc(u, v);
                int nxt = deficit_sum(D);
                if (nxt <= cur || (nxt < 10000 && (rng() % 100) < 3)) {
                    cur = nxt;
                    if (cur < best_def && is_weakly_connected(D)) {
                        best_def = cur;
                        best_D = D;
                    }
                } else {
                    if (had) D.add_arc(u, v);
                    else D.rem_arc(u, v);
                }
            }
        }
        cout << "SA n=" << n << ": min connected deficit_sum=" << best_def << "\n";
        if (best_def == 0) {
            cout << "  FOUND COUNTEREXAMPLE n=" << n << "!\n";
            for (int u = 0; u < n; ++u) {
                cout << "    " << u << " ->";
                for (int v = 0; v < n; ++v) if (best_D.has_arc(u, v)) cout << " " << v;
                cout << "\n";
            }
        }
    }
    return 0;
}
