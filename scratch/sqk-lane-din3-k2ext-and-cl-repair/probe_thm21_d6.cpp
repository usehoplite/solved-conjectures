#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    int d_out(int u) const { return __builtin_popcount(out[u]); }
    int d_in(int u) const { return __builtin_popcount(in[u]); }
};

// Compute Theorem 2.1 deficit for vertex v (non-sink):
// Need |S_iso| >= d^+(v) + 2 + (|R_0| - 2|Q_0|) + (n%2==0 ? 1 : 0)
// Return max(0, needed - |S_iso|) using greedy peeling (picking max-deg s in S_v first to maximize deficit)
int thm21_deficit_v(const Digraph& D, int v) {
    if (D.out[v] == 0) return 0;
    uint32_t full = (1u << D.n) - 1;
    uint32_t Npv = D.out[v];
    uint32_t J = full & ~(Npv | (1u << v));
    uint32_t Sv = 0;
    uint32_t m = J;
    while (m) {
        int s = __builtin_ctz(m); m &= m - 1;
        if ((D.in[s] & ~Npv) == 0) Sv |= (1u << s);
    }
    // Greedy peeling: pick s in Sv cap J_t with maximum d^+_{J_t}(s) >= 1
    uint32_t Jt = J;
    int q0 = 0, r0 = 0;
    while (true) {
        int best_s = -1, best_d = 0;
        uint32_t ms = Sv & Jt;
        while (ms) {
            int s = __builtin_ctz(ms); ms &= ms - 1;
            int d = __builtin_popcount(D.out[s] & Jt);
            if (d > best_d) { best_d = d; best_s = s; }
        }
        if (best_s == -1) break;
        q0++;
        uint32_t rem = (1u << best_s) | (D.out[best_s] & Jt);
        r0 += __builtin_popcount(rem);
        Jt &= ~rem;
    }
    int s_iso = __builtin_popcount(Sv & Jt);
    int need = D.d_out(v) + 2 + (r0 - 2 * q0) + (D.n % 2 == 0 ? 1 : 0);
    return max(0, need - s_iso);
}

int total_thm21_deficit(const Digraph& D) {
    int tot = 0;
    for (int v = 0; v < D.n; ++v) tot += thm21_deficit_v(D, v);
    return tot;
}

// Test constructed sink-free family: cycle C_m with step {1..a} and r private vertices per hub
// pointing to hub_{i+1} (or hub_i)
void test_constructed_families() {
    cout << "=== Testing constructed sink-free families against Theorem 2.1 ===" << endl;
    for (int a = 1; a <= 4; ++a) {
        for (int r = 1; r <= 6; ++r) {
            int d_hub = a + r;
            if (d_hub > 7) continue;
            int m = a + 3; // cycle length large enough
            int n = m * (1 + r);
            if (n > 32) continue;
            // Variant 1: s_{i,j} -> hub_{i+1}
            Digraph D(n);
            for (int i = 0; i < m; ++i) {
                for (int step = 1; step <= a; ++step)
                    D.add_arc(i, (i + step) % m);
                for (int j = 0; j < r; ++j) {
                    int s = m + i * r + j;
                    D.add_arc(i, s);
                    D.add_arc(s, (i + 1) % m);
                }
            }
            int def = total_thm21_deficit(D);
            if (def == 0) {
                cout << "  PASS (0 deficit!) Var1: a=" << a << " r=" << r
                     << " Delta+=" << d_hub << " n=" << n << endl;
            }
        }
    }
    // Also test Variant 2: hubs form a bipartite or 2-hub cycle with r private vertices pointing to OTHER hub
    for (int r = 1; r <= 6; ++r) {
        // 3 hubs in a 3-cycle 0->1->2->0, each hub i has r private vertices pointing to (i+1)%3
        int n = 3 * (1 + r);
        if (n > 32) continue;
        Digraph D(n);
        for (int i = 0; i < 3; ++i) {
            D.add_arc(i, (i + 1) % 3);
            for (int j = 0; j < r; ++j) {
                int s = 3 + i * r + j;
                D.add_arc(i, s);
                D.add_arc(s, (i + 1) % 3);
            }
        }
        int def = total_thm21_deficit(D);
        if (def == 0) cout << "  PASS Var2 (3-cycle): r=" << r << " Delta+=" << (1 + r) << " n=" << n << endl;
    }
}

// SA to find ANY sink-free digraph with Delta^+ <= Dmax and total_thm21_deficit == 0
void sa_thm21_sinkfree(int Dmax, int n, int restarts, int steps) {
    mt19937 rng(139200 + Dmax * 100 + n);
    int best_def = 1e9;
    Digraph best_D(0);
    for (int r = 0; r < restarts; ++r) {
        // Initialize random sink-free source-free digraph with Delta^+ <= Dmax
        Digraph cur(n);
        for (int i = 0; i < n; ++i) cur.add_arc(i, (i + 1) % n);
        for (int i = 0; i < n; ++i) {
            int extra = rng() % Dmax;
            for (int e = 0; e < extra; ++e) {
                int j = rng() % n;
                if (j != i && cur.d_out(i) < Dmax) cur.add_arc(i, j);
            }
        }
        int c_def = total_thm21_deficit(cur);
        if (c_def < best_def) { best_def = c_def; best_D = cur; }
        for (int st = 0; st < steps; ++st) {
            Digraph nxt = cur;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (nxt.has_arc(u, v)) {
                if (nxt.d_out(u) > 1 && nxt.d_in(v) > 1) nxt.rem_arc(u, v);
                else continue;
            } else {
                if (nxt.d_out(u) < Dmax) nxt.add_arc(u, v);
                else continue;
            }
            int n_def = total_thm21_deficit(nxt);
            if (n_def <= c_def || (rng() % 1000) < 15) {
                cur = nxt; c_def = n_def;
            }
            if (n_def < best_def) {
                best_def = n_def; best_D = nxt;
                if (best_def == 0) break;
            }
        }
        if (best_def == 0) break;
    }
    cout << "SA Sink-Free Delta^+ <= " << Dmax << " n=" << n << ": min_deficit=" << best_def << endl;
    if (best_def == 0) {
        cout << "  FOUND ZERO-DEFICIT SINK-FREE DIGRAPH! Out-degrees: ";
        for (int i = 0; i < n; ++i) cout << best_D.d_out(i) << " ";
        cout << " | In-degrees: ";
        for (int i = 0; i < n; ++i) cout << best_D.d_in(i) << " ";
        cout << endl;
    }
}

int main() {
    test_constructed_families();
    for (int Dmax : {3, 4, 5, 6}) {
        for (int n : {11, 15, 19}) {
            sa_thm21_sinkfree(Dmax, n, 15, 3000);
        }
    }
    return 0;
}
