#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n=0): n(n), out(n,0), in(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; i++) if (out[i] == 0) return false;
        return true;
    }
};

// Compute S(v), E(v) = N^+(v) u N^+(S(v)), and check Clow Thm 1.2 (t=1)
// Returns best margin: max_v (|E(v)| - |S(v)| - (v in N^+(S(v)) ? 0 : 1))
int best_clow_margin(const Digraph& D, bool non_sinks_only = false) {
    int n = D.n;
    int best = -1e9;
    for (int v = 0; v < n; v++) {
        if (non_sinks_only && D.out[v] == 0) continue;
        u32 Npv = (1u << v) | D.out[v];
        u32 Sv = 0;
        for (int u = 0; u < n; u++) {
            if ((Npv >> u) & 1) continue;
            if ((D.in[u] & ~Npv) == 0) Sv |= (1u << u);
        }
        u32 NpSv = 0;
        for (u32 m = Sv; m; m &= m - 1) {
            int s = __builtin_ctz(m);
            NpSv |= D.out[s];
        }
        u32 Ev = D.out[v] | NpSv;
        int need = ((NpSv >> v) & 1) ? 0 : 1;
        int margin = __builtin_popcount(Ev) - __builtin_popcount(Sv) - need;
        if (margin > best) best = margin;
    }
    return best;
}

// Also check strict Clow Conj 5.1: max_v (|E(v)| - |S(v)| - 1)
int best_clow_strict_margin(const Digraph& D) {
    int n = D.n;
    int best = -1e9;
    for (int v = 0; v < n; v++) {
        u32 Npv = (1u << v) | D.out[v];
        u32 Sv = 0;
        for (int u = 0; u < n; u++) {
            if ((Npv >> u) & 1) continue;
            if ((D.in[u] & ~Npv) == 0) Sv |= (1u << u);
        }
        u32 NpSv = 0;
        for (u32 m = Sv; m; m &= m - 1) {
            int s = __builtin_ctz(m);
            NpSv |= D.out[s];
        }
        u32 Ev = D.out[v] | NpSv;
        int margin = __builtin_popcount(Ev) - __builtin_popcount(Sv) - 1;
        if (margin > best) best = margin;
    }
    return best;
}

// SA search for source-free Delta^+ <= 3 digraphs minimizing best_clow_margin
void sa_clow_delta_plus_3(int n, bool allow_digons, bool sink_free, int restarts, int steps, mt19937& rng) {
    int global_best = 1e9;
    Digraph bestD;
    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        // Start with a random source-free Delta^+ <= 3 digraph
        // Give each vertex 1 random in-neighbor (respecting out-deg <= 3)
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < n; i++) {
            D.add_arc(perm[i], perm[(i+1)%n]);
        }
        // Add random arcs up to out-deg 3
        for (int u = 0; u < n; u++) {
            int target = uniform_int_distribution<int>(sink_free ? 1 : 0, 3)(rng);
            for (int tries = 0; tries < 20 && __builtin_popcount(D.out[u]) < target; tries++) {
                int v = uniform_int_distribution<int>(0, n-1)(rng);
                if (u == v || ((D.out[u] >> v) & 1)) continue;
                if (!allow_digons && ((D.out[v] >> u) & 1)) continue;
                D.add_arc(u, v);
            }
        }
        int cur = best_clow_margin(D);
        if (cur < global_best) { global_best = cur; bestD = D; }
        if (global_best < 0) break;

        double T = 1.0;
        for (int st = 0; st < steps; st++) {
            // Random move: toggle an arc or rewire an arc
            int move = uniform_int_distribution<int>(0, 2)(rng);
            int u = uniform_int_distribution<int>(0, n-1)(rng);
            int v = uniform_int_distribution<int>(0, n-1)(rng);
            if (u == v) continue;

            bool changed = false;
            int a1=-1, b1=-1, a2=-1, b2=-1; // undo info
            if (move == 0) {
                // add arc u->v
                if (!((D.out[u] >> v) & 1) && __builtin_popcount(D.out[u]) < 3) {
                    if (allow_digons || !((D.out[v] >> u) & 1)) {
                        D.add_arc(u, v);
                        a1 = u; b1 = v;
                        changed = true;
                    }
                }
            } else if (move == 1) {
                // remove arc u->v
                if (((D.out[u] >> v) & 1) && __builtin_popcount(D.in[v]) >= 2) {
                    if (!sink_free || __builtin_popcount(D.out[u]) >= 2) {
                        D.rem_arc(u, v);
                        a2 = u; b2 = v;
                        changed = true;
                    }
                }
            } else {
                // rewire: pick existing u->w and replace by u->v
                if (D.out[u] != 0 && !((D.out[u] >> v) & 1)) {
                    if (allow_digons || !((D.out[v] >> u) & 1)) {
                        vector<int> outs;
                        for (u32 m = D.out[u]; m; m &= m - 1) outs.push_back(__builtin_ctz(m));
                        int w = outs[uniform_int_distribution<int>(0, (int)outs.size()-1)(rng)];
                        if (__builtin_popcount(D.in[w]) >= 2) {
                            D.rem_arc(u, w);
                            D.add_arc(u, v);
                            a1 = u; b1 = v; a2 = u; b2 = w;
                            changed = true;
                        }
                    }
                }
            }
            if (!changed) continue;
            int nxt = best_clow_margin(D);
            int diff = nxt - cur;
            if (diff <= 0 || uniform_real_distribution<double>(0,1)(rng) < exp(-diff / T)) {
                cur = nxt;
                if (cur < global_best) {
                    global_best = cur;
                    bestD = D;
                    if (global_best < 0) break;
                }
            } else {
                if (a1 != -1) D.rem_arc(a1, b1);
                if (a2 != -1) D.add_arc(a2, b2);
            }
            T *= 0.9995;
        }
        if (global_best < 0) break;
    }
    cout << "[Delta^+<=3 n=" << n << " digons=" << allow_digons << " sf=" << sink_free
         << "] min best_clow_margin = " << global_best;
    if (global_best < 0) {
        cout << "  *** COUNTEREXAMPLE FOUND! ***" << endl;
        cout << "  adj = [";
        for (int i = 0; i < n; i++) cout << bestD.out[i] << (i+1<n?",":"");
        cout << "]" << endl;
    } else {
        cout << " (strict=" << best_clow_strict_margin(bestD) << ")" << endl;
    }
}

// Check min QK size and whether any vertex is missed by all min-size QKs on even-order Delta^-<=3
void check_even_delta_minus_3(int n, mt19937& rng) {
    int tight_count = 0, bad_vertex_count = 0;
    for (int trial = 0; trial < 3000; trial++) {
        Digraph D(n);
        for (int v = 0; v < n; v++) {
            int deg = uniform_int_distribution<int>(1, 3)(rng);
            for (int tries = 0; tries < 20 && __builtin_popcount(D.in[v]) < deg; tries++) {
                int u = uniform_int_distribution<int>(0, n-1)(rng);
                if (u != v) D.add_arc(u, v);
            }
        }
        // Enumerate all QKs of size <= n/2
        u32 full = (1u << n) - 1;
        vector<u32> out2(n);
        for (int u = 0; u < n; u++) {
            u32 m = (1u << u) | D.out[u];
            for (u32 a = D.out[u]; a; a &= a - 1) m |= D.out[__builtin_ctz(a)];
            out2[u] = m;
        }
        int min_sz = n + 1;
        u32 union_1dom = 0;
        function<void(int, u32, u32, int)> bt = [&](int idx, u32 cur, u32 cov, int sz) {
            if (sz > min_sz || sz > n / 2) return;
            if (cov == full) {
                if (sz < min_sz) {
                    min_sz = sz;
                    union_1dom = 0;
                }
                if (sz == min_sz) {
                    u32 d1 = cur;
                    for (u32 m = cur; m; m &= m - 1) d1 |= D.out[__builtin_ctz(m)];
                    union_1dom |= d1;
                }
                return;
            }
            if (idx == n) return;
            if (((D.out[idx] | D.in[idx]) & cur) == 0) {
                bt(idx + 1, cur | (1u << idx), cov | out2[idx], sz + 1);
            }
            bt(idx + 1, cur, cov, sz);
        };
        bt(0, 0, 0, 0);
        if (min_sz == n / 2) {
            tight_count++;
            if (union_1dom != full) {
                bad_vertex_count++;
                if (bad_vertex_count <= 2) {
                    cout << "  TIGHT BAD (n=" << n << "): union_1dom=" << union_1dom << " adj=[";
                    for (int i = 0; i < n; i++) cout << D.out[i] << (i+1<n?",":"");
                    cout << "]" << endl;
                }
            }
        }
    }
    cout << "[Even Delta^-<=3 n=" << n << "] tight (minQK=n/2): " << tight_count
         << "/3000, missed_1dom: " << bad_vertex_count << endl;
}

int main() {
    mt19937 rng(12345);
    cout << "=== Testing Clow Thm 1.2 (t=1) for Delta^+ <= 3 ===" << endl;
    for (int n : {8, 10, 12, 15, 18, 21}) {
        sa_clow_delta_plus_3(n, false, false, 40, 4000, rng);
        sa_clow_delta_plus_3(n, true, false, 40, 4000, rng);
        sa_clow_delta_plus_3(n, true, true, 40, 4000, rng);
    }
    cout << "=== Testing Even-Order Tight Delta^- <= 3 ===" << endl;
    for (int n : {6, 8, 10}) {
        check_even_delta_minus_3(n, rng);
    }
    return 0;
}
