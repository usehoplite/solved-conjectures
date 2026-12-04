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
};

// Compute best Clow Thm 1.2 (t=1) margin across all v:
// margin(v) = |E(v)| - |S(v)| - (v in N^+(S(v)) ? 0 : 1)
// Also compute strict margin: |E(v)| - |S(v)| - 1
pair<int,int> eval_clow(const Digraph& D) {
    int n = D.n;
    int best = -1e9, best_strict = -1e9;
    for (int v = 0; v < n; v++) {
        u32 Npv = (1u << v) | D.out[v];
        u32 Sv = 0;
        for (int u = 0; u < n; u++) {
            if ((Npv >> u) & 1) continue;
            if ((D.in[u] & ~Npv) == 0) Sv |= (1u << u);
        }
        u32 NpSv = 0;
        for (u32 m = Sv; m; m &= m - 1) NpSv |= D.out[__builtin_ctz(m)];
        u32 Ev = D.out[v] | NpSv;
        int szE = __builtin_popcount(Ev);
        int szS = __builtin_popcount(Sv);
        int need = ((NpSv >> v) & 1) ? 0 : 1;
        best = max(best, szE - szS - need);
        best_strict = max(best_strict, szE - szS - 1);
    }
    return {best, best_strict};
}

// Targeted SA with explicit sink-attachment + core moves for Delta^+ <= 3
// Allow n up to 30!
void targeted_sa(int n_core, int n_sinks, bool allow_digons, int restarts, int steps, mt19937& rng) {
    int n = n_core + n_sinks;
    int global_best = 1e9, global_strict = 1e9;
    Digraph bestD;
    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        // Core: 0..n_core-1, Sinks: n_core..n-1
        // Give core a directed Hamiltonian cycle
        for (int i = 0; i < n_core; i++) D.add_arc(i, (i+1)%n_core);
        // Attach each sink to a random core vertex with out-deg < 3
        for (int s = n_core; s < n; s++) {
            vector<int> cands;
            for (int u = 0; u < n_core; u++) if (__builtin_popcount(D.out[u]) < 3) cands.push_back(u);
            if (cands.empty()) break;
            int u = cands[uniform_int_distribution<int>(0, (int)cands.size()-1)(rng)];
            D.add_arc(u, s);
        }
        // Fill remaining core out-degrees randomly
        for (int u = 0; u < n_core; u++) {
            for (int tries = 0; tries < 15 && __builtin_popcount(D.out[u]) < 3; tries++) {
                int v = uniform_int_distribution<int>(0, n-1)(rng);
                if (u == v || ((D.out[u] >> v) & 1)) continue;
                if (!allow_digons && ((D.out[v] >> u) & 1)) continue;
                D.add_arc(u, v);
            }
        }
        // Verify source-free
        bool sf = true;
        for (int i = 0; i < n; i++) if (D.in[i] == 0) sf = false;
        if (!sf) continue;

        auto [cur, cur_s] = eval_clow(D);
        if (cur < global_best || (cur == global_best && cur_s < global_strict)) {
            global_best = cur; global_strict = cur_s; bestD = D;
        }
        if (global_best < 0) break;

        double T = 1.0;
        for (int st = 0; st < steps; st++) {
            int u = uniform_int_distribution<int>(0, n_core - 1)(rng);
            int v = uniform_int_distribution<int>(0, n - 1)(rng);
            if (u == v) continue;
            int mv = uniform_int_distribution<int>(0, 2)(rng);
            int a1=-1, b1=-1, a2=-1, b2=-1;
            if (mv == 0) {
                if (!((D.out[u] >> v) & 1) && __builtin_popcount(D.out[u]) < 3) {
                    if (allow_digons || !((D.out[v] >> u) & 1)) {
                        D.add_arc(u, v); a1=u; b1=v;
                    }
                }
            } else if (mv == 1) {
                if (((D.out[u] >> v) & 1) && __builtin_popcount(D.in[v]) >= 2) {
                    D.rem_arc(u, v); a2=u; b2=v;
                }
            } else {
                if (D.out[u] != 0 && !((D.out[u] >> v) & 1)) {
                    if (allow_digons || !((D.out[v] >> u) & 1)) {
                        vector<int> outs;
                        for (u32 m = D.out[u]; m; m &= m - 1) outs.push_back(__builtin_ctz(m));
                        int w = outs[uniform_int_distribution<int>(0, (int)outs.size()-1)(rng)];
                        if (__builtin_popcount(D.in[w]) >= 2) {
                            D.rem_arc(u, w); D.add_arc(u, v);
                            a1=u; b1=v; a2=u; b2=w;
                        }
                    }
                }
            }
            if (a1 == -1 && a2 == -1) continue;
            auto [nxt, nxt_s] = eval_clow(D);
            int diff = (nxt * 10 + nxt_s) - (cur * 10 + cur_s);
            if (diff <= 0 || uniform_real_distribution<double>(0,1)(rng) < exp(-diff / (10.0 * T))) {
                cur = nxt; cur_s = nxt_s;
                if (cur < global_best || (cur == global_best && cur_s < global_strict)) {
                    global_best = cur; global_strict = cur_s; bestD = D;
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
    cout << "[core=" << n_core << " sinks=" << n_sinks << " digons=" << allow_digons
         << "] min_clow=" << global_best << " strict=" << global_strict;
    if (global_best < 0 || global_strict < 0) {
        cout << "  <-- HIT! adj=[";
        for (int i = 0; i < n; i++) cout << bestD.out[i] << (i+1<n?",":"");
        cout << "]";
    }
    cout << endl;
}

int main() {
    mt19937 rng(777);
    vector<pair<int,int>> configs = {
        {4, 4}, {5, 5}, {6, 6}, {6, 12}, {7, 7}, {7, 14}, {8, 8}, {8, 16}, {9, 9}, {10, 10}, {10, 15}
    };
    for (auto [nc, ns] : configs) {
        targeted_sa(nc, ns, false, 60, 5000, rng);
        targeted_sa(nc, ns, true, 60, 5000, rng);
    }
    return 0;
}
