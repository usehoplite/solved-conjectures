#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
};

int min_uplus_gap(const Digraph& D, int* best_v = nullptr) {
    int n = D.n;
    int best = 1e9;
    for (int v = 0; v < n; v++) {
        if (D.out[v] == 0) continue;
        uint64_t np = (1ULL << v) | D.out[v];
        uint64_t S = 0;
        for (int u = 0; u < n; u++) {
            if ((np >> u) & 1ULL) continue;
            if ((D.in[u] & ~np) == 0) S |= (1ULL << u);
        }
        uint64_t T = 0;
        for (int s = 0; s < n; s++) {
            if ((S >> s) & 1ULL) T |= D.out[s];
        }
        T &= ~(np | S);
        int dplus = __builtin_popcountll(D.out[v]);
        int s_sz = __builtin_popcountll(S);
        int t_sz = __builtin_popcountll(T);
        int gap = s_sz - dplus - t_sz;
        if (gap < best) {
            best = gap;
            if (best_v) *best_v = v;
        }
    }
    return best;
}

void probe_din4_sinks(int n, int max_din, int min_sink_indeg, bool allow_digons, int restarts, int steps, mt19937& rng) {
    int best_overall = -100;
    int fails = 0;
    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        int num_sinks = 1 + (rng() % max(1, n / 2));
        int core = n - num_sinks;
        if (core < 3) core = 3;
        for (int i = 0; i < core; i++) D.add_arc(i, (i + 1) % core);
        for (int i = 0; i < core; i++) {
            int extra = rng() % max_din;
            for (int e = 0; e < extra; e++) {
                int u = rng() % core;
                if (u == i) continue;
                if (!allow_digons && ((D.out[i] >> u) & 1ULL)) continue;
                if (__builtin_popcountll(D.in[i]) < max_din) D.add_arc(u, i);
            }
        }
        for (int z = core; z < n; z++) {
            int k = min_sink_indeg + (rng() % (max_din - min_sink_indeg + 1));
            for (int tries = 0; tries < 30 && __builtin_popcountll(D.in[z]) < k; tries++) {
                int u = rng() % core;
                D.add_arc(u, z);
            }
        }
        if (!D.is_source_free()) continue;
        int cur = min_uplus_gap(D);
        for (int st = 0; st < steps; st++) {
            Digraph D2 = D;
            int u = rng() % core;
            int v = rng() % n;
            if (u == v) continue;
            bool has = (D2.out[u] >> v) & 1ULL;
            if (has) {
                int min_in = (v >= core) ? min_sink_indeg : 1;
                if (__builtin_popcountll(D2.in[v]) <= min_in) continue;
                if (__builtin_popcountll(D2.out[u]) <= 1) continue;
                D2.out[u] &= ~(1ULL << v);
                D2.in[v] &= ~(1ULL << u);
            } else {
                if (__builtin_popcountll(D2.in[v]) >= max_din) continue;
                if (!allow_digons && ((D2.out[v] >> u) & 1ULL)) continue;
                D2.add_arc(u, v);
            }
            int g2 = min_uplus_gap(D2);
            if (g2 >= cur || (g2 == cur - 1 && (rng() % 100) < 8)) {
                D = D2;
                cur = g2;
                if (cur > best_overall) best_overall = cur;
                if (cur >= 2) { fails++; break; }
            }
        }
    }
    cout << "  [Delta^-<=" << max_din << ", n=" << n << ", min_sink_d-=" << min_sink_indeg
         << ", digons=" << allow_digons << "] best_min_uplus_gap=" << best_overall
         << " (fails>=2: " << fails << "/" << restarts << ")" << endl;
}

int main() {
    mt19937 rng(1234567);
    cout << "=== PROBE A: Theorem U+ on arbitrary-sink Delta^- <= 4 ===" << endl;
    for (int n : {10, 14, 18, 24}) probe_din4_sinks(n, 4, 1, true, 40, 2000, rng);
    for (int n : {12, 18, 24, 30}) probe_din4_sinks(n, 4, 2, true, 40, 2000, rng);
    for (int n : {12, 18, 24}) probe_din4_sinks(n, 3, 1, true, 40, 2000, rng);
    for (int n : {12, 18, 24}) probe_din4_sinks(n, 2, 1, true, 40, 2000, rng);
    return 0;
}
