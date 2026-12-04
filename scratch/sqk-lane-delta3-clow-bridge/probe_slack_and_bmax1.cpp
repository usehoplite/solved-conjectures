#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
};

// Compute total_deficit(D') = sum_{r in W} (d+(r) + 1 - |S(r)|) = sum slack + sum_{V1}(d+-1)
int total_deficit(const Digraph& g) {
    int n = g.n;
    uint64_t all = (1ULL << n) - 1ULL;
    int def = 0;
    for (int r = 0; r < n; ++r) {
        uint64_t np = g.out[r] | (1ULL << r);
        uint64_t R = all & ~np;
        int s_sz = 0;
        while (R) {
            int u = __builtin_ctzll(R); R &= R - 1;
            if ((g.in[u] & ~np) == 0) s_sz++;
        }
        def += g.d_out(r) + 1 - s_sz;
    }
    return def;
}

// Also compute max over single-sink attachment z of (|R_D(z)| - d^-(z)) - total_deficit(D')
// Wait: if total_deficit(D') > max_z (|R_D(z)| - d^-(z)), then NO single sink can break min(|S|-d+)<=0!
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    mt19937_64 rng(4242);

    // 1. Minimize total_deficit(D') over sink-free source-free Delta^-(D') <= 3 (n = 2..16)
    int best_def = 1e9;
    int best_gap_z1 = -1e9; // max over single sink z of (|R(z)|-d-(z)) - total_deficit(D')
    Digraph best_g, best_z1_g;
    for (int n = 2; n <= 16; ++n) {
        for (int r = 0; r < 60; ++r) {
            Digraph g(n);
            for (int i = 0; i < n; ++i) g.add_arc(i, (i + 1) % n);
            int extra = rng() % (2 * n + 1);
            for (int t = 0; t < extra; ++t) {
                int u = rng() % n, v = rng() % n;
                if (u != v && !g.has_arc(u, v) && g.d_in(v) < 3) g.add_arc(u, v);
            }
            int cur = total_deficit(g);
            for (int step = 0; step < 600; ++step) {
                Digraph ng = g;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool ok = false;
                if (ng.has_arc(u, v)) {
                    if (ng.d_in(v) > 1 && ng.d_out(u) > 1) { ng.del_arc(u, v); ok = true; }
                } else {
                    if (ng.d_in(v) < 3) { ng.add_arc(u, v); ok = true; }
                }
                if (!ok) continue;
                int nv = total_deficit(ng);
                if (nv <= cur || (rng() % 10 == 0)) {
                    g = std::move(ng); cur = nv;
                }
            }
            if (cur < best_def) { best_def = cur; best_g = g; }
            // Check best single-sink defect on g
            int max_z1 = 0;
            for (int u = 0; u < n; ++u) max_z1 = max(max_z1, g.d_in(u) - 1);
            if (max_z1 - cur > best_gap_z1) { best_gap_z1 = max_z1 - cur; best_z1_g = g; }
        }
    }
    cout << "[MIN_TOTAL_DEFICIT_DELTA_IN_LE3] best_def=" << best_def << " (n=" << best_g.n << ")\n";
    for (int u = 0; u < best_g.n; ++u) {
        cout << "  " << u << " (d-=" << best_g.d_in(u) << ", d+=" << best_g.d_out(u) << "):";
        for (int v = 0; v < best_g.n; ++v) if (best_g.has_arc(u, v)) cout << " " << v;
        cout << "\n";
    }
    cout << "[MAX_SINGLE_SINK_GAP] max( (|R(z)|-d-(z)) - total_deficit ) = " << best_gap_z1
         << " (n=" << best_z1_g.n << ")\n";
    for (int u = 0; u < best_z1_g.n; ++u) {
        cout << "  " << u << " (d-=" << best_z1_g.d_in(u) << ", d+=" << best_z1_g.d_out(u) << "):";
        for (int v = 0; v < best_z1_g.n; ++v) if (best_z1_g.has_arc(u, v)) cout << " " << v;
        cout << "\n";
    }
    return 0;
}
