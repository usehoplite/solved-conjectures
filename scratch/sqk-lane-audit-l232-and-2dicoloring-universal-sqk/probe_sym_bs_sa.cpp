#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; i++) if (in[i] == 0) return false; return true; }
    bool is_acyclic(u32 mask) const {
        u32 rem = mask;
        while (rem) {
            u32 srcs = 0, m = rem;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & rem) == 0) srcs |= (1u << v); }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    vector<int> topo_order(u32 mask) const {
        vector<int> ord;
        u32 rem = mask;
        while (rem) {
            u32 srcs = 0, m = rem;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & rem) == 0) srcs |= (1u << v); }
            if (!srcs) return {};
            u32 s = srcs;
            while (s) { int v = __builtin_ctz(s); s &= s - 1; ord.push_back(v); }
            rem &= ~srcs;
        }
        return ord;
    }
    u32 dag_kernel(u32 mask) const {
        u32 rem = mask, K = 0;
        while (rem) {
            u32 srcs = 0, m = rem;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & rem) == 0) srcs |= (1u << v); }
            K |= srcs;
            u32 cov = srcs, s = srcs;
            while (s) { int v = __builtin_ctz(s); s &= s - 1; cov |= (out[v] & rem); }
            rem &= ~cov;
        }
        return K;
    }
    bool is_cross_in_covered(u32 V1, u32 V2) const {
        u32 m = V1;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & V2) == 0) return false; }
        return true;
    }
    pair<u32, u32> project_topo(u32 V1, u32 V2) const {
        auto ord = topo_order(V1);
        for (int v : ord) if ((in[v] & V2) == 0) { V1 &= ~(1u << v); V2 |= (1u << v); }
        return {V1, V2};
    }
    u32 compute_sym_obs(u32 V1, u32 V2) const {
        u32 nplusV1 = 0, m = V1;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; nplusV1 |= out[v]; }
        u32 X = V2 & ~nplusV1;
        return dag_kernel(V2) & dag_kernel(X);
    }
    pair<u32, u32> grow(u32 V1, u32 V2) const {
        bool changed = true;
        while (changed) {
            changed = false;
            u32 m = V2;
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if ((in[v] & (V2 & ~(1u << v))) == 0) continue;
                u32 nV1 = V1 | (1u << v), nV2 = V2 & ~(1u << v);
                if (is_cross_in_covered(nV1, nV2) && is_acyclic(nV1)) {
                    V1 = nV1; V2 = nV2; changed = true; break;
                }
            }
        }
        return {V1, V2};
    }
    pair<u32, u32> block_swap(u32 V1, u32 V2, int s) const {
        u32 S = 0, m = V1;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & V2) == (1u << s)) S |= (1u << v); }
        return {(V1 & ~S) | (1u << s), (V2 & ~(1u << s)) | S};
    }
    void print_arcs() const {
        cout << "n=" << n << " arcs=[";
        bool first = true;
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (has_arc(u, v)) { if (!first) cout << ","; cout << "(" << u << "," << v << ")"; first = false; }
        cout << "]\n";
    }
};

int main() {
    mt19937_64 rng(42424242);
    int found_cycle_nogrow = 0, found_cycle_grow = 0;
    int max_steps_nogrow = 0, max_steps_grow = 0;
    Digraph wit_ng, wit_g; u32 wit_ng_v1 = 0, wit_g_v1 = 0;

    for (int mode = 0; mode < 2; mode++) {
        bool do_grow = (mode == 1);
        for (int n = 6; n <= 16; n++) {
            u32 all = (1u << n) - 1;
            int k = n / 2;
            u32 V1_0 = (1u << k) - 1;
            int restarts = (n <= 12) ? 150 : 80;
            for (int r = 0; r < restarts; r++) {
                Digraph cur(n);
                uniform_real_distribution<double> U(0.0, 1.0);
                for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) if (U(rng) < 0.35) cur.add_arc(i, j);
                for (int i = k; i < n; i++) for (int j = i + 1; j < n; j++) if (U(rng) < 0.35) cur.add_arc(i, j);
                for (int i = 0; i < k; i++) for (int j = k; j < n; j++) {
                    double p = U(rng); if (p < 0.15) cur.add_arc(i,j); else if (p < 0.30) cur.add_arc(j,i);
                }
                for (int i = 0; i < k; i++) if (cur.in[i] == 0) cur.add_arc(k + (rng() % (n - k)), i);
                for (int j = k; j < n; j++) if (cur.in[j] == 0) cur.add_arc(rng() % k, j);

                auto eval = [&](const Digraph& G) -> pair<int, bool> {
                    auto p = G.project_topo(V1_0, all ^ V1_0);
                    u32 V1 = p.first, V2 = p.second;
                    if (do_grow) { auto g = G.grow(V1, V2); V1 = g.first; V2 = g.second; }
                    unordered_set<u32> seen;
                    for (int st = 0; st < 60; st++) {
                        u32 obs = G.compute_sym_obs(V1, V2);
                        if (obs == 0) return {st, false};
                        if (seen.count(V1)) return {1000 + st, true};
                        seen.insert(V1);
                        int s = __builtin_ctz(obs);
                        auto bs = G.block_swap(V1, V2, s);
                        V1 = bs.first; V2 = bs.second;
                        if (do_grow) { auto g = G.grow(V1, V2); V1 = g.first; V2 = g.second; }
                    }
                    return {1060, true};
                };

                auto [cur_sc, cur_cyc] = eval(cur);
                for (int it = 0; it < 150 && !cur_cyc; it++) {
                    Digraph nxt = cur;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if ((u < k && v < k && u > v) || (u >= k && v >= k && u > v)) swap(u, v);
                    if (nxt.has_arc(u, v)) nxt.del_arc(u, v);
                    else nxt.add_arc(u, v);
                    if (!nxt.is_sf()) continue;
                    auto [ns, nc] = eval(nxt);
                    if (ns >= cur_sc || (rng() % 20 == 0)) { cur = nxt; cur_sc = ns; cur_cyc = nc; }
                }
                if (!do_grow) {
                    if (cur_cyc) {
                        found_cycle_nogrow++;
                        if (wit_ng.n == 0 || n < wit_ng.n) { wit_ng = cur; wit_ng_v1 = V1_0; }
                    } else max_steps_nogrow = max(max_steps_nogrow, cur_sc);
                } else {
                    if (cur_cyc) {
                        found_cycle_grow++;
                        if (wit_g.n == 0 || n < wit_g.n) { wit_g = cur; wit_g_v1 = V1_0; }
                    } else max_steps_grow = max(max_steps_grow, cur_sc);
                }
            }
        }
    }
    cout << "SA SymProj-BS (noGrow): cycles=" << found_cycle_nogrow << " max_steps=" << max_steps_nogrow << "\n";
    if (wit_ng.n > 0) { cout << "  wit(noGrow): "; wit_ng.print_arcs(); cout << "  V1_0=" << wit_ng_v1 << "\n"; }
    cout << "SA SymProj-BS (withGrow): cycles=" << found_cycle_grow << " max_steps=" << max_steps_grow << "\n";
    if (wit_g.n > 0) { cout << "  wit(withGrow): "; wit_g.print_arcs(); cout << "  V1_0=" << wit_g_v1 << "\n"; }
    return 0;
}
