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
    u32 compute_sym_obs(u32 V1, u32 V2) const {
        u32 nplusV1 = 0, m = V1;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; nplusV1 |= out[v]; }
        u32 X = V2 & ~nplusV1;
        return dag_kernel(V2) & dag_kernel(X);
    }
    pair<u32, u32> block_swap(u32 V1, u32 V2, int s) const {
        u32 S = 0, m = V1;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & V2) == (1u << s)) S |= (1u << v); }
        return {(V1 & ~S) | (1u << s), (V2 & ~(1u << s)) | S};
    }
    void print_mask(u32 m) const {
        cout << "{"; bool f = true;
        for (int i = 0; i < n; i++) if ((m >> i) & 1u) { if (!f) cout << ","; cout << i; f = false; }
        cout << "}";
    }
    void print_arcs() const {
        cout << "n=" << n << " arcs=["; bool first = true;
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (has_arc(u, v)) { if (!first) cout << ","; cout << "(" << u << "," << v << ")"; first = false; }
        cout << "]\n";
    }
};

// Check if the FULL nondeterministic SymProj-BS graph on ALL CIC states has ANY cycle!
pair<int, u32> check_nondet_sym_cycle(const Digraph& D) {
    u32 all = (1u << D.n) - 1;
    // 0=unvisited, 1=in_stack, 2=done
    unordered_map<u32, int> state;
    int max_depth = 0;
    u32 cyc_v1 = 0;
    bool has_cyc = false;

    function<int(u32)> dfs = [&](u32 V1) -> int {
        auto it = state.find(V1);
        if (it != state.end()) {
            if (it->second == 1) { has_cyc = true; cyc_v1 = V1; return 1000; }
            return 0;
        }
        state[V1] = 1;
        u32 V2 = all ^ V1;
        u32 obs = D.compute_sym_obs(V1, V2);
        int best = 0;
        u32 m = obs;
        while (m) {
            int s = __builtin_ctz(m); m &= m - 1;
            auto bs = D.block_swap(V1, V2, s);
            int d = 1 + dfs(bs.first);
            if (d > best) best = d;
            if (has_cyc) break;
        }
        state[V1] = 2;
        return best;
    };

    for (u32 V1 = 0; V1 < all; V1++) {
        u32 V2 = all ^ V1;
        if (!D.is_acyclic(V1) || !D.is_acyclic(V2) || !D.is_cross_in_covered(V1, V2)) continue;
        if (D.compute_sym_obs(V1, V2) == 0) continue;
        if (!state.count(V1)) {
            int d = dfs(V1);
            max_depth = max(max_depth, d);
            if (has_cyc) return {1000, cyc_v1};
        }
    }
    return {max_depth, 0};
}

int main() {
    mt19937_64 rng(314159265);
    int best_depth = 0;
    int found_cyc = 0;
    Digraph wit_cyc; u32 wit_v1 = 0;
    Digraph wit_deep;

    for (int n = 6; n <= 10; n++) {
        int k = n / 2;
        int restarts = (n <= 8) ? 120 : 60;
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

            auto [cd, cv] = check_nondet_sym_cycle(cur);
            for (int it = 0; it < 60 && cd < 1000; it++) {
                Digraph nxt = cur;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((u < k && v < k && u > v) || (u >= k && v >= k && u > v)) swap(u, v);
                if (nxt.has_arc(u, v)) nxt.del_arc(u, v);
                else nxt.add_arc(u, v);
                if (!nxt.is_sf()) continue;
                auto [nd, nv] = check_nondet_sym_cycle(nxt);
                if (nd >= cd || (rng() % 25 == 0)) { cur = nxt; cd = nd; cv = nv; }
            }
            if (cd >= 1000) {
                found_cyc++;
                if (wit_cyc.n == 0 || n < wit_cyc.n) { wit_cyc = cur; wit_v1 = cv; }
            } else if (cd > best_depth) {
                best_depth = cd; wit_deep = cur;
            }
        }
    }
    cout << "Nondeterministic SymProj-BS SA (n=6..10): cycles=" << found_cyc << " max_dag_depth=" << best_depth << "\n";
    if (wit_cyc.n > 0) {
        cout << "FOUND NONDET SYMPROJ-BS CYCLE at n=" << wit_cyc.n << "!\n";
        wit_cyc.print_arcs();
        cout << "  V1="; wit_cyc.print_mask(wit_v1); cout << "\n";
    }
    if (wit_deep.n > 0) {
        cout << "Deepest DAG path (" << best_depth << "): "; wit_deep.print_arcs();
    }
    return 0;
}
