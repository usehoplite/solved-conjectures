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
    mt19937_64 rng(7777777);
    // Check ALL CIC states of random 2-dicolorable digraphs on n=6..12 for ANY cycle in the SymProj-BS directed graph!
    // In fact, check if the directed graph on CIC states with edges (V1 -> BS(V1, s) for s in SymObs(V1)) has ANY cycle!
    int total_graphs = 0, total_with_symobs_cycle = 0, total_with_sinkless_symobs_scc = 0;
    Digraph wit_cyc; u32 wit_cyc_v1 = 0;
    int max_dag_path = 0;

    for (int n = 6; n <= 12; n++) {
        u32 all = (1u << n) - 1;
        int trials = (n <= 9) ? 800 : ((n <= 10) ? 400 : 120);
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            int k = 1 + (rng() % (n - 1));
            uniform_real_distribution<double> U(0.0, 1.0);
            double pi = 0.2 + 0.5 * U(rng), pb = 0.12 + 0.35 * U(rng);
            bool ori = (t % 2 == 0);
            for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) if (U(rng) < pi) D.add_arc(i, j);
            for (int i = k; i < n; i++) for (int j = i + 1; j < n; j++) if (U(rng) < pi) D.add_arc(i, j);
            for (int i = 0; i < k; i++) for (int j = k; j < n; j++) {
                if (ori) { double r = U(rng); if (r < pb*0.5) D.add_arc(i,j); else if (r < pb) D.add_arc(j,i); }
                else { if (U(rng) < pb) D.add_arc(i,j); if (U(rng) < pb) D.add_arc(j,i); }
            }
            for (int i = 0; i < k; i++) if (D.in[i] == 0) {
                int j = k + (rng() % (n - k));
                if (!ori || !D.has_arc(i, j)) D.add_arc(j, i);
            }
            for (int j = k; j < n; j++) if (D.in[j] == 0) {
                int i = rng() % k;
                if (!ori || !D.has_arc(j, i)) D.add_arc(i, j);
            }
            if (!D.is_sf()) continue;
            total_graphs++;

            // Find all CIC states with SymObs != 0 and trace their SymProj-BS transitions
            unordered_set<u32> has_obs;
            bool found_cyc = false;
            for (u32 V1 = 0; V1 < all; V1++) {
                u32 V2 = all ^ V1;
                if (!D.is_acyclic(V1) || !D.is_acyclic(V2) || !D.is_cross_in_covered(V1, V2)) continue;
                u32 obs = D.compute_sym_obs(V1, V2);
                if (!obs) continue;
                // Follow lowest-bit s in obs
                unordered_set<u32> seen;
                u32 cur1 = V1, cur2 = V2;
                int steps = 0;
                while (true) {
                    u32 o = D.compute_sym_obs(cur1, cur2);
                    if (!o) { max_dag_path = max(max_dag_path, steps); break; }
                    if (seen.count(cur1)) {
                        found_cyc = true;
                        if (wit_cyc.n == 0 || n < wit_cyc.n) { wit_cyc = D; wit_cyc_v1 = cur1; }
                        break;
                    }
                    seen.insert(cur1);
                    int s = __builtin_ctz(o);
                    auto bs = D.block_swap(cur1, cur2, s);
                    cur1 = bs.first; cur2 = bs.second;
                    steps++;
                }
                if (found_cyc) break;
            }
            if (found_cyc) total_with_symobs_cycle++;
        }
    }
    cout << "Exhaustive-all-CIC-starts scan (n=6..12): graphs=" << total_graphs
         << " with_SymProjBS_cycle=" << total_with_symobs_cycle
         << " max_path_len=" << max_dag_path << "\n";
    if (wit_cyc.n > 0) {
        cout << "Cycle witness found! "; wit_cyc.print_arcs();
        cout << "  V1=" << wit_cyc_v1 << "\n";
    }
    return 0;
}
