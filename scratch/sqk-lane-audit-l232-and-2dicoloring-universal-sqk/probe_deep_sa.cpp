#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_acyclic(u32 mask) const {
        u32 rem = mask;
        while (rem) {
            u32 srcs = 0, m = rem;
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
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
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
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
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            K |= srcs;
            u32 cov = srcs, s = srcs;
            while (s) { int v = __builtin_ctz(s); s &= s - 1; cov |= (out[v] & rem); }
            rem &= ~cov;
        }
        return K;
    }
    u32 Nplus_closed(u32 S) const {
        u32 res = S, m = S;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; res |= out[v]; }
        return res;
    }
    u32 Nplus_le2(u32 S) const { return Nplus_closed(Nplus_closed(S)); }
    bool is_indep(u32 S) const {
        u32 m = S;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if (out[v] & S) return false; }
        return true;
    }
    bool is_qk(u32 S) const {
        u32 all = (1u << n) - 1;
        return is_indep(S) && Nplus_le2(S) == all;
    }
    bool is_strong_p(u32 Q1, u32 Q2) const {
        u32 all = (1u << n) - 1;
        return (Q1 & Q2) == 0 && is_qk(Q1) && is_qk(Q2) &&
               ((Nplus_closed(Q1) | Nplus_closed(Q2)) == all);
    }
    bool is_cross_in_covered(u32 V1, u32 V2) const {
        u32 m = V1;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & V2) == 0) return false; }
        return true;
    }
    pair<u32, u32> project_topo(u32 V1, u32 V2) const {
        auto ord = topo_order(V1);
        for (int v : ord) {
            if ((in[v] & V2) == 0) { V1 &= ~(1u << v); V2 |= (1u << v); }
        }
        return {V1, V2};
    }
    u32 compute_U(u32 V1, u32 V2) const { return V2 & ~Nplus_le2(dag_kernel(V1)); }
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
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((in[v] & V2) == (1u << s)) S |= (1u << v);
        }
        return {(V1 & ~S) | (1u << s), (V2 & ~(1u << s)) | S};
    }
    void print_mask(u32 m) const {
        cout << "{";
        bool f = true;
        for (int i = 0; i < n; i++) if ((m >> i) & 1u) { if (!f) cout << ","; cout << i; f = false; }
        cout << "}";
    }
    void print_arcs() const {
        cout << "n=" << n << " arcs=[";
        bool first = true;
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (has_arc(u, v)) {
                    if (!first) cout << ",";
                    cout << "(" << u << "," << v << ")";
                    first = false;
                }
        cout << "]\n";
    }
};

int main() {
    {
        Digraph D(8);
        vector<pair<int,int>> arcs = {{0,2},{0,3},{0,7},{1,6},{1,7},{3,4},{3,6},{3,7},{4,2},{4,5},{4,7},{5,0},{5,6},{7,1}};
        for (auto [u,v] : arcs) D.add_arc(u, v);
        u32 all = (1u << 8) - 1;
        u32 V1 = 15, V2 = all ^ V1;
        auto p = D.project_topo(V1, V2);
        auto g = D.grow(p.first, p.second);
        V1 = g.first; V2 = g.second;
        cout << "=== Inspecting n=8 Grow+BS Cycle Witness ===\n";
        bool ori = true;
        for (int u = 0; u < 8; u++) for (int v = u+1; v < 8; v++) if (D.has_arc(u,v) && D.has_arc(v,u)) ori = false;
        cout << "SF=" << D.is_sf() << " oriented=" << ori << "\n";
        unordered_map<u32, int> seen;
        for (int step = 0; step < 15; step++) {
            u32 U = D.compute_U(V1, V2);
            u32 K2 = D.dag_kernel(V2);
            u32 obs = D.compute_sym_obs(V1, V2);
            auto sp = D.project_topo(V2, V1);
            u32 U_side = D.compute_U(sp.first, sp.second);
            cout << "step " << step << ": V1="; D.print_mask(V1);
            cout << " U="; D.print_mask(U);
            cout << " K2="; D.print_mask(K2);
            cout << " SymObs="; D.print_mask(obs);
            cout << " U_side="; D.print_mask(U_side);
            if (seen.count(V1)) { cout << " [CYCLE period=" << step - seen[V1] << "]\n"; break; }
            seen[V1] = step;
            int s = __builtin_ctz(U);
            auto bs = D.block_swap(V1, V2, s);
            u32 K2p = D.dag_kernel(bs.second);
            cout << " -> swap s=" << s << " DisjK2=" << ((K2 & K2p) == 0) << " SP=" << D.is_strong_p(K2, K2p) << "\n";
            auto g2 = D.grow(bs.first, bs.second);
            V1 = g2.first; V2 = g2.second;
        }
    }

    mt19937_64 rng(123456789);
    cout << "\n=== Testing SymProj-Block-Swap (step on s in K2 cap ker(D[X])) ===\n";
    int sym_bs_tested = 0, sym_bs_cycles = 0, sym_bs_cycles_with_grow = 0;
    int sym_bs_max_steps = 0;
    Digraph sym_bs_wit; u32 sym_bs_wit_V1 = 0;
    for (int n = 6; n <= 16; n++) {
        int trials = (n <= 12) ? 3000 : 1500;
        u32 all = (1u << n) - 1;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            int k = 1 + (rng() % (n - 1));
            uniform_real_distribution<double> U(0.0, 1.0);
            double pi = 0.2 + 0.45 * U(rng), pb = 0.15 + 0.40 * U(rng);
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
            sym_bs_tested++;
            u32 V1_0 = (1u << k) - 1;
            {
                auto p = D.project_topo(V1_0, all ^ V1_0);
                u32 V1 = p.first, V2 = p.second;
                unordered_set<u32> seen;
                bool ok = false;
                for (int st = 0; st < 100; st++) {
                    u32 obs = D.compute_sym_obs(V1, V2);
                    if (obs == 0) { ok = true; sym_bs_max_steps = max(sym_bs_max_steps, st); break; }
                    if (seen.count(V1)) break;
                    seen.insert(V1);
                    int s = __builtin_ctz(obs);
                    auto bs = D.block_swap(V1, V2, s);
                    V1 = bs.first; V2 = bs.second;
                }
                if (!ok) {
                    sym_bs_cycles++;
                    if (sym_bs_wit.n == 0 || n < sym_bs_wit.n) { sym_bs_wit = D; sym_bs_wit_V1 = V1_0; }
                }
            }
            {
                auto p = D.project_topo(V1_0, all ^ V1_0);
                auto g = D.grow(p.first, p.second);
                u32 V1 = g.first, V2 = g.second;
                unordered_set<u32> seen;
                bool ok = false;
                for (int st = 0; st < 100; st++) {
                    u32 obs = D.compute_sym_obs(V1, V2);
                    if (obs == 0) { ok = true; break; }
                    if (seen.count(V1)) break;
                    seen.insert(V1);
                    int s = __builtin_ctz(obs);
                    auto bs = D.block_swap(V1, V2, s);
                    auto g2 = D.grow(bs.first, bs.second);
                    V1 = g2.first; V2 = g2.second;
                }
                if (!ok) sym_bs_cycles_with_grow++;
            }
        }
    }
    cout << "sym_bs_tested=" << sym_bs_tested
         << " cycles(noGrow)=" << sym_bs_cycles
         << " cycles(withGrow)=" << sym_bs_cycles_with_grow
         << " max_steps=" << sym_bs_max_steps << "\n";
    if (sym_bs_wit.n > 0) {
        cout << "Smallest SymProj-BS cycle (noGrow): ";
        sym_bs_wit.print_arcs();
        cout << "  V1_0=" << sym_bs_wit_V1 << "\n";
    }

    cout << "\n=== SA hunting all-CIC-fail-(K2 <= N^+(V1)) (n=6..9) ===\n";
    int sa_no_K2_cov = 0;
    Digraph wit_no_K2_cov;
    for (int n = 6; n <= 9; n++) {
        u32 all = (1u << n) - 1;
        int k = n / 2;
        for (int restart = 0; restart < 100; restart++) {
            Digraph cur(n);
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) if (U(rng) < 0.4) cur.add_arc(i, j);
            for (int i = k; i < n; i++) for (int j = i + 1; j < n; j++) if (U(rng) < 0.4) cur.add_arc(i, j);
            for (int i = 0; i < k; i++) for (int j = k; j < n; j++) {
                double r = U(rng); if (r < 0.2) cur.add_arc(i,j); else if (r < 0.4) cur.add_arc(j,i);
            }
            for (int i = 0; i < k; i++) if (cur.in[i] == 0) cur.add_arc(k + (rng() % (n - k)), i);
            for (int j = k; j < n; j++) if (cur.in[j] == 0) cur.add_arc(rng() % k, j);

            auto count_good = [&](const Digraph& G) -> int {
                int cnt = 0;
                for (u32 V1 = 0; V1 < all; V1++) {
                    u32 V2 = all ^ V1;
                    if (!G.is_acyclic(V1) || !G.is_acyclic(V2) || !G.is_cross_in_covered(V1, V2)) continue;
                    u32 K2 = G.dag_kernel(V2);
                    bool ok = true;
                    u32 mk = K2;
                    while (mk) { int v = __builtin_ctz(mk); mk &= mk - 1; if ((G.in[v] & V1) == 0) { ok = false; break; } }
                    if (ok) cnt++;
                }
                return cnt;
            };
            int cur_g = count_good(cur);
            for (int iter = 0; iter < 80; iter++) {
                if (cur_g == 0) break;
                Digraph nxt = cur;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((u < k && v < k && u > v) || (u >= k && v >= k && u > v)) swap(u, v);
                if (nxt.has_arc(u, v)) nxt.del_arc(u, v);
                else nxt.add_arc(u, v);
                if (!nxt.is_sf()) continue;
                int ng = count_good(nxt);
                if (ng <= cur_g || (rng() % 25 == 0)) { cur = nxt; cur_g = ng; }
            }
            if (cur_g == 0) {
                sa_no_K2_cov++;
                if (wit_no_K2_cov.n == 0) wit_no_K2_cov = cur;
            }
        }
    }
    cout << "SA all-CIC-fail-(K2 <= N^+(V1)) count: " << sa_no_K2_cov << "\n";
    if (wit_no_K2_cov.n > 0) { cout << "Witness: "; wit_no_K2_cov.print_arcs(); }
    return 0;
}
