#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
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
    u32 compute_X(u32 V1, u32 V2) const {
        u32 nplusV1 = 0, m = V1;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; nplusV1 |= out[v]; }
        return V2 & ~nplusV1;
    }
    u32 compute_sym_obs(u32 V1, u32 V2) const {
        return dag_kernel(V2) & dag_kernel(compute_X(V1, V2));
    }
    pair<u32, u32> block_swap(u32 V1, u32 V2, int s) const {
        u32 S = 0, m = V1;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & V2) == (1u << s)) S |= (1u << v); }
        return {(V1 & ~S) | (1u << s), (V2 & ~(1u << s)) | S};
    }
    u32 dag_srcs(u32 mask) const {
        u32 srcs = 0, m = mask;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; if ((in[v] & mask) == 0) srcs |= (1u << v); }
        return srcs;
    }
    int arcs_between(u32 A, u32 B) const {
        int c = 0; u32 m = A;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; c += __builtin_popcount(out[v] & B); }
        return c;
    }
    void print_mask(u32 m) const {
        cout << "{"; bool f = true;
        for (int i = 0; i < n; i++) if ((m >> i) & 1u) { if (!f) cout << ","; cout << i; f = false; }
        cout << "}";
    }
};

int main() {
    // 1. Inspect n=7 depth-4 trace
    {
        Digraph D(7);
        vector<pair<int,int>> arcs = {{0,1},{0,2},{1,2},{1,4},{1,5},{1,6},{2,3},{3,0},{3,1},{4,2},{6,2}};
        for (auto [u,v] : arcs) D.add_arc(u, v);
        u32 all = (1u << 7) - 1;
        cout << "=== n=7 SymProj-BS transitions ===\n";
        for (u32 V1 = 0; V1 < all; V1++) {
            u32 V2 = all ^ V1;
            if (!D.is_acyclic(V1) || !D.is_acyclic(V2) || !D.is_cross_in_covered(V1, V2)) continue;
            u32 obs = D.compute_sym_obs(V1, V2);
            if (!obs) continue;
            u32 m = obs;
            while (m) {
                int s = __builtin_ctz(m); m &= m - 1;
                auto bs = D.block_swap(V1, V2, s);
                u32 obs2 = D.compute_sym_obs(bs.first, bs.second);
                if (obs2) {
                    cout << "V1="; D.print_mask(V1); cout << " obs="; D.print_mask(obs);
                    cout << " --(" << s << ")--> V1'="; D.print_mask(bs.first); cout << " obs'="; D.print_mask(obs2); cout << "\n";
                }
            }
        }
    }

    // 2. Test candidate potentials across 10,000 SymProj-BS steps
    mt19937_64 rng(55555);
    const char* names[] = {
        "|V1|", "|K2|", "|X|", "|K2 cap X|", "|SymObs|", "|src(V2)|",
        "|V2 \\ src(V2)|", "|K2 \\ src(V2)|", "arcs(V1->V2)", "arcs(V2->V1)",
        "arcs(V2->V2)", "arcs(V1->V1)", "|N+(V1) cap V2|", "|K1|"
    };
    int P = 14;
    vector<int> inc(P, 0), eq(P, 0), dec(P, 0);
    int steps = 0;
    for (int n = 6; n <= 12; n++) {
        u32 all = (1u << n) - 1;
        for (int t = 0; t < 400; t++) {
            Digraph D(n);
            int k = 1 + (rng() % (n - 1));
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) if (U(rng) < 0.35) D.add_arc(i, j);
            for (int i = k; i < n; i++) for (int j = i + 1; j < n; j++) if (U(rng) < 0.35) D.add_arc(i, j);
            for (int i = 0; i < k; i++) for (int j = k; j < n; j++) {
                double p = U(rng); if (p < 0.15) D.add_arc(i,j); else if (p < 0.30) D.add_arc(j,i);
            }
            for (int i = 0; i < k; i++) if (D.in[i] == 0) D.add_arc(k + (rng() % (n - k)), i);
            for (int j = k; j < n; j++) if (D.in[j] == 0) D.add_arc(rng() % k, j);
            if (!D.is_sf()) continue;
            auto feat = [&](u32 V1, u32 V2) -> vector<int> {
                u32 K2 = D.dag_kernel(V2), K1 = D.dag_kernel(V1);
                u32 X = D.compute_X(V1, V2), obs = K2 & D.dag_kernel(X);
                u32 src2 = D.dag_srcs(V2);
                return {
                    __builtin_popcount(V1),
                    __builtin_popcount(K2),
                    __builtin_popcount(X),
                    __builtin_popcount(K2 & X),
                    __builtin_popcount(obs),
                    __builtin_popcount(src2),
                    __builtin_popcount(V2 & ~src2),
                    __builtin_popcount(K2 & ~src2),
                    D.arcs_between(V1, V2),
                    D.arcs_between(V2, V1),
                    D.arcs_between(V2, V2),
                    D.arcs_between(V1, V1),
                    __builtin_popcount(V2 & ~X),
                    __builtin_popcount(K1)
                };
            };
            for (int trial = 0; trial < 30; trial++) {
                u32 V1 = rng() & all;
                u32 V2 = all ^ V1;
                if (!V2 || !D.is_acyclic(V1) || !D.is_acyclic(V2) || !D.is_cross_in_covered(V1, V2)) continue;
                u32 obs = D.compute_sym_obs(V1, V2);
                if (!obs) continue;
                int s = __builtin_ctz(obs);
                auto bs = D.block_swap(V1, V2, s);
                auto f1 = feat(V1, V2), f2 = feat(bs.first, bs.second);
                steps++;
                for (int p = 0; p < P; p++) {
                    if (f2[p] > f1[p]) inc[p]++;
                    else if (f2[p] < f1[p]) dec[p]++;
                    else eq[p]++;
                }
            }
        }
    }
    cout << "\n=== Potential scan over " << steps << " SymProj-BS steps ===\n";
    for (int p = 0; p < P; p++) {
        cout << setw(16) << names[p] << ": inc=" << inc[p] << " eq=" << eq[p] << " dec=" << dec[p] << "\n";
    }
    return 0;
}
