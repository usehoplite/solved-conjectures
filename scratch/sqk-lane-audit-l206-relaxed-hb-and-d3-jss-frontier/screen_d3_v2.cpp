#include <bits/stdc++.h>
using namespace std;

using Mask = uint32_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sf(Mask sub) const {
        for (int v = 0; v < n; ++v)
            if (((sub >> v) & 1u) && (in[v] & sub) == 0) return false;
        return true;
    }
    bool is_sc() const {
        Mask all = (1u << n) - 1u;
        Mask vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; Mask nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; Mask nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == all;
    }
};

Digraph gen_rand_ori_sc_d3(int n, bool cap_in, mt19937_64 &rng) {
    while (true) {
        Digraph D(n);
        vector<int> deg(n, 0), perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < n; ++i) {
            int u = perm[i], v = perm[(i + 1) % n];
            D.add_arc(u, v);
            if (cap_in) deg[v]++; else deg[u]++;
        }
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (!((D.out[u] >> v) & 1u) && !((D.out[v] >> u) & 1u))
                    pairs.push_back({u, v});
        shuffle(pairs.begin(), pairs.end(), rng);
        double p = uniform_real_distribution<double>(0.15, 0.85)(rng);
        uniform_real_distribution<double> u01(0.0, 1.0);
        for (auto [u, v] : pairs) {
            if (u01(rng) > p) continue;
            if (rng() & 1) swap(u, v);
            int key = cap_in ? v : u;
            if (deg[key] < 3) { D.add_arc(u, v); deg[key]++; }
            else {
                int key2 = cap_in ? u : v;
                if (deg[key2] < 3) { D.add_arc(v, u); deg[key2]++; }
            }
        }
        if (D.is_sc()) return D;
    }
}

// Precomputed H-subdigraph reachability
struct SubInfo {
    int n;
    Mask sub;
    Mask adj[20], r2_in[20], r2_out[20]; // r2_in[v] = {x in sub : dist_H(x,v) <= 2}
    SubInfo(const Digraph &D, Mask sub) : n(D.n), sub(sub) {
        for (int v = 0; v < n; ++v) {
            adj[v] = ((D.out[v] | D.in[v]) & sub) | (1u << v);
            Mask in1 = (D.in[v] & sub) | (1u << v);
            Mask in2 = in1;
            for (int w = 0; w < n; ++w) if ((D.in[v] & sub) & (1u << w)) in2 |= (D.in[w] & sub);
            r2_in[v] = in2;
            Mask out1 = (D.out[v] & sub) | (1u << v);
            Mask out2 = out1;
            for (int w = 0; w < n; ++w) if ((D.out[v] & sub) & (1u << w)) out2 |= (D.out[w] & sub);
            r2_out[v] = out2;
        }
    }
    // Are b and u QK-incompatible in H given A cap Q == empty?
    bool qk_incompat(int b, int u, Mask A) const {
        if (adj[b] & (1u << u)) return true; // directly adjacent or equal
        Mask forb = A | adj[b] | adj[u];
        Mask reached = r2_out[b] | r2_out[u];
        Mask unreached = sub & ~reached;
        while (unreached) {
            int w = __builtin_ctz(unreached); unreached &= unreached - 1;
            if ((r2_in[w] & ~forb) == 0) return true;
        }
        return false;
    }
    // Standard half-blocker
    bool has_hb_std(const Digraph &D, Mask A, Mask B) const {
        if (B == 0 || __builtin_popcount(B) == 1) return true;
        for (int c = 0; c < n; ++c) {
            if (!((sub >> c) & 1u)) continue;
            Mask U = ((D.in[c] | (1u << c)) & sub) & ~A;
            if (U & B) continue;
            bool ok = true;
            for (int b = 0; b < n; ++b) {
                if (!((B >> b) & 1u)) continue;
                if ((U & ~(adj[b] & ~(1u << b))) != 0) { ok = false; break; }
            }
            if (ok) return true;
        }
        return false;
    }
    // QK-Incompatibility half-blocker (HB+)
    bool has_hb_plus(const Digraph &D, Mask A, Mask B) const {
        if (B == 0 || __builtin_popcount(B) == 1) return true;
        for (int c = 0; c < n; ++c) {
            if (!((sub >> c) & 1u)) continue;
            Mask U = ((D.in[c] | (1u << c)) & sub) & ~A;
            if (U & B) continue;
            bool ok = true;
            for (int b = 0; b < n; ++b) {
                if (!((B >> b) & 1u)) continue;
                Mask rem = U & ~adj[b];
                while (rem) {
                    int u = __builtin_ctz(rem); rem &= rem - 1;
                    if (!qk_incompat(b, u, A)) { ok = false; break; }
                }
                if (!ok) break;
            }
            if (ok) return true;
        }
        return false;
    }
    // 2-reach check levels for b in B:
    // level 0: 3.1++ (exists a in A with b not in r2_in[a] and r2_in[a] \ (A u N^-(A)) <= adj[b])
    // level 1: Any-v (exists ANY v in sub \ r2_out[b] with r2_in[v] cap F_b == 0)
    // level 2: Pair-v (exists v1, v2 in sub \ r2_out[b] with R2(v1), R2(v2) disjoint & complete)
    bool r2_check(const Digraph &D, Mask A, int b, int level) const {
        if (D.out[b] & A) return true;
        Mask in_A = 0;
        for (int a = 0; a < n; ++a) if ((A >> a) & 1u) in_A |= (D.in[a] & sub);
        Mask Fb = sub & ~(A | in_A | adj[b]);
        if (level == 0) {
            for (int a = 0; a < n; ++a) {
                if (!((A >> a) & 1u)) continue;
                if ((r2_out[b] >> a) & 1u) continue;
                if ((r2_in[a] & Fb) == 0) return true;
            }
            return false;
        }
        // level >= 1: Any-v
        Mask unreached = sub & ~r2_out[b];
        vector<Mask> reqs;
        while (unreached) {
            int v = __builtin_ctz(unreached); unreached &= unreached - 1;
            Mask r = r2_in[v] & Fb;
            if (r == 0) return true;
            if (level >= 2) reqs.push_back(r);
        }
        if (level < 2) return false;
        // Pair-v: check if any two req sets are disjoint & completely adjacent
        int m = reqs.size();
        for (int i = 0; i < m; ++i) {
            for (int j = i + 1; j < m; ++j) {
                Mask R1 = reqs[i], R2 = reqs[j];
                if (R1 & R2) continue;
                bool comp = true;
                Mask tmp = R1;
                while (tmp) {
                    int x = __builtin_ctz(tmp); tmp &= tmp - 1;
                    if ((R2 & ~adj[x]) != 0) { comp = false; break; }
                }
                if (comp) return true;
            }
        }
        return false;
    }
};

bool has_proper_module(const Digraph &D) {
    int n = D.n; Mask all = (1u << n) - 1u;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v) {
            Mask M = (1u << u) | (1u << v);
            bool changed = true;
            while (changed) {
                changed = false;
                Mask outM = all & ~M;
                for (int x = 0; x < n; ++x) {
                    if (!((outM >> x) & 1u)) continue;
                    Mask a = D.out[x] & M, b = D.in[x] & M;
                    if ((a != 0 && a != M) || (b != 0 && b != M)) { M |= (1u << x); changed = true; }
                }
            }
            if (M != all) return true;
        }
    return false;
}

bool check_k1(const Digraph &D, bool use_hb_plus, int r2_level) {
    int n = D.n; Mask all = (1u << n) - 1u;
    for (int k = 0; k < n; ++k) {
        Mask H = all & ~(1u << k);
        if (!D.is_sf(H)) continue;
        SubInfo si(D, H);
        Mask A = D.in[k] & H, B = (D.out[k] & H) & ~A;
        bool hb = use_hb_plus ? si.has_hb_plus(D, A, B) : si.has_hb_std(D, A, B);
        if (!hb) continue;
        bool ok = true;
        for (int b = 0; b < n; ++b)
            if (((B >> b) & 1u) && !si.r2_check(D, A, b, r2_level)) { ok = false; break; }
        if (ok) return true;
    }
    return false;
}

bool check_k2(const Digraph &D, bool use_hb_plus, int r2_level) {
    int n = D.n; Mask all = (1u << n) - 1u;
    for (int k1 = 0; k1 < n; ++k1) {
        for (int k2 = k1 + 1; k2 < n; ++k2) {
            if (((D.out[k1] | D.in[k1]) >> k2) & 1u) continue;
            Mask H = all & ~((1u << k1) | (1u << k2));
            if (!D.is_sf(H)) continue;
            SubInfo si(D, H);
            bool ok = true;
            for (int k : {k1, k2}) {
                Mask A = D.in[k] & H, B = (D.out[k] & H) & ~A;
                bool hb = use_hb_plus ? si.has_hb_plus(D, A, B) : si.has_hb_std(D, A, B);
                if (!hb) { ok = false; break; }
                for (int b = 0; b < n; ++b)
                    if (((B >> b) & 1u) && !si.r2_check(D, A, b, r2_level)) { ok = false; break; }
                if (!ok) break;
            }
            if (ok) return true;
        }
    }
    return false;
}

void run_bench(int n, bool cap_in, int N, uint64_t seed) {
    mt19937_64 rng(seed);
    int c_31pp = 0, c_anyv = 0, c_pairv = 0, c_hbp_0 = 0, c_hbp_1 = 0, c_hbp_2 = 0, c_k2_hbp2 = 0, c_all = 0;
    for (int it = 0; it < N; ++it) {
        Digraph D = gen_rand_ori_sc_d3(n, cap_in, rng);
        bool b0 = check_k1(D, false, 0);
        bool b1 = check_k1(D, false, 1);
        bool b2 = check_k1(D, false, 2);
        bool h0 = check_k1(D, true,  0);
        bool h1 = check_k1(D, true,  1);
        bool h2 = check_k1(D, true,  2);
        bool k2 = h2 ? true : check_k2(D, true, 2);
        if (b0) c_31pp++;
        if (b1) c_anyv++;
        if (b2) c_pairv++;
        if (h0) c_hbp_0++;
        if (h1) c_hbp_1++;
        if (h2) c_hbp_2++;
        if (k2) c_k2_hbp2++;
        if (k2 || has_proper_module(D)) c_all++;
    }
    cout << fixed << setprecision(1);
    cout << (cap_in ? "Delta^-<=3" : "Delta^+<=3") << " n=" << n << " (N=" << N << "): "
         << "3.1++=" << 100.0*c_31pp/N << "% | "
         << "AnyV=" << 100.0*c_anyv/N << "% | "
         << "PairV=" << 100.0*c_pairv/N << "% | "
         << "HB+3.1++=" << 100.0*c_hbp_0/N << "% | "
         << "HB+AnyV=" << 100.0*c_hbp_1/N << "% | "
         << "HB+PairV=" << 100.0*c_hbp_2/N << "% | "
         << "K1+K2=" << 100.0*c_k2_hbp2/N << "%\n";
}

int main() {
    for (int n : {10, 11, 12}) run_bench(n, false, 2000, 209000 + n);
    for (int n : {10, 11, 12}) run_bench(n, true,  2000, 209100 + n);
    return 0;
}
