#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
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
    bool is_oriented() const {
        for (int u = 0; u < n; ++u)
            if (out[u] & in[u]) return false;
        return true;
    }
    bool is_source_free() const {
        for (int u = 0; u < n; ++u)
            if (in[u] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int u = 0; u < n; ++u)
            if (out[u] == 0) return false;
        return true;
    }
};

struct PeelRes {
    int pure_m, peel_m;
};

PeelRes eval_is(const Digraph& D, u64 I_mask) {
    u64 full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1ULL));
    u64 NpI = I_mask, tmp = I_mask;
    while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; NpI |= D.out[u]; }
    u64 rem0 = full & ~NpI, S_mask = 0;
    tmp = rem0;
    while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((D.in[v] & rem0) == 0) S_mask |= (1ULL << v); }
    u64 outS = 0; tmp = S_mask;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; outS |= D.out[s]; }
    u64 U = NpI | S_mask | outS;
    int S_cnt = __builtin_popcountll(S_mask);
    int a_pure = __builtin_popcountll(I_mask & ~outS);
    int pure_m = __builtin_popcountll(U) - 2 * (S_cnt + a_pure);

    u64 H = full & ~U, Qpeel = 0, outQpeel = 0;
    while (H) {
        u64 srcs = 0, t = H;
        while (t) { int v = __builtin_ctzll(t); t &= t - 1; if ((D.in[v] & H) == 0) srcs |= (1ULL << v); }
        if (!srcs) break;
        u64 iso = 0; t = srcs;
        while (t) { int v = __builtin_ctzll(t); t &= t - 1; if ((D.out[v] & H) == 0) iso |= (1ULL << v); }
        if (iso) { H &= ~iso; continue; }
        int best_v = -1, best_sc = -1;
        u64 alive_I = I_mask & ~(outS | outQpeel);
        t = srcs;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            int sc = __builtin_popcountll(D.out[v] & H) * 4 + __builtin_popcountll(D.out[v] & alive_I) * 2;
            if (sc > best_sc) { best_sc = sc; best_v = v; }
        }
        Qpeel |= (1ULL << best_v);
        outQpeel |= D.out[best_v];
        H &= ~((1ULL << best_v) | (D.out[best_v] & H));
    }
    int a_peel = __builtin_popcountll(I_mask & ~(outS | outQpeel));
    int peel_m = (D.n - __builtin_popcountll(H)) - 2 * (S_cnt + __builtin_popcountll(Qpeel) + a_peel);
    return {pure_m, peel_m};
}

PeelRes eval_arc(const Digraph& D, int u, int v) {
    u64 full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1ULL));
    u64 X = (1ULL << u) | (1ULL << v);
    u64 NpX = X | D.out[u] | D.out[v];
    u64 rem0 = full & ~NpX, S_mask = 0, tmp = rem0;
    while (tmp) { int w = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((D.in[w] & rem0) == 0) S_mask |= (1ULL << w); }
    u64 outS = 0; tmp = S_mask;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; outS |= D.out[s]; }
    u64 U = NpX | S_mask | outS;
    int S_cnt = __builtin_popcountll(S_mask);
    int a_pure = ((X & outS) == X) ? 0 : 1;
    int pure_m = __builtin_popcountll(U) - 2 * (S_cnt + a_pure);

    u64 H = full & ~U, Qpeel = 0, outQpeel = 0;
    while (H) {
        u64 srcs = 0, t = H;
        while (t) { int w = __builtin_ctzll(t); t &= t - 1; if ((D.in[w] & H) == 0) srcs |= (1ULL << w); }
        if (!srcs) break;
        u64 iso = 0; t = srcs;
        while (t) { int w = __builtin_ctzll(t); t &= t - 1; if ((D.out[w] & H) == 0) iso |= (1ULL << w); }
        if (iso) { H &= ~iso; continue; }
        int best_w = -1, best_d = -1; t = srcs;
        while (t) { int w = __builtin_ctzll(t); t &= t - 1; int d = __builtin_popcountll(D.out[w] & H); if (d > best_d) { best_d = d; best_w = w; } }
        Qpeel |= (1ULL << best_w);
        outQpeel |= D.out[best_w];
        H &= ~((1ULL << best_w) | (D.out[best_w] & H));
    }
    int a_peel = ((X & (outS | outQpeel)) == X) ? 0 : 1;
    int peel_m = (D.n - __builtin_popcountll(H)) - 2 * (S_cnt + __builtin_popcountll(Qpeel) + a_peel);
    return {pure_m, peel_m};
}

void report(const string& name, const Digraph& D) {
    int t1p = -1e9, t1l = -1e9, t2p = -1e9, t2l = -1e9, ap = -1e9, al = -1e9;
    for (int u = 0; u < D.n; ++u) {
        auto r = eval_is(D, 1ULL << u);
        t1p = max(t1p, r.pure_m); t1l = max(t1l, r.peel_m);
    }
    t2p = t1p; t2l = t1l;
    for (int u = 0; u < D.n; ++u)
        for (int v = u + 1; v < D.n; ++v)
            if (!D.has_arc(u, v) && !D.has_arc(v, u)) {
                auto r = eval_is(D, (1ULL << u) | (1ULL << v));
                t2p = max(t2p, r.pure_m); t2l = max(t2l, r.peel_m);
            }
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) {
                auto r = eval_arc(D, u, v);
                ap = max(ap, r.pure_m); al = max(al, r.peel_m);
            }
    cout << left << setw(30) << name << " n=" << setw(2) << D.n
         << " ori=" << D.is_oriented() << " sf=" << D.is_source_free() << " snkF=" << D.is_sink_free()
         << " | t1:" << setw(3) << t1p << "/" << setw(3) << t1l
         << " t2IS:" << setw(3) << t2p << "/" << setw(3) << t2l
         << " arc:" << setw(3) << ap << "/" << setw(3) << al << "\n";
}

// Same-layer partners: C_k[I_r] + q partners per vertex pointing to (a+1)%r in SAME layer c
Digraph make_same_layer(int k, int r, int q, bool point_all_other) {
    int base = k * r;
    Digraph D(base * (q + 1));
    for (int c = 0; c < k; ++c) {
        int nc = (c + 1) % k;
        for (int a = 0; a < r; ++a)
            for (int b = 0; b < r; ++b)
                D.add_arc(c * r + a, nc * r + b);
    }
    for (int c = 0; c < k; ++c) {
        for (int a = 0; a < r; ++a) {
            int u = c * r + a;
            for (int j = 0; j < q; ++j) {
                int p = base + u * q + j;
                D.add_arc(u, p);
                if (!point_all_other) {
                    D.add_arc(p, c * r + (a + 1) % r);
                } else {
                    for (int b = 0; b < r; ++b)
                        if (b != a) D.add_arc(p, c * r + b);
                }
            }
        }
    }
    return D;
}

// Variant: C_k[I_r] + q partners, where partner p of u=(c,a) points to (c, (a+1)%r) AND ALSO points to (c-1, all)?
// Wait: what if we have TWO hubs per layer + leaves, and leaves point to a SEPARATE hub with no leaves?
// Let's test: Base B = P_7 (7v) or C_3[I_r], each u in B has q leaves L_u, and L_u -> some vertices in B
// Specifically, what if B = C_3[T_3] (9v, 3 layers of 3-cycles) and L_u -> next vertex in its own T_3!
Digraph make_ck_tm_samelayer(int k, int m, int q) {
    int base = k * m;
    Digraph D(base * (q + 1));
    for (int c = 0; c < k; ++c) {
        int nc = (c + 1) % k;
        for (int a = 0; a < m; ++a)
            for (int b = 0; b < m; ++b)
                D.add_arc(c * m + a, nc * m + b);
        // Inside layer c: directed cycle / tournament
        for (int a = 0; a < m; ++a)
            for (int d = 1; d <= (m - 1) / 2; ++d)
                D.add_arc(c * m + a, c * m + (a + d) % m);
    }
    for (int c = 0; c < k; ++c) {
        for (int a = 0; a < m; ++a) {
            int u = c * m + a;
            for (int j = 0; j < q; ++j) {
                int p = base + u * q + j;
                D.add_arc(u, p);
                D.add_arc(p, c * m + (a + 1) % m);
            }
        }
    }
    return D;
}

// What if L_u points to ALL other vertices of layer c AND also to L_{u'}?
// Wait: let's test C_k[I_r] where L_u -> (c, a+1) AND L_{u} -> L_{c, a-1}? No, that changes d^-(L).
// What if we add a partner cycle: u -> L_u -> next_u, AND each partner p in L_u ALSO points to some core vertices in V_{c-1}?
// Let's test C_3[I_2] + q partners with L_{c,a} -> (c, 1-a) AND L_{c,a} -> V_{c-1}? Wait: V_{c-1} -> (c,a), not to L_{c,a}!
// So L_{c,a} -> V_{c-1} is ORIENTED!!
Digraph make_same_layer_back(int k, int r, int q) {
    int base = k * r;
    Digraph D(base * (q + 1));
    for (int c = 0; c < k; ++c) {
        int nc = (c + 1) % k;
        for (int a = 0; a < r; ++a)
            for (int b = 0; b < r; ++b)
                D.add_arc(c * r + a, nc * r + b);
    }
    for (int c = 0; c < k; ++c) {
        int pc = (c + k - 1) % k;
        for (int a = 0; a < r; ++a) {
            int u = c * r + a;
            for (int j = 0; j < q; ++j) {
                int p = base + u * q + j;
                D.add_arc(u, p);
                D.add_arc(p, c * r + (a + 1) % r);
                for (int b = 0; b < r; ++b)
                    D.add_arc(p, pc * r + b);
            }
        }
    }
    return D;
}

int main() {
    cout << "=== SAME-LAYER C_k[I_r] + q-PARTNERS ===\n";
    for (int k : {3, 4, 5}) {
        for (int r : {2, 3, 4}) {
            for (int q : {2, 3}) {
                if (k * r * (q + 1) > 60) continue;
                report("SL-C" + to_string(k) + "[I" + to_string(r) + "]+" + to_string(q) + "p1", make_same_layer(k, r, q, false));
                if (r >= 3)
                    report("SL-C" + to_string(k) + "[I" + to_string(r) + "]+" + to_string(q) + "pA", make_same_layer(k, r, q, true));
            }
        }
    }
    cout << "\n=== SAME-LAYER C_k[T_m] + q-PARTNERS ===\n";
    for (int k : {3, 4}) {
        for (int m : {3, 5}) {
            for (int q : {2, 3}) {
                if (k * m * (q + 1) > 60) continue;
                report("SL-C" + to_string(k) + "[T" + to_string(m) + "]+" + to_string(q) + "p", make_ck_tm_samelayer(k, m, q));
            }
        }
    }
    cout << "\n=== SAME-LAYER + BACK-ARCS C_k[I_r] + q-PARTNERS ===\n";
    for (int k : {3, 4}) {
        for (int r : {2, 3}) {
            for (int q : {2, 3}) {
                if (k * r * (q + 1) > 60) continue;
                report("SLB-C" + to_string(k) + "[I" + to_string(r) + "]+" + to_string(q) + "p", make_same_layer_back(k, r, q));
            }
        }
    }
    return 0;
}
