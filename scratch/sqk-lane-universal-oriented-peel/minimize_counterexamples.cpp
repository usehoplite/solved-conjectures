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
    bool is_sc() const {
        u64 full = (n == 64 ? ~0ULL : ((1ULL << n) - 1ULL));
        for (int s = 0; s < n; ++s) {
            u64 vis = 1ULL << s, q = vis;
            while (q) { int u = __builtin_ctzll(q); q &= q - 1; u64 nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
            if (vis != full) return false;
        }
        return true;
    }
    int max_out() const { int r = 0; for (int u = 0; u < n; ++u) r = max(r, __builtin_popcountll(out[u])); return r; }
    int max_in() const { int r = 0; for (int u = 0; u < n; ++u) r = max(r, __builtin_popcountll(in[u])); return r; }
};

int optimal_peel_loop(const Digraph& D, u64 H, u64 I_alive, int S_cnt, int Qp_cnt, bool is_arc) {
    while (H) {
        u64 srcs = 0, t = H;
        while (t) { int v = __builtin_ctzll(t); t &= t - 1; if ((D.in[v] & H) == 0) srcs |= (1ULL << v); }
        if (!srcs) break;
        u64 iso = 0; t = srcs;
        while (t) { int v = __builtin_ctzll(t); t &= t - 1; if ((D.out[v] & H) == 0) iso |= (1ULL << v); }
        if (iso) { H &= ~iso; continue; }
        if (__builtin_popcountll(srcs) == 1) {
            int v = __builtin_ctzll(srcs);
            Qp_cnt++;
            I_alive &= ~D.out[v];
            H &= ~((1ULL << v) | (D.out[v] & H));
            continue;
        }
        int best = -1e9;
        t = srcs;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            int val = optimal_peel_loop(D, H & ~((1ULL << v) | (D.out[v] & H)), I_alive & ~D.out[v], S_cnt, Qp_cnt + 1, is_arc);
            best = max(best, val);
        }
        return best;
    }
    int a_peel = is_arc ? (I_alive ? 1 : 0) : __builtin_popcountll(I_alive);
    int removed = D.n - __builtin_popcountll(H);
    return removed - 2 * (S_cnt + Qp_cnt + a_peel);
}

pair<int,int> eval_is(const Digraph& D, u64 I_mask) {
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
    u64 I_alive = I_mask & ~outS;
    int pure_m = __builtin_popcountll(U) - 2 * (S_cnt + __builtin_popcountll(I_alive));
    int peel_m = optimal_peel_loop(D, full & ~U, I_alive, S_cnt, 0, false);
    return {pure_m, peel_m};
}

pair<int,int> eval_arc(const Digraph& D, int u, int v) {
    u64 full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1ULL));
    u64 X = (1ULL << u) | (1ULL << v);
    u64 NpX = X | D.out[u] | D.out[v];
    u64 rem0 = full & ~NpX, S_mask = 0, tmp = rem0;
    while (tmp) { int w = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((D.in[w] & rem0) == 0) S_mask |= (1ULL << w); }
    u64 outS = 0; tmp = S_mask;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; outS |= D.out[s]; }
    u64 U = NpX | S_mask | outS;
    int S_cnt = __builtin_popcountll(S_mask);
    u64 X_alive = X & ~outS;
    int pure_m = __builtin_popcountll(U) - 2 * (S_cnt + (X_alive ? 1 : 0));
    int peel_m = optimal_peel_loop(D, full & ~U, X_alive, S_cnt, 0, true);
    return {pure_m, peel_m};
}

// General base digraph B blown up by layer sizes r_c, with q_c partners per vertex of layer c pointing to all other vertices of layer c.
Digraph make_blowup_pA(const vector<pair<int,int>>& base_arcs, const vector<int>& r, const vector<int>& q) {
    int k = r.size();
    vector<int> off(k + 1, 0);
    for (int c = 0; c < k; ++c) off[c + 1] = off[c] + r[c];
    int base_n = off[k];
    int total_n = base_n;
    for (int c = 0; c < k; ++c) total_n += r[c] * q[c];
    Digraph D(total_n);
    for (auto [c1, c2] : base_arcs) {
        for (int a = 0; a < r[c1]; ++a)
            for (int b = 0; b < r[c2]; ++b)
                D.add_arc(off[c1] + a, off[c2] + b);
    }
    int cur = base_n;
    for (int c = 0; c < k; ++c) {
        for (int a = 0; a < r[c]; ++a) {
            int u = off[c] + a;
            for (int j = 0; j < q[c]; ++j) {
                int p = cur++;
                D.add_arc(u, p);
                for (int b = 0; b < r[c]; ++b)
                    if (b != a) D.add_arc(p, off[c] + b);
            }
        }
    }
    return D;
}

void check_digraph(const string& name, const Digraph& D) {
    int t1p = -1e9, t1l = -1e9, t2p = -1e9, t2l = -1e9, ap = -1e9, al = -1e9;
    for (int u = 0; u < D.n; ++u) {
        auto res = eval_is(D, 1ULL << u);
        t1p = max(t1p, res.first); t1l = max(t1l, res.second);
    }
    t2p = t1p; t2l = t1l;
    for (int u = 0; u < D.n; ++u)
        for (int v = u + 1; v < D.n; ++v)
            if (!D.has_arc(u, v) && !D.has_arc(v, u)) {
                auto res = eval_is(D, (1ULL << u) | (1ULL << v));
                t2p = max(t2p, res.first); t2l = max(t2l, res.second);
            }
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) {
                auto res = eval_arc(D, u, v);
                ap = max(ap, res.first); al = max(al, res.second);
            }
    cout << left << setw(28) << name << " n=" << setw(2) << D.n
         << " ori=" << D.is_oriented() << " sf=" << D.is_source_free() << " snkF=" << D.is_sink_free() << " SC=" << D.is_sc()
         << " D+=" << setw(2) << D.max_out() << " D-=" << setw(2) << D.max_in()
         << " | t1:" << setw(3) << t1p << "/" << setw(3) << t1l
         << " t2IS:" << setw(3) << t2p << "/" << setw(3) << t2l
         << " arc:" << setw(3) << ap << "/" << setw(3) << al << "\n";
}

int main() {
    // 1. 4-vertex base: C_4 + one chord? Wait: C_4 (0->1->2->3->0) + 0->2 (not regular, 0 has d+=2, 2 has d-=2)
    // Better: 4-vertex base with 0->1->2->3->0 and 0->2, 1->3? (oriented! 0->1,2; 1->2,3; 2->3; 3->0)
    vector<pair<int,int>> B4a = {{0,1},{1,2},{2,3},{3,0},{0,2},{1,3}};
    // 4-vertex base: 0->1->2->0, 0->3->1, 2->3? (d+>=1, d->=1)
    vector<pair<int,int>> B4b = {{0,1},{1,2},{2,0},{0,3},{3,1},{2,3}};
    // C_3
    vector<pair<int,int>> C3 = {{0,1},{1,2},{2,0}};
    // T_5
    vector<pair<int,int>> T5;
    for (int i = 0; i < 5; ++i) { T5.push_back({i, (i+1)%5}); T5.push_back({i, (i+2)%5}); }

    check_digraph("C3[I3,I3,I3]+2pA", make_blowup_pA(C3, {3,3,3}, {2,2,2}));
    check_digraph("C3[I3,I3,I3]+3pA", make_blowup_pA(C3, {3,3,3}, {3,3,3}));
    // Asymmetric C3: e.g. q=(2,2,3) or r=(3,3,4)?
    check_digraph("C3[I3,I3,I3]+(2,2,3)pA", make_blowup_pA(C3, {3,3,3}, {2,2,3}));
    check_digraph("C3[I3,I3,I3]+(2,3,3)pA", make_blowup_pA(C3, {3,3,3}, {2,3,3}));
    check_digraph("C3[I3,I3,I4]+2pA", make_blowup_pA(C3, {3,3,4}, {2,2,2}));
    check_digraph("C3[I3,I4,I4]+2pA", make_blowup_pA(C3, {3,4,4}, {2,2,2}));
    check_digraph("B4a[I2]+2pA", make_blowup_pA(B4a, {2,2,2,2}, {2,2,2,2}));
    check_digraph("B4a[I3]+2pA", make_blowup_pA(B4a, {3,3,3,3}, {2,2,2,2}));
    check_digraph("B4b[I3]+2pA", make_blowup_pA(B4b, {3,3,3,3}, {2,2,2,2}));
    check_digraph("T5[I2]+2pA", make_blowup_pA(T5, {2,2,2,2,2}, {2,2,2,2,2}));
    check_digraph("T5[I3]+2pA", make_blowup_pA(T5, {3,3,3,3,3}, {2,2,2,2,2}));
    check_digraph("T5[I3]+(2,2,2,2,3)pA", make_blowup_pA(T5, {3,3,3,3,3}, {2,2,2,2,3}));
    check_digraph("T5[I3]+3pA", make_blowup_pA(T5, {3,3,3,3,3}, {3,3,3,3,3}));

    // Also test: can we reduce q on JUST ONE vertex in T5[I3]+2pA? No, that makes that vertex's layer partner margin 0? Let's check!
    // Wait: what about 1-vertex-smaller T5[I3]+2pA where ONE vertex of V_0 has q=3 partners so n=46 (EVEN ORDER!)?
    {
        auto D = make_blowup_pA(T5, {3,3,3,3,3}, {2,2,2,2,2});
        // Add 1 extra partner to vertex 0 (n=46, EVEN ORDER!)
        Digraph D46(46);
        for (int u = 0; u < 45; ++u)
            for (int v = 0; v < 45; ++v)
                if (D.has_arc(u, v)) D46.add_arc(u, v);
        D46.add_arc(0, 45);
        D46.add_arc(45, 1);
        D46.add_arc(45, 2);
        check_digraph("T5[I3]+2pA+1p (n=46 even)", D46);
    }
    return 0;
}
