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
    bool is_strongly_connected() const {
        for (int s = 0; s < n; ++s) {
            u64 vis = 1ULL << s, q = vis;
            while (q) {
                int u = __builtin_ctzll(q); q &= q - 1;
                u64 nxt = out[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            u64 full = (n == 64 ? ~0ULL : ((1ULL << n) - 1ULL));
            if (vis != full) return false;
        }
        return true;
    }
    int max_out() const { int r = 0; for (int u = 0; u < n; ++u) r = max(r, __builtin_popcountll(out[u])); return r; }
    int max_in() const { int r = 0; for (int u = 0; u < n; ++u) r = max(r, __builtin_popcountll(in[u])); return r; }
};

// EXACT optimal source peeling (searches over ALL choices of positive-out-degree source if >1 exist!)
int optimal_peel_loop(const Digraph& D, u64 H, u64 I_alive, int S_cnt, int Qp_cnt, bool is_arc, u64 arc_X) {
    // First peel all isolated sources deterministically (strictly optimal & confluent)
    while (H) {
        u64 srcs = 0, t = H;
        while (t) { int v = __builtin_ctzll(t); t &= t - 1; if ((D.in[v] & H) == 0) srcs |= (1ULL << v); }
        if (!srcs) break;
        u64 iso = 0; t = srcs;
        while (t) { int v = __builtin_ctzll(t); t &= t - 1; if ((D.out[v] & H) == 0) iso |= (1ULL << v); }
        if (iso) { H &= ~iso; continue; }
        // Non-isolated sources exist!
        if (__builtin_popcountll(srcs) == 1) {
            int v = __builtin_ctzll(srcs);
            Qp_cnt++;
            I_alive &= ~D.out[v];
            H &= ~((1ULL << v) | (D.out[v] & H));
            continue;
        }
        // Branch on all sources (rare!)
        int best = -1e9;
        t = srcs;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            int val = optimal_peel_loop(D, H & ~((1ULL << v) | (D.out[v] & H)), I_alive & ~D.out[v], S_cnt, Qp_cnt + 1, is_arc, arc_X);
            best = max(best, val);
        }
        return best;
    }
    int a_peel = is_arc ? (I_alive ? 1 : 0) : __builtin_popcountll(I_alive);
    int removed = D.n - __builtin_popcountll(H);
    return removed - 2 * (S_cnt + Qp_cnt + a_peel);
}

pair<int,int> eval_is_exact(const Digraph& D, u64 I_mask) {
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
    int peel_m = optimal_peel_loop(D, full & ~U, I_alive, S_cnt, 0, false, 0);
    return {pure_m, peel_m};
}

pair<int,int> eval_arc_exact(const Digraph& D, int u, int v) {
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
    int peel_m = optimal_peel_loop(D, full & ~U, X_alive, S_cnt, 0, true, X);
    return {pure_m, peel_m};
}

Digraph make_t5_ir_pA(int r, int q) {
    int base = 5 * r;
    Digraph D(base * (q + 1));
    // T_5: c -> c+1, c+2 mod 5
    for (int c = 0; c < 5; ++c) {
        for (int d : {1, 2}) {
            int nc = (c + d) % 5;
            for (int a = 0; a < r; ++a)
                for (int b = 0; b < r; ++b)
                    D.add_arc(c * r + a, nc * r + b);
        }
    }
    for (int c = 0; c < 5; ++c) {
        for (int a = 0; a < r; ++a) {
            int u = c * r + a;
            for (int j = 0; j < q; ++j) {
                int p = base + u * q + j;
                D.add_arc(u, p);
                for (int b = 0; b < r; ++b)
                    if (b != a) D.add_arc(p, c * r + b);
            }
        }
    }
    return D;
}

// Also test T_5[I_2] + 2pA where we check ALL independent sets!
// Wait: n=30 has ~2^20 IS? Let's count exact IS by symmetry or fast DFS!
// Even better: in T_5[I_r]+qpA, partners L_u are twins!
// Wait: in T_5[I_2]+2pA, n=30, base=10, partners=20. Partners form an IS of size 20 -> 2^20 ~ 1M IS!
// 1M IS in C++ takes ~0.2 seconds!! Let's check ALL IS on T_5[I_2]+2pA (n=30)!!

int main() {
    for (auto [r, q] : vector<pair<int,int>>{{2, 2}, {2, 3}, {3, 2}}) {
        auto D = make_t5_ir_pA(r, q);
        int t1p = -1e9, t1l = -1e9, t2p = -1e9, t2l = -1e9, ap = -1e9, al = -1e9;
        for (int u = 0; u < D.n; ++u) {
            auto res = eval_is_exact(D, 1ULL << u);
            t1p = max(t1p, res.first); t1l = max(t1l, res.second);
        }
        t2p = t1p; t2l = t1l;
        for (int u = 0; u < D.n; ++u)
            for (int v = u + 1; v < D.n; ++v)
                if (!D.has_arc(u, v) && !D.has_arc(v, u)) {
                    auto res = eval_is_exact(D, (1ULL << u) | (1ULL << v));
                    t2p = max(t2p, res.first); t2l = max(t2l, res.second);
                }
        for (int u = 0; u < D.n; ++u)
            for (int v = 0; v < D.n; ++v)
                if (D.has_arc(u, v)) {
                    auto res = eval_arc_exact(D, u, v);
                    ap = max(ap, res.first); al = max(al, res.second);
                }
        cout << "T5[I" << r << "]+" << q << "pA n=" << D.n
             << " ori=" << D.is_oriented() << " sf=" << D.is_source_free()
             << " snkF=" << D.is_sink_free() << " SC=" << D.is_strongly_connected()
             << " D+=" << D.max_out() << " D-=" << D.max_in()
             << " | t1:" << t1p << "/" << t1l
             << " t2IS:" << t2p << "/" << t2l
             << " arc:" << ap << "/" << al << "\n";
    }

    // Exhaustive ALL nonempty IS check on T_5[I_2]+2pA (n=30)!
    {
        auto D = make_t5_ir_pA(2, 2);
        vector<u64> adj(D.n, 0);
        for (int u = 0; u < D.n; ++u) adj[u] = D.out[u] | D.in[u] | (1ULL << u);
        long long cnt = 0;
        int max_pure = -1e9, max_peel = -1e9;
        u64 best_I = 0;
        function<void(int, u64, u64)> dfs = [&](int idx, u64 cur, u64 avail) {
            if (cur) {
                cnt++;
                auto res = eval_is_exact(D, cur);
                if (res.first > max_pure) max_pure = res.first;
                if (res.second > max_peel) { max_peel = res.second; best_I = cur; }
            }
            u64 rem = avail & (~((1ULL << idx) - 1ULL));
            while (rem) {
                int v = __builtin_ctzll(rem);
                rem &= rem - 1;
                dfs(v + 1, cur | (1ULL << v), avail & ~adj[v]);
            }
        };
        dfs(0, 0, (1ULL << D.n) - 1ULL);
        cout << "\nEXHAUSTIVE ALL-IS on T5[I2]+2pA (n=30): total_IS=" << cnt
             << " max_pure=" << max_pure << " max_peel=" << max_peel
             << " best_I_size=" << __builtin_popcountll(best_I) << "\n";
        cout << "best_I vertices:";
        for (int i = 0; i < D.n; ++i) if ((best_I >> i) & 1ULL) cout << " " << i;
        cout << "\n";
    }
    return 0;
}
