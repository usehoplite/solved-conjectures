#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; ++i) if (out[i] & in[i]) return false;
        return true;
    }
    bool is_strongly_connected() const {
        for (int s = 0; s < n; ++s) {
            uint64_t vis = 1ULL << s, q = vis;
            while (q) {
                int u = __builtin_ctzll(q); q &= q - 1;
                uint64_t nxt = out[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (__builtin_popcountll(vis) != n) return false;
        }
        return true;
    }
    int max_in() const { int d = 0; for (int i = 0; i < n; ++i) d = max(d, __builtin_popcountll(in[i])); return d; }
    int max_out() const { int d = 0; for (int i = 0; i < n; ++i) d = max(d, __builtin_popcountll(out[i])); return d; }
};

int pure_margin_is(const Digraph& D, uint64_t I) {
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    uint64_t NpI = I, tmp = I;
    while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; NpI |= D.out[u]; }
    uint64_t rem = all & ~NpI, S = 0;
    tmp = rem;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((D.in[s] & ~NpI) == 0) S |= (1ULL << s); }
    uint64_t NoutS = 0;
    tmp = S;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; NoutS |= D.out[s]; }
    uint64_t U = NpI | S | NoutS;
    uint64_t I_rem = I & ~NoutS;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + __builtin_popcountll(I_rem));
}

// Exact BEST peeling margin over ALL peeling choices (branch-and-bound on sources of H)
int exact_peel_rec(const Digraph& D, uint64_t H, uint64_t I, uint64_t NoutQ, int q_so_far, int depth = 0) {
    // First greedily delete ALL isolated sources in H (strictly dominant!)
    while (H) {
        uint64_t iso = 0, t = H;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            if ((D.in[v] & H) == 0 && (D.out[v] & H) == 0) iso |= (1ULL << v);
        }
        if (!iso) break;
        H &= ~iso;
    }
    uint64_t srcs = 0, t = H;
    while (t) {
        int v = __builtin_ctzll(t); t &= t - 1;
        if ((D.in[v] & H) == 0) srcs |= (1ULL << v);
    }
    if (srcs == 0) {
        int removed = D.n - __builtin_popcountll(H);
        int a_final = __builtin_popcountll(I & ~NoutQ);
        return removed - 2 * (q_so_far + a_final);
    }
    if (depth >= 8) {
        // greedy fallback for very deep peeling
        int v = __builtin_ctzll(srcs);
        return exact_peel_rec(D, H & ~((1ULL << v) | (D.out[v] & H)), I, NoutQ | D.out[v], q_so_far + 1, depth + 1);
    }
    int best = -999;
    uint64_t s = srcs;
    while (s) {
        int v = __builtin_ctzll(s); s &= s - 1;
        int val = exact_peel_rec(D, H & ~((1ULL << v) | (D.out[v] & H)), I, NoutQ | D.out[v], q_so_far + 1, depth + 1);
        best = max(best, val);
    }
    return best;
}

int peel_margin_is(const Digraph& D, uint64_t I) {
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    uint64_t NpI = I, tmp = I;
    while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; NpI |= D.out[u]; }
    uint64_t rem = all & ~NpI, S = 0;
    tmp = rem;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((D.in[s] & ~NpI) == 0) S |= (1ULL << s); }
    uint64_t NoutS = 0;
    tmp = S;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; NoutS |= D.out[s]; }
    uint64_t U = NpI | S | NoutS;
    uint64_t H = all & ~U;
    return exact_peel_rec(D, H, I, NoutS, __builtin_popcountll(S));
}

int pure_margin_arc(const Digraph& D, int u, int v) {
    uint64_t all = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    uint64_t X = (1ULL << u) | (1ULL << v);
    uint64_t NpX = X | D.out[u] | D.out[v];
    uint64_t rem = all & ~NpX, S = 0, tmp = rem;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((D.in[s] & ~NpX) == 0) S |= (1ULL << s); }
    uint64_t NoutS = 0; tmp = S;
    while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; NoutS |= D.out[s]; }
    uint64_t U = NpX | S | NoutS;
    int aX = ((X & ~NoutS) == 0) ? 0 : 1;
    return __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + aX);
}

void full_audit(const string& name, const Digraph& D, bool do_exact_all_is = true) {
    int n = D.n;
    int best_t1 = -999, best_t2_is = -999, best_t2_arc = -999, best_t3_is = -999;
    int best_peel_t1 = -999, best_peel_t2 = -999, best_peel_t3 = -999;
    for (int i = 0; i < n; ++i) {
        best_t1 = max(best_t1, pure_margin_is(D, 1ULL << i));
        best_peel_t1 = max(best_peel_t1, peel_margin_is(D, 1ULL << i));
    }
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (!D.has_arc(i, j) && !D.has_arc(j, i)) {
                uint64_t m = (1ULL << i) | (1ULL << j);
                best_t2_is = max(best_t2_is, pure_margin_is(D, m));
                best_peel_t2 = max(best_peel_t2, peel_margin_is(D, m));
            }
            if (D.has_arc(i, j)) best_t2_arc = max(best_t2_arc, pure_margin_arc(D, i, j));
            if (D.has_arc(j, i)) best_t2_arc = max(best_t2_arc, pure_margin_arc(D, j, i));
        }
    }
    for (int i = 0; i < n; ++i) {
        uint64_t ai = D.out[i] | D.in[i];
        for (int j = i + 1; j < n; ++j) {
            if ((ai >> j) & 1ULL) continue;
            uint64_t aij = ai | D.out[j] | D.in[j];
            for (int k = j + 1; k < n; ++k) {
                if ((aij >> k) & 1ULL) continue;
                uint64_t m = (1ULL << i) | (1ULL << j) | (1ULL << k);
                best_t3_is = max(best_t3_is, pure_margin_is(D, m));
                if (n <= 24) best_peel_t3 = max(best_peel_t3, peel_margin_is(D, m));
            }
        }
    }
    int best_any = -999, best_any_peel = -999;
    long long is_cnt = 0;
    if (do_exact_all_is) {
        function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t cur, uint64_t avail) {
            if (cur != 0) {
                is_cnt++;
                best_any = max(best_any, pure_margin_is(D, cur));
                if (n <= 20) best_any_peel = max(best_any_peel, peel_margin_is(D, cur));
            }
            uint64_t cand = avail & (~0ULL << idx);
            while (cand) {
                int v = __builtin_ctzll(cand); cand &= cand - 1;
                dfs(v + 1, cur | (1ULL << v), avail & ~((1ULL << v) | D.out[v] | D.in[v]));
            }
        };
        dfs(0, 0, (n == 64) ? ~0ULL : ((1ULL << n) - 1));
    }
    cout << name << " (n=" << n << ", ori=" << D.is_oriented() << ", sf=" << D.is_source_free()
         << ", skf=" << D.is_sink_free() << ", SC=" << D.is_strongly_connected()
         << ", D-=" << D.max_in() << ", D+=" << D.max_out() << "):\n"
         << "  PURE: t1=" << best_t1 << " t2_is=" << best_t2_is << " t2_arc=" << best_t2_arc
         << " t3_is=" << best_t3_is;
    if (do_exact_all_is) cout << " ANY_IS=" << best_any << " (checked " << is_cnt << " IS)";
    cout << "\n  PEEL: t1=" << best_peel_t1 << " t2_is=" << best_peel_t2;
    if (n <= 24) cout << " t3_is=" << best_peel_t3;
    if (do_exact_all_is && n <= 20) cout << " ANY_IS=" << best_any_peel;
    cout << endl;
}

// 1. K_m^{<->} + q-leaves (digons)
Digraph build_km_leaves(int m, int q) {
    Digraph D(m * (1 + q));
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j)
            if (i != j) D.add_arc(i, j);
    for (int i = 0; i < m; ++i)
        for (int r = 0; r < q; ++r) {
            int l = m + i * q + r;
            D.add_arc(i, l);
            D.add_arc(l, i);
        }
    return D;
}

// 2. T_5 (regular 5-tournament: i -> i+1, i+2 mod 5) + q-partners (ORIENTED!)
// For each hub i in 0..4, L_i has q vertices: i -> L_i, and L_i -> (i+1)%5!
// Check: since i -> (i+1)%5 and i -> (i+2)%5, for l in L_i, N^+(l) = {(i+1)%5}.
// Wait: is i -> L_i and L_i -> (i+1)%5 oriented? YES! No digons!
Digraph build_t5_partners(int q) {
    Digraph D(5 * (1 + q));
    for (int i = 0; i < 5; ++i) {
        D.add_arc(i, (i + 1) % 5);
        D.add_arc(i, (i + 2) % 5);
    }
    for (int i = 0; i < 5; ++i) {
        for (int r = 0; r < q; ++r) {
            int l = 5 + i * q + r;
            D.add_arc(i, l);
            D.add_arc(l, (i + 1) % 5);
        }
    }
    return D;
}

// 3. What if we use an oriented base B with 4 vertices? No, min oriented with delta^+ >= 2 is 5 vertices!
// What about B = T_5 with q=2 (n=15)? Or heterogeneous q_i (e.g. some q_i=2, some q_i=3 -> n=16, 17, 18, 19)?
Digraph build_t5_hetero(const vector<int>& qs) {
    int total = 5;
    for (int q : qs) total += q;
    Digraph D(total);
    for (int i = 0; i < 5; ++i) {
        D.add_arc(i, (i + 1) % 5);
        D.add_arc(i, (i + 2) % 5);
    }
    int idx = 5;
    for (int i = 0; i < 5; ++i) {
        for (int r = 0; r < qs[i]; ++r) {
            D.add_arc(i, idx);
            D.add_arc(idx, (i + 1) % 5);
            idx++;
        }
    }
    return D;
}

// 4. Oriented B = C_3[I_2] (6 vertices, d^+=2) + q-partners (each l in L_v has v -> l -> x_v for x_v in N^+_B(v))
Digraph build_c3i2_partners(int q) {
    int n = 6 * (1 + q);
    Digraph D(n);
    for (int g = 0; g < 3; ++g) {
        int g1 = (g + 1) % 3;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                D.add_arc(g * 2 + a, g1 * 2 + b);
    }
    for (int g = 0; g < 3; ++g) {
        int g1 = (g + 1) % 3;
        for (int a = 0; a < 2; ++a) {
            int v = g * 2 + a;
            int xv = g1 * 2 + a; // in N^+(v)
            for (int r = 0; r < q; ++r) {
                int l = 6 + v * q + r;
                D.add_arc(v, l);
                D.add_arc(l, xv);
            }
        }
    }
    return D;
}

// 5. Oriented B = T_5, but L_i -> (i+2)%5 instead of (i+1)%5!
Digraph build_t5_partners_step2(int q) {
    Digraph D(5 * (1 + q));
    for (int i = 0; i < 5; ++i) {
        D.add_arc(i, (i + 1) % 5);
        D.add_arc(i, (i + 2) % 5);
    }
    for (int i = 0; i < 5; ++i) {
        for (int r = 0; r < q; ++r) {
            int l = 5 + i * q + r;
            D.add_arc(i, l);
            D.add_arc(l, (i + 2) % 5);
        }
    }
    return D;
}

int main() {
    full_audit("G9_dig = K3<-> + 2-leaves", build_km_leaves(3, 2), true);
    full_audit("K3<-> + 3-leaves", build_km_leaves(3, 3), true);
    full_audit("T5 + 2-partners (step1)", build_t5_partners(2), true);
    full_audit("T5 + 3-partners (step1)", build_t5_partners(3), true);
    full_audit("T5 + 2-partners (step2)", build_t5_partners_step2(2), true);
    full_audit("T5 + 3-partners (step2)", build_t5_partners_step2(3), true);
    full_audit("T5 + (3,3,2,2,2)-partners", build_t5_hetero({3,3,2,2,2}), true);
    full_audit("T5 + (3,3,3,2,2)-partners", build_t5_hetero({3,3,3,2,2}), true);
    full_audit("T5 + (3,3,3,3,2)-partners", build_t5_hetero({3,3,3,3,2}), true);
    full_audit("C3[I2] + 2-partners", build_c3i2_partners(2), true);
    full_audit("C3[I2] + 3-partners", build_c3i2_partners(3), false);
    return 0;
}
