#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{}, in[32]{};
    int col[32]{};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = 0; }
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }
    u32 Np(u32 S) const {
        u32 res = 0, x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; res |= out[v]; }
        return res;
    }
    u32 Np_closed(u32 S) const { return S | Np(S); }
    u32 Npp_closed(u32 S) const { return Np_closed(Np_closed(S)); }
    bool is_indep(u32 S) const {
        u32 x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; if (out[v] & S) return false; }
        return true;
    }
    bool is_qk(u32 S) const {
        u32 all = (1u << n) - 1u;
        return is_indep(S) && (Npp_closed(S) == all);
    }
};

u32 find_ok(const Digraph& D, u32 S) {
    if (S == 0) return 0;
    u32 adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & S;
    u32 ans = 0;
    bool found = false;
    function<void(int, u32, u32)> dfs = [&](int idx, u32 cur, u32 avail) {
        if (found) return;
        if ((D.Np_closed(cur) & S) == S) { ans = cur; found = true; return; }
        u32 rem = avail & (~((1u << idx) - 1u));
        while (rem && !found) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(v + 1, cur | (1u << v), avail & ~adj[v] & ~(1u << v));
        }
    };
    dfs(0, 0, S);
    assert(found);
    return ans;
}

pair<u32, u32> lane104_2okp(const Digraph& D, u32 A1, u32 A2) {
    u32 H = A1 | A2;
    if (H == 0) return {0, 0};
    u32 X = A2 & ~D.Np(A1);
    u32 tA1 = A1 | X;
    u32 tA2 = A2 & ~X;
    u32 U = tA1 & ~D.Np(tA2);
    u32 KU = find_ok(D, U);
    u32 Wp = tA2 & ~D.Np(KU);
    u32 KW = find_ok(D, Wp);
    u32 Q1 = KU | KW;

    u32 B1 = tA1 & ~KU;
    u32 Y = tA2 & ~KW;
    u32 Y0 = Y & ~D.Np(B1);
    u32 KY0 = find_ok(D, Y0);
    u32 B1p = B1 & ~D.Np(KY0);
    u32 KB1p = find_ok(D, B1p);
    u32 Q2 = KY0 | KB1p;
    return {Q1, Q2};
}

// Check if D is Theorem-A-irreducible for ALL 15 (I, {A1, A2}) choices
// i.e., for every choice of I = C_c and every pairing {A1, A2} of the other 4 colors,
// after absorbing Z1^in, Z1^out into A1 and Z2^in, Z2^out into A2, D - I_rem STILL has a source!
bool is_thmA_irred(const Digraph& D) {
    u32 C[5]{};
    for (int i = 0; i < D.n; ++i) C[D.col[i]] |= (1u << i);
    u32 all = (1u << D.n) - 1u;
    const int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
    for (int c = 0; c < 5; ++c) {
        int o[4], idx = 0;
        for (int k = 0; k < 5; ++k) if (k != c) o[idx++] = k;
        u32 I = C[c];
        for (int p = 0; p < 3; ++p) {
            u32 A1 = C[o[pairs[p][0]]] | C[o[pairs[p][1]]];
            u32 A2 = C[o[pairs[p][2]]] | C[o[pairs[p][3]]];
            u32 I_rem = 0;
            u32 x = I;
            while (x) {
                int r = __builtin_ctz(x); x &= x - 1;
                bool hit_a1_in = (D.in[r] & A1) != 0;
                bool hit_a1_out = (D.out[r] & A1) != 0;
                bool hit_a2_in = (D.in[r] & A2) != 0;
                bool hit_a2_out = (D.out[r] & A2) != 0;
                if (hit_a1_in && hit_a1_out && hit_a2_in && hit_a2_out) {
                    I_rem |= (1u << r);
                }
            }
            u32 H = all & ~I_rem;
            bool has_src = false;
            u32 y = H;
            while (y) {
                int v = __builtin_ctz(y); y &= y - 1;
                if ((D.in[v] & H) == 0) { has_src = true; break; }
            }
            if (!has_src) return false;
        }
    }
    return true;
}

// Engine 1A (raw): peel D' = D - N^+[I], return min(|Q1|, |Q2|)
int engine1A_for_I(const Digraph& D, u32 I, u32 A1_full, u32 A2_full) {
    u32 all = (1u << D.n) - 1u;
    u32 Dp = all & ~D.Np_closed(I);
    u32 rem = Dp;
    u32 K0 = 0;
    while (true) {
        u32 srcs = 0, x = rem;
        while (x) {
            int v = __builtin_ctz(x); x &= x - 1;
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (srcs == 0) break;
        K0 |= srcs;
        rem &= ~(srcs | (D.Np(srcs) & rem));
    }
    auto [P1, P2] = lane104_2okp(D, A1_full & rem, A2_full & rem);
    u32 Qp1 = K0 | P1, Qp2 = K0 | P2;
    u32 Q1 = (I & ~D.Np(Qp1)) | Qp1;
    u32 Q2 = (I & ~D.Np(Qp2)) | Qp2;
    assert(D.is_qk(Q1) && D.is_qk(Q2));
    return min(__builtin_popcount(Q1), __builtin_popcount(Q2));
}

int engine1A_best5(const Digraph& D) {
    u32 C[5]{};
    for (int i = 0; i < D.n; ++i) C[D.col[i]] |= (1u << i);
    int best = 1e9;
    for (int c = 0; c < 5; ++c) {
        int o[4], idx = 0;
        for (int k = 0; k < 5; ++k) if (k != c) o[idx++] = k;
        best = min(best, engine1A_for_I(D, C[c], C[o[0]] | C[o[1]], C[o[2]] | C[o[3]]));
    }
    return best;
}

// SA to try to break Engine 1A best-of-5 on sink-free AND sink-bearing 5-col digraphs
void sa_break_engine1A(int n, bool sink_free_only, bool allow_digons, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int max_best = -1, evals = 0;
    bool broke = false;
    Digraph bestD;
    for (int r = 0; r < restarts && !broke; ++r) {
        Digraph D;
        while (true) {
            D.clear(n);
            for (int i = 0; i < n; ++i) D.col[i] = (i < 5) ? i : (int)(rng() % 5);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (D.col[u] == D.col[v]) continue;
                    double p = allow_digons ? 0.25 : 0.45;
                    if (allow_digons) {
                        if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(u, v);
                        if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(v, u);
                    } else if (uniform_real_distribution<double>(0,1)(rng) < p) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                }
            if (D.source_free() && (!sink_free_only || D.sink_free())) break;
        }
        int cur = engine1A_best5(D);
        evals++;
        if (cur > max_best) { max_best = cur; bestD = D; }
        if (cur > n / 2) { broke = true; break; }
        for (int s = 0; s < steps; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.col[u] == D.col[v]) continue;
            Digraph N = D;
            if (allow_digons) {
                if (N.has_arc(u, v)) N.del_arc(u, v); else N.add_arc(u, v);
            } else {
                int m = rng() % 3;
                if (m == 0) {
                    if (N.has_arc(u, v)) { N.del_arc(u, v); N.add_arc(v, u); }
                    else if (N.has_arc(v, u)) { N.del_arc(v, u); N.add_arc(u, v); }
                    else N.add_arc(u, v);
                } else if (m == 1) {
                    if (N.has_arc(u, v)) N.del_arc(u, v);
                    else if (!N.has_arc(v, u)) N.add_arc(u, v);
                } else {
                    N.del_arc(u, v); N.del_arc(v, u);
                }
            }
            if (!N.source_free() || (sink_free_only && !N.sink_free())) continue;
            int nv = engine1A_best5(N);
            evals++;
            double T = max(0.05, 1.5 * (1.0 - (double)s / steps));
            if (nv >= cur || uniform_real_distribution<double>(0,1)(rng) < exp((nv - cur) / T)) {
                D = N; cur = nv;
                if (cur > max_best) { max_best = cur; bestD = D; }
                if (cur > n / 2) { broke = true; break; }
            }
        }
    }
    cout << "SA Engine1A best5: n=" << n << " sf=" << sink_free_only << " dig=" << allow_digons
         << " evals=" << evals << " max_best5=" << max_best << "/" << (n/2)
         << " broke=" << broke << "\n";
}

int main() {
    cout << "=== SA Attack on Engine 1A best-of-5 ===\n";
    for (int n : {7, 9, 10, 11, 13, 15}) {
        sa_break_engine1A(n, true, false, 30, 800, 100 + n);
        sa_break_engine1A(n, false, false, 30, 800, 200 + n);
    }
    for (int n : {9, 11, 13}) {
        sa_break_engine1A(n, true, true, 30, 800, 300 + n);
        sa_break_engine1A(n, false, true, 30, 800, 400 + n);
    }

    cout << "=== Check smallest Theorem-A-irreducible 5-col digraph ===\n";
    mt19937_64 rng(999);
    for (int n = 7; n <= 14; ++n) {
        int found = 0;
        for (int t = 0; t < 20000; ++t) {
            Digraph D;
            D.clear(n);
            for (int i = 0; i < n; ++i) D.col[i] = (i < 5) ? i : (int)(rng() % 5);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (D.col[u] == D.col[v]) continue;
                    if (uniform_real_distribution<double>(0,1)(rng) < 0.75) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                }
            if (!D.source_free()) continue;
            if (is_thmA_irred(D)) found++;
        }
        cout << "n=" << n << " random dense ori ThmA-irred count=" << found << "/20000\n";
    }
    return 0;
}
