#include <bits/stdc++.h>
using namespace std;

struct Bits {
    uint64_t lo = 0, hi = 0;
    void set(int i) { if (i < 64) lo |= (1ULL << i); else hi |= (1ULL << (i - 64)); }
    void reset(int i) { if (i < 64) lo &= ~(1ULL << i); else hi &= ~(1ULL << (i - 64)); }
    bool test(int i) const { return (i < 64) ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL); }
    int count() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
    bool empty() const { return (lo | hi) == 0; }
    Bits operator|(const Bits& o) const { return {lo | o.lo, hi | o.hi}; }
    Bits operator&(const Bits& o) const { return {lo & o.lo, hi & o.hi}; }
    Bits operator~() const { return {~lo, ~hi}; }
    Bits& operator|=(const Bits& o) { lo |= o.lo; hi |= o.hi; return *this; }
};

struct Digraph {
    int n;
    vector<Bits> out, in;
    Digraph(int n = 0) : n(n), out(n), in(n) {}
    void add_arc(int u, int v) { if (u != v) { out[u].set(v); in[v].set(u); } }
    void del_arc(int u, int v) { out[u].reset(v); in[v].reset(u); }
    bool has_arc(int u, int v) const { return out[u].test(v); }
    bool is_oriented() const {
        for (int i = 0; i < n; ++i) if (!(out[i] & in[i]).empty()) return false;
        return true;
    }
    int max_indeg() const { int m = 0; for (int i = 0; i < n; ++i) m = max(m, in[i].count()); return m; }
    int max_outdeg() const { int m = 0; for (int i = 0; i < n; ++i) m = max(m, out[i].count()); return m; }
};

inline int margin_t1(const Digraph& D, int v) {
    Bits np = D.out[v]; np.set(v);
    Bits not_np = ~np;
    Bits S, outS;
    for (int i = 0; i < D.n; ++i) {
        if (!np.test(i) && (D.in[i] & not_np).empty()) { S.set(i); outS |= D.out[i]; }
    }
    Bits U = np | S | outS;
    int a = outS.test(v) ? 0 : 1;
    return U.count() - 2 * (S.count() + a);
}

inline int margin_t2_is(const Digraph& D, int u, int v) {
    Bits np = D.out[u] | D.out[v]; np.set(u); np.set(v);
    Bits not_np = ~np;
    Bits S, outS;
    for (int i = 0; i < D.n; ++i) {
        if (!np.test(i) && (D.in[i] & not_np).empty()) { S.set(i); outS |= D.out[i]; }
    }
    Bits U = np | S | outS;
    int a = (outS.test(u) ? 0 : 1) + (outS.test(v) ? 0 : 1);
    return U.count() - 2 * (S.count() + a);
}

inline int margin_t2_arc(const Digraph& D, int u, int v) {
    Bits np = D.out[u] | D.out[v]; np.set(u); np.set(v);
    Bits not_np = ~np;
    Bits S, outS;
    for (int i = 0; i < D.n; ++i) {
        if (!np.test(i) && (D.in[i] & not_np).empty()) { S.set(i); outS |= D.out[i]; }
    }
    Bits U = np | S | outS;
    int a = (outS.test(u) && outS.test(v)) ? 0 : 1;
    return U.count() - 2 * (S.count() + a);
}

struct EvalRes {
    int best_t1 = -1e9, best_t2_is = -1e9, best_t2_arc = -1e9;
    int best_all() const { return max({best_t1, best_t2_is, best_t2_arc}); }
};

EvalRes evaluate(const Digraph& D) {
    EvalRes r;
    for (int u = 0; u < D.n; ++u) {
        r.best_t1 = max(r.best_t1, margin_t1(D, u));
        for (int v = u + 1; v < D.n; ++v) {
            bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
            if (!uv && !vu) r.best_t2_is = max(r.best_t2_is, margin_t2_is(D, u, v));
            else {
                if (uv) r.best_t2_arc = max(r.best_t2_arc, margin_t2_arc(D, u, v));
                if (vu) r.best_t2_arc = max(r.best_t2_arc, margin_t2_arc(D, v, u));
            }
        }
    }
    return r;
}

// C_k[I_2] + m partner-leaves/v: Delta^- = 2 + m (so m=2 => Delta^- = 4!)
Digraph make_Ck_I2_partner(int k, int m) {
    int H = 2 * k;
    int n = H * (1 + m);
    Digraph D(n);
    for (int b = 0; b < k; ++b) {
        int nb = (b + 1) % k;
        for (int j = 0; j < 2; ++j) {
            int u = 2 * b + j;
            int partner = 2 * b + (1 - j);
            D.add_arc(u, 2 * nb);
            D.add_arc(u, 2 * nb + 1);
            for (int l = 0; l < m; ++l) {
                int lf = H + u * m + l;
                D.add_arc(u, lf);
                D.add_arc(lf, partner);
            }
        }
    }
    return D;
}

// C_k[I_b] + m cyclic-partner-leaves/v: Delta^- = b + m (e.g. b=1? no, partner needs b>=2; b=2,m=2 => D-=4; b=3,m=1 => D-=4)
Digraph make_Ck_Ib_partner(int k, int b, int m) {
    int H = b * k;
    int n = H * (1 + m);
    Digraph D(n);
    for (int c = 0; c < k; ++c) {
        int nc = (c + 1) % k;
        for (int j = 0; j < b; ++j) {
            int u = c * b + j;
            int partner = c * b + ((j + 1) % b);
            for (int j2 = 0; j2 < b; ++j2) D.add_arc(u, nc * b + j2);
            for (int l = 0; l < m; ++l) {
                int lf = H + u * m + l;
                D.add_arc(u, lf);
                D.add_arc(lf, partner);
            }
        }
    }
    return D;
}

// 4-colorable C_8(1,2,3) + m leaves -> x+7 (color(x)=x%4, leaf color=(x+1)%4)
Digraph make_C8_leaves(int m, int shift) {
    int n = 8 * (1 + m);
    Digraph D(n);
    int diffs[3] = {1, 2, 3};
    for (int x = 0; x < 8; ++x) {
        for (int d : diffs) D.add_arc(x, (x + d) % 8);
        for (int l = 0; l < m; ++l) {
            int lf = 8 + x * m + l;
            D.add_arc(x, lf);
            D.add_arc(lf, (x + shift) % 8);
        }
    }
    return D;
}

// What about 3-colorable C_6(1,2) + m leaves -> x+5? (diffs 1,2 != 0 mod 3, oriented since 6-1=5,6-2=4!)
Digraph make_C6_leaves(int m, int shift) {
    int n = 6 * (1 + m);
    Digraph D(n);
    for (int x = 0; x < 6; ++x) {
        D.add_arc(x, (x + 1) % 6);
        D.add_arc(x, (x + 2) % 6);
        for (int l = 0; l < m; ++l) {
            int lf = 6 + x * m + l;
            D.add_arc(x, lf);
            D.add_arc(lf, (x + shift) % 6);
        }
    }
    return D;
}

// Try a Delta^- = 4 gadget where hubs have d^- = 4 AND d^+ >= 4, and leaves route in a 2-layer way
// Wait: in C_k[I_2] + 2 partner-leaves, what if we also add a SECOND leaf layer? No, leaf indeg is 1.
// What if we take a 2-regular oriented H where EVERY hub has d^-_H=1? Wait: if d^-_H=1 then H is a cycle C_k,
// and we can attach m=3 leaves per vertex! Delta^- = 1 + 3 = 4!
// Check C_k + 3 leaves/v -> x + shift!
Digraph make_Ck_leaves(int k, int m, int shift) {
    int n = k * (1 + m);
    Digraph D(n);
    for (int x = 0; x < k; ++x) {
        D.add_arc(x, (x + 1) % k);
        for (int l = 0; l < m; ++l) {
            int lf = k + x * m + l;
            D.add_arc(x, lf);
            D.add_arc(lf, (x + shift) % k);
        }
    }
    return D;
}

// What if each vertex x in C_k[I_2] has 2 partner-leaves AND each leaf also has 2 sub-leaves?
// No, sub-leaves would point to...? If sub-leaves point to partner's leaves, leaf indeg becomes 3 (<=4!).
// TEST THAT!!
// H = C_k[I_2] (hubs d^- = 2+2 = 4). Each hub u has 2 leaves l_{u,0}, l_{u,1} -> partner(u).
// Wait: if u -> l_{u,j} -> partner(u), and ALSO l_{u,j} -> s_{u,j,0}, s_{u,j,1} -> l_{u,1-j}!!
// Then l_{u,j} has indeg 1 (from u) + 2 (from s_{u,1-j,*}) = 3 <= 4!
// Wait: then u deleting N^+[u] exposes s_{u,j,*} as sources!!
// Let's test this 3-layer Delta^- <= 4 oriented sink-free family!!
Digraph make_Ck_I2_2layer(int k, int m1, int m2) {
    int H = 2 * k;
    int L1 = H * m1;
    int L2 = L1 * m2;
    int n = H + L1 + L2;
    Digraph D(n);
    for (int b = 0; b < k; ++b) {
        int nb = (b + 1) % k;
        for (int j = 0; j < 2; ++j) {
            int u = 2 * b + j;
            int partner = 2 * b + (1 - j);
            D.add_arc(u, 2 * nb);
            D.add_arc(u, 2 * nb + 1);
            for (int l = 0; l < m1; ++l) {
                int lf = H + u * m1 + l;
                int lf_part = H + u * m1 + ((l + 1) % m1);
                D.add_arc(u, lf);
                D.add_arc(lf, partner);
                for (int r = 0; r < m2; ++r) {
                    int sl = H + L1 + (u * m1 + l) * m2 + r;
                    D.add_arc(lf, sl);
                    D.add_arc(sl, lf_part);
                }
            }
        }
    }
    return D;
}

int main() {
    auto test_bench = [&](const string& name, const Digraph& D) {
        EvalRes r = evaluate(D);
        cout << left << setw(28) << name
             << " n=" << setw(3) << D.n
             << " ori=" << D.is_oriented()
             << " D-=" << setw(2) << D.max_indeg()
             << " D+=" << setw(2) << D.max_outdeg()
             << " | t1=" << setw(4) << r.best_t1
             << " t2_is=" << setw(4) << r.best_t2_is
             << " t2_arc=" << setw(4) << r.best_t2_arc
             << " | BEST=" << setw(4) << r.best_all()
             << (r.best_all() >= 0 ? " [PASS]" : " [FAIL!]") << "\n";
    };

    cout << "=== C_k[I_2] + PARTNER LEAVES (Delta^- = 4, 3-COLORABLE!) ===\n";
    for (int k : {3, 4, 5, 6})
        test_bench("C" + to_string(k) + "[I2]+2partner", make_Ck_I2_partner(k, 2));
    test_bench("C4[I2]+3partner (D-=5)", make_Ck_I2_partner(4, 3));
    test_bench("C4[I3]+1partner (D-=4)", make_Ck_Ib_partner(4, 3, 1));
    test_bench("C4[I3]+2partner (D-=5)", make_Ck_Ib_partner(4, 3, 2));

    cout << "\n=== 2-LAYER C_k[I_2] (Delta^- <= 4!) ===\n";
    test_bench("C3[I2] 2layer (2,2)", make_Ck_I2_2layer(3, 2, 2));
    test_bench("C4[I2] 2layer (2,2)", make_Ck_I2_2layer(4, 2, 2));
    test_bench("C3[I2] 2layer (2,3)", make_Ck_I2_2layer(3, 2, 3));
    test_bench("C4[I2] 2layer (2,3)", make_Ck_I2_2layer(4, 2, 3));

    cout << "\n=== C_k + 3 LEAVES (Delta^- = 4) ===\n";
    for (int k : {4, 5, 6})
        test_bench("C" + to_string(k) + "+3lf->x-1", make_Ck_leaves(k, 3, k - 1));

    cout << "\n=== 4-COLORABLE C8(1,2,3) + m LEAVES ===\n";
    for (int m : {2, 3, 4, 5})
        test_bench("C8(123)+" + to_string(m) + "lf->x+7", make_C8_leaves(m, 7));

    cout << "\n=== 3-COLORABLE C6(1,2) + m LEAVES ===\n";
    for (int m : {2, 3, 4, 5})
        test_bench("C6(12)+" + to_string(m) + "lf->x+5", make_C6_leaves(m, 5));

    return 0;
}
