#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
};

static inline bool is_sc(const Digraph &D) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t vis = 1u, q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != full) return false;
    vis = 1u; q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == full;
}

static inline uint32_t nplus_closed(const Digraph &D, uint32_t S) {
    uint32_t res = S, tmp = S;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        res |= D.out[u];
    }
    return res;
}

static inline uint32_t n2_closed(const Digraph &D, uint32_t S) {
    uint32_t n1 = nplus_closed(D, S);
    uint32_t res = n1, tmp = n1 & ~S;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        res |= D.out[u];
    }
    return res;
}

static bool has_kernel_rec(const Digraph &D, uint32_t uncov, uint32_t avail) {
    while (true) {
        bool changed = false;
        uint32_t tmp = uncov;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((D.in[v] & avail) == 0) {
                if (!(avail & (1u << v))) return false;
                uint32_t vbit = 1u << v;
                uncov &= ~(vbit | D.out[v]);
                avail &= ~(vbit | D.out[v] | D.in[v]);
                changed = true;
                break;
            }
        }
        if (!changed) break;
    }
    if (uncov == 0) return true;
    int best_v = -1, best_deg = 999;
    uint32_t tmp = uncov;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        int deg = __builtin_popcount(D.in[v] & avail) + ((avail >> v) & 1);
        if (deg < best_deg) { best_deg = deg; best_v = v; if (deg <= 2) break; }
    }
    uint32_t cands = (D.in[best_v] & avail) | (avail & (1u << best_v));
    while (cands) {
        int u = __builtin_ctz(cands);
        cands &= cands - 1;
        uint32_t ubit = 1u << u;
        if (has_kernel_rec(D, uncov & ~(ubit | D.out[u]), avail & ~(ubit | D.out[u] | D.in[u]))) return true;
    }
    return false;
}

static void enum_qks_rec(const Digraph &D, int idx, uint32_t cur, uint32_t forb, vector<uint32_t> &qks) {
    uint32_t full = (1u << D.n) - 1u;
    if (idx == D.n) {
        if (cur && n2_closed(D, cur) == full) qks.push_back(cur);
        return;
    }
    enum_qks_rec(D, idx + 1, cur, forb, qks);
    if (!(forb & (1u << idx))) {
        enum_qks_rec(D, idx + 1, cur | (1u << idx), forb | (1u << idx) | D.out[idx] | D.in[idx], qks);
    }
}

static void print_digraph(const string &label, const Digraph &D) {
    cout << label << " n=" << D.n << " sc=" << is_sc(D) << " arcs:";
    for (int u = 0; u < D.n; u++) {
        uint32_t o = D.out[u];
        while (o) {
            int v = __builtin_ctz(o);
            o &= o - 1;
            cout << " (" << u << "," << v << ")";
        }
    }
    cout << "\n";
}

int main() {
    // 1. Check ALL n=5 Delta^- <= 2 SF digraphs (6^5? No, C(4,1)+C(4,2)=10 per vertex => 10^5 = 100,000!)
    vector<uint32_t> choices5[5];
    for (int v = 0; v < 5; v++) {
        for (int a = 0; a < 5; a++) {
            if (a == v) continue;
            choices5[v].push_back(1u << a);
            for (int b = a + 1; b < 5; b++) {
                if (b == v) continue;
                choices5[v].push_back((1u << a) | (1u << b));
            }
        }
    }
    long long tot5 = 0, fail5 = 0;
    for (uint32_t m0 : choices5[0])
    for (uint32_t m1 : choices5[1])
    for (uint32_t m2 : choices5[2])
    for (uint32_t m3 : choices5[3])
    for (uint32_t m4 : choices5[4]) {
        Digraph D; D.n = 5;
        D.in[0] = m0; D.in[1] = m1; D.in[2] = m2; D.in[3] = m3; D.in[4] = m4;
        for (int u = 0; u < 5; u++) D.out[u] = 0;
        for (int v = 0; v < 5; v++) {
            uint32_t m = D.in[v];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; D.out[u] |= (1u << v); }
        }
        tot5++;
        uint32_t full = 31u;
        vector<uint32_t> qks;
        enum_qks_rec(D, 0, 0, 0, qks);
        bool ok = false;
        for (uint32_t q : qks) if (has_kernel_rec(D, full & ~q, full & ~q)) { ok = true; break; }
        if (!ok) {
            fail5++;
            if (fail5 <= 2) print_digraph("FAIL_N5", D);
        }
    }
    cout << "Exhaustive n=5 Delta^-<=2 SF: total=" << tot5 << " no_comp_kernel=" << fail5 << "\n";

    // 2. Check ALL 1,000,000 n=6 2-in-reg (including non-SC!)
    uint32_t pairs6[6][10];
    for (int v = 0; v < 6; v++) {
        int k = 0;
        for (int a = 0; a < 6; a++) if (a != v)
            for (int b = a + 1; b < 6; b++) if (b != v)
                pairs6[v][k++] = (1u << a) | (1u << b);
    }
    long long tot6 = 0, fail6_all = 0, fail6_sc = 0;
    for (int i0 = 0; i0 < 10; i0++)
    for (int i1 = 0; i1 < 10; i1++)
    for (int i2 = 0; i2 < 10; i2++)
    for (int i3 = 0; i3 < 10; i3++)
    for (int i4 = 0; i4 < 10; i4++)
    for (int i5 = 0; i5 < 10; i5++) {
        Digraph D; D.n = 6;
        D.in[0] = pairs6[0][i0]; D.in[1] = pairs6[1][i1]; D.in[2] = pairs6[2][i2];
        D.in[3] = pairs6[3][i3]; D.in[4] = pairs6[4][i4]; D.in[5] = pairs6[5][i5];
        for (int u = 0; u < 6; u++) D.out[u] = 0;
        for (int v = 0; v < 6; v++) {
            uint32_t m = D.in[v];
            int a = __builtin_ctz(m), b = __builtin_ctz(m & (m - 1));
            D.out[a] |= (1u << v); D.out[b] |= (1u << v);
        }
        tot6++;
        uint32_t full = 63u;
        vector<uint32_t> qks;
        enum_qks_rec(D, 0, 0, 0, qks);
        bool ok = false;
        for (uint32_t q : qks) if (has_kernel_rec(D, full & ~q, full & ~q)) { ok = true; break; }
        if (!ok) {
            fail6_all++;
            if (is_sc(D)) fail6_sc++;
            if (fail6_all <= 3) print_digraph("FAIL_N6_2INREG", D);
        }
    }
    cout << "Exhaustive n=6 2-in-reg ALL: total=" << tot6 << " no_comp_kernel=" << fail6_all << " sc=" << fail6_sc << "\n";

    // 3. Random n=6..12 SC 2-in-reg AND general Delta^- <= 2 SF: search for SC NO_QK_WITH_COMP_KERNEL
    // Also test: if D has a kernel, does D ALWAYS have a QK Q0 with comp_kernel?
    mt19937 rng(424242);
    long long sc_tot = 0, sc_fail = 0, ker_tot = 0, ker_fail_any_qk = 0, ker_fail_sc = 0;
    for (int n = 6; n <= 12; n++) {
        int trials = (n <= 9 ? 20000 : 5000);
        for (int tr = 0; tr < trials; tr++) {
            Digraph D; D.n = n;
            for (int u = 0; u < n; u++) D.in[u] = D.out[u] = 0;
            bool force_2in = (tr % 2 == 0);
            for (int v = 0; v < n; v++) {
                int deg = force_2in ? 2 : (1 + (rng() % 2));
                int a = rng() % (n - 1); if (a >= v) a++;
                D.in[v] |= (1u << a); D.out[a] |= (1u << v);
                if (deg == 2) {
                    int b = rng() % (n - 2);
                    int idx = 0;
                    for (int u = 0; u < n; u++) {
                        if (u == v || u == a) continue;
                        if (idx == b) { D.in[v] |= (1u << u); D.out[u] |= (1u << v); break; }
                        idx++;
                    }
                }
            }
            bool sc = is_sc(D);
            uint32_t full = (1u << n) - 1u;
            bool d_has_ker = has_kernel_rec(D, full, full);
            if (!sc && !d_has_ker) continue;
            vector<uint32_t> qks;
            enum_qks_rec(D, 0, 0, 0, qks);
            bool ok = false;
            for (uint32_t q : qks) if (has_kernel_rec(D, full & ~q, full & ~q)) { ok = true; break; }
            if (sc) {
                sc_tot++;
                if (!ok) {
                    sc_fail++;
                    if (sc_fail <= 3) print_digraph("FAIL_SC", D);
                }
            }
            if (d_has_ker) {
                ker_tot++;
                if (!ok) {
                    ker_fail_any_qk++;
                    if (sc) ker_fail_sc++;
                    if (ker_fail_any_qk <= 3) print_digraph("FAIL_KERNEL_GRAPH", D);
                }
            }
        }
    }
    cout << "Random SC n=6..12: total=" << sc_tot << " no_comp_kernel=" << sc_fail << "\n";
    cout << "Random Kernel-Admitting n=6..12: total=" << ker_tot
         << " no_comp_kernel=" << ker_fail_any_qk << " (sc=" << ker_fail_sc << ")\n";
    return 0;
}
