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
    int d_out(int u) const { return __builtin_popcountll(out[u]); }
    int d_in(int u) const { return __builtin_popcountll(in[u]); }
};

// Evaluate 2-Seed CL Source-Repair on independent pair A = {u, v}
// Returns max over non-empty B' subseteq A of (LHS - RHS) for the necessary min-CE condition.
// If the returned value < 0, then A = {u, v} IMMEDIATELY PROVES |Q| <= floor(n/2) (kills D as a min-CE)!
// Also checks A_hit = empty case: if d+(A) + |S_iso| + (|R0|-2|Q0|) + |I_cov| < 2, we return +999 (A_hit=empty not ruled out).
int eval_2seed(const Digraph& D, int u, int v) {
    if (u == v || D.has_arc(u, v) || D.has_arc(v, u)) return 999;
    uint64_t full = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1ULL);
    uint64_t A = (1ULL << u) | (1ULL << v);
    uint64_t NA = D.out[u] | D.out[v]; // disjoint from A since A is independent
    int dpA = __builtin_popcountll(NA);
    uint64_t UA = A | NA;
    uint64_t J = full ^ UA;
    int even = (D.n % 2 == 0) ? 1 : 0;

    uint64_t SA = 0;
    for (uint64_t m = J; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if ((D.in[x] & J) == 0) SA |= (1ULL << x);
    }

    uint64_t Jrem = J;
    int Q0 = 0, R0 = 0;
    while (true) {
        int best_s = -1, best_deg = 0;
        for (uint64_t m = Jrem; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            if ((D.in[x] & Jrem) == 0) {
                int deg = __builtin_popcountll(D.out[x] & Jrem);
                if (deg > best_deg) { best_deg = deg; best_s = x; }
            }
        }
        if (best_s == -1) break;
        ++Q0;
        uint64_t rem = (1ULL << best_s) | (D.out[best_s] & Jrem);
        R0 += __builtin_popcountll(rem);
        Jrem ^= rem;
    }

    uint64_t Siso = 0;
    int i_cov = 0;
    for (uint64_t m = Jrem; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        if ((D.in[x] & Jrem) == 0 && (D.out[x] & Jrem) == 0) {
            if ((SA >> x) & 1ULL) Siso |= (1ULL << x);
            else ++i_cov;
        }
    }
    int s_iso = __builtin_popcountll(Siso);
    int r0m2q0 = R0 - 2 * Q0;

    // Check A_hit = empty: |Q| <= floor((n + 2 - dpA - s_iso - r0m2q0 - i_cov) / 2)
    // Need n + 2 - dpA - s_iso - r0m2q0 - i_cov <= n + (n%2) -> dpA + s_iso + r0m2q0 + i_cov >= 2 - (n%2)
    int empty_margin = (2 - (D.n % 2)) - (dpA + s_iso + r0m2q0 + i_cov);
    if (empty_margin > 0) return empty_margin; // A_hit=empty could exceed floor(n/2)

    // Now check the 3 non-empty subsets B' of {u, v}:
    // Condition for counterexample: exists B' != empty with
    // 2*|S_iso(A; B')| - |S_iso| >= dpA + 2|B'| - 2 + 1 + r0m2q0 + i_cov + even
    int s_only_u = 0, s_only_v = 0;
    for (uint64_t m = Siso; m; m &= m - 1) {
        int x = __builtin_ctzll(m);
        bool hit_u = (D.in[x] & D.out[u]) != 0;
        bool hit_v = (D.in[x] & D.out[v]) != 0;
        if (hit_u && !hit_v) ++s_only_u;
        if (hit_v && !hit_u) ++s_only_v;
    }
    int base = dpA + r0m2q0 + i_cov + even;
    int m_both = s_iso - (base + 3);
    int m_u    = (2 * s_only_u - s_iso) - (base + 1);
    int m_v    = (2 * s_only_v - s_iso) - (base + 1);
    return max({m_both, m_u, m_v});
}

void check_2seed_all(const string& name, const Digraph& D) {
    int best_val = 1e9, best_u = -1, best_v = -1, kills = 0, pairs = 0;
    for (int u = 0; u < D.n; ++u) {
        for (int v = u + 1; v < D.n; ++v) {
            if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
            ++pairs;
            int val = eval_2seed(D, u, v);
            if (val < best_val) { best_val = val; best_u = u; best_v = v; }
            if (val < 0) ++kills;
        }
    }
    cout << name << " (n=" << D.n << "): indep_pairs=" << pairs
         << ", 2-seed kills=" << kills << ", min_margin=" << best_val
         << " at (" << best_u << "," << best_v << ")\n";
}

Digraph build_k3_hub_4leaves() {
    Digraph D(15);
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) if (i != j) D.add_arc(i, j);
        for (int k = 0; k < 4; ++k) {
            int l = 3 + i * 4 + k;
            D.add_arc(i, l);
            for (int j = 0; j < 3; ++j) if (i != j) D.add_arc(l, j);
        }
    }
    return D;
}

Digraph build_p7_3sinks() {
    Digraph D(28);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; ++i) {
        for (int g : qr) D.add_arc(i, (i + g) % 7);
        for (int k = 0; k < 3; ++k) {
            int s = 7 + i * 3 + k;
            D.add_arc(i, s);
        }
    }
    return D;
}

Digraph build_c5_4leaves_prev() {
    Digraph D(25);
    for (int i = 0; i < 5; ++i) {
        D.add_arc(i, (i + 1) % 5);
        D.add_arc(i, (i + 2) % 5);
        for (int k = 0; k < 4; ++k) {
            int l = 5 + i * 4 + k;
            D.add_arc(i, l);
            D.add_arc(l, (i + 4) % 5);
        }
    }
    return D;
}

Digraph build_sl_c3(int r, int q) {
    int H = 3 * r;
    int n = H + H * q;
    Digraph D(n);
    for (int i = 0; i < 3; ++i) {
        int nxt = (i + 1) % 3;
        int prv = (i + 2) % 3;
        for (int a = 0; a < r; ++a) {
            int u = i * r + a;
            for (int b = 0; b < r; ++b) D.add_arc(u, nxt * r + b);
            for (int j = 0; j < q; ++j) {
                int p = H + u * q + j;
                D.add_arc(u, p);
                for (int b = 0; b < r; ++b) D.add_arc(p, prv * r + b);
            }
        }
    }
    return D;
}

int main() {
    cout << "=== 2-Seed CL Source-Repair on Sharp Witnesses ===\n";
    check_2seed_all("K3_hub_4leaves (n=15)", build_k3_hub_4leaves());
    check_2seed_all("P7_3sinks (n=28)", build_p7_3sinks());
    check_2seed_all("C5_2_hub_4leaves_prev (n=25)", build_c5_4leaves_prev());
    check_2seed_all("SL-C3[I2]+4p (n=30)", build_sl_c3(2, 4));
    check_2seed_all("SL-C3[I3]+3p (n=36)", build_sl_c3(3, 3));
    return 0;
}
