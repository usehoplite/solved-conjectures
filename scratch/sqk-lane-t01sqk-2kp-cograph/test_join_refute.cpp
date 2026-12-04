#include <bits/stdc++.h>
using namespace std;
using Mask = uint64_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_indep(Mask S) const {
        Mask tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if (out[u] & S) return false;
        }
        return true;
    }
    Mask out_closed(Mask S) const {
        Mask res = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    Mask reach2(Mask S) const { return out_closed(out_closed(S)); }
    bool is_qk(Mask S) const { return is_indep(S) && reach2(S) == ((1ULL << n) - 1); }
    bool is_t01_qk(Mask S, int v) const { return is_qk(S) && ((out_closed(S) >> v) & 1ULL); }
};

// Given source-free digraph S of order s, and two vertices v, f in S:
// Build H = K_r_bar join S (r = s + 2, so m = 2s + 2, floor(m/2) = s + 1 < r):
// Wait: f -> L, L -> S \ {f}.
// Actually we can test ANY nonempty F <= S with F -> L and L -> S \ F!
// For Q <= S to be a T01-QK of H for v:
// 1. Q is indep in S
// 2. v in N^+_S[Q]
// 3. Q hits N^-_S[F] (i.e. N^+_S[Q] & F != 0, so Q 2-dominates L!)
// 4. Every x in S is 2-dominated by Q in H: note if Q hits F, then Q -> L -> S \ F 2-dominates ALL of S \ F!
//    Otherwise (Q & F == 0), Q can only reach S via S (since Q has no arc to L!).
// Let's just check directly on the actual digraph H (with r = s + 1, or r = s + 2)!
bool check_S_vf(const Digraph& S, int v, int f) {
    int s = S.n;
    int r = s + 2;
    int m = s + r;
    Digraph H(m);
    for (int i = 0; i < s; ++i)
        for (int j = 0; j < s; ++j)
            if ((S.out[i] >> j) & 1ULL) H.add_arc(i, j);
    for (int w = s; w < m; ++w) {
        H.add_arc(f, w);
        for (int i = 0; i < s; ++i) if (i != f) H.add_arc(w, i);
    }
    assert(H.source_free());
    // Check if ANY subset Q <= S is a T01-QK of H for v!
    // (Note: NO proper subset of L can be a QK of H since f has no in-neighbor in L!)
    for (Mask Q = 1; Q < (1ULL << s); ++Q) {
        if (H.is_t01_qk(Q, v)) return true;
    }
    return false;
}

void gen_cograph_rec(Digraph& D, int l, int r, double p_digon, mt19937_64& rng) {
    int len = r - l;
    if (len <= 1) return;
    int op = rng() % 2;
    int split = l + 1 + (rng() % (len - 1));
    gen_cograph_rec(D, l, split, p_digon, rng);
    gen_cograph_rec(D, split, r, p_digon, rng);
    if (op == 1) {
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int i = l; i < split; ++i) {
            for (int j = split; j < r; ++j) {
                double x = U(rng);
                if (x < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (x < p_digon + (1.0 - p_digon) * 0.5) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
    }
}

int main() {
    mt19937_64 rng(4242);
    int gen_tested = 0, gen_ce = 0;
    int bip_tested = 0, bip_ce = 0;
    int cog_tested = 0, cog_ce = 0;

    // 1. Random general source-free S (s = 3..8)
    for (int s = 3; s <= 8; ++s) {
        for (int trial = 0; trial < 5000; ++trial) {
            Digraph S(s);
            double p = 0.2 + 0.6 * (trial % 4) / 3.0;
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < s; ++i)
                for (int j = 0; j < s; ++j)
                    if (i != j && U(rng) < p) S.add_arc(i, j);
            for (int i = 0; i < s; ++i) if (S.in[i] == 0) S.add_arc((i + 1) % s, i);
            int v = 0, f = 1;
            gen_tested++;
            if (!check_S_vf(S, v, f)) {
                gen_ce++;
                if (gen_ce <= 3) {
                    cout << "GENERAL CE FOUND! s=" << s << " (m=" << 2*s+2 << ")\n";
                    for (int i = 0; i < s; ++i) {
                        cout << "  " << i << " -> ";
                        for (int j = 0; j < s; ++j) if ((S.out[i] >> j) & 1ULL) cout << j << " ";
                        cout << "\n";
                    }
                }
            }
        }
    }

    // 2. Random bipartite (1-KP) source-free S (s = 4..9) -> H = K_r_bar join S is 2-KP!
    for (int s = 4; s <= 9; ++s) {
        for (int trial = 0; trial < 5000; ++trial) {
            Digraph S(s);
            int a = 1 + (rng() % (s - 1));
            double p = 0.2 + 0.6 * (trial % 4) / 3.0;
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < a; ++i)
                for (int j = a; j < s; ++j) {
                    if (U(rng) < p) S.add_arc(i, j);
                    if (U(rng) < p) S.add_arc(j, i);
                }
            for (int i = 0; i < s; ++i) if (S.in[i] == 0) {
                if (i < a) S.add_arc(a + rng() % (s - a), i);
                else S.add_arc(rng() % a, i);
            }
            int v = rng() % s, f = rng() % s;
            if (v == f) f = (v + 1) % s;
            bip_tested++;
            if (!check_S_vf(S, v, f)) {
                bip_ce++;
                if (bip_ce <= 3) {
                    cout << "2-KP (BIPARTITE S) CE FOUND! s=" << s << " a=" << a << " v=" << v << " f=" << f << "\n";
                    for (int i = 0; i < s; ++i) {
                        cout << "  " << i << " -> ";
                        for (int j = 0; j < s; ++j) if ((S.out[i] >> j) & 1ULL) cout << j << " ";
                        cout << "\n";
                    }
                }
            }
        }
    }

    // 3. Random cograph source-free S (s = 3..9) -> H = K_r_bar join S is COGRAPH!
    for (int s = 3; s <= 9; ++s) {
        for (int trial = 0; trial < 5000; ++trial) {
            Digraph S(s);
            double pd = (trial % 3 == 0) ? 0.0 : 0.2;
            gen_cograph_rec(S, 0, s, pd, rng);
            if (!S.source_free()) continue;
            int v = rng() % s, f = rng() % s;
            if (v == f) f = (v + 1) % s;
            cog_tested++;
            if (!check_S_vf(S, v, f)) {
                cog_ce++;
                if (cog_ce <= 3) {
                    cout << "COGRAPH CE FOUND! s=" << s << " v=" << v << " f=" << f << "\n";
                    for (int i = 0; i < s; ++i) {
                        cout << "  " << i << " -> ";
                        for (int j = 0; j < s; ++j) if ((S.out[i] >> j) & 1ULL) cout << j << " ";
                        cout << "\n";
                    }
                }
            }
        }
    }

    cout << "Summary:\n";
    cout << "  General S: tested=" << gen_tested << " CE=" << gen_ce << "\n";
    cout << "  Bipartite S (2-KP H): tested=" << bip_tested << " CE=" << bip_ce << "\n";
    cout << "  Cograph S (Cograph H): tested=" << cog_tested << " CE=" << cog_ce << "\n";
    return 0;
}
