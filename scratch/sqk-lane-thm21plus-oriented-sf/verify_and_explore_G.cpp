#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    bool is_oriented() const {
        for (int i = 0; i < n; i++) if (out[i] & in[i]) return false;
        return true;
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; i++) if (out[i] == 0) return false;
        return true;
    }
    int max_out() const {
        int d = 0;
        for (int i = 0; i < n; i++) d = max(d, __builtin_popcountll(out[i]));
        return d;
    }
    int max_in() const {
        int d = 0;
        for (int i = 0; i < n; i++) d = max(d, __builtin_popcountll(in[i]));
        return d;
    }
    // Lane 138 Thm 2.1: transitive-out arc u->v with d^-(v)>=2 and N^+(v) <= N^+[u]
    int count_trans_out_arcs() const {
        int cnt = 0;
        for (int u = 0; u < n; u++) {
            u64 Nu = out[u] | (1ULL << u);
            for (int v = 0; v < n; v++) {
                if (((out[u] >> v) & 1) && __builtin_popcountll(in[v]) >= 2) {
                    if ((out[v] & ~Nu) == 0) cnt++;
                }
            }
        }
        return cnt;
    }
};

Digraph make_G(int k, int m, int L) {
    // k layers, each has m hubs and m*L leaves
    // hub(c, j) = c*m + j
    // leaf(c, j, t) = k*m + (c*m + j)*L + t
    int n = k * m * (1 + L);
    Digraph D(n);
    auto hub = [&](int c, int j) { return c * m + j; };
    auto leaf = [&](int c, int j, int t) { return k * m + (c * m + j) * L + t; };
    for (int c = 0; c < k; c++) {
        int cnext = (c + 1) % k;
        for (int j = 0; j < m; j++) {
            int h = hub(c, j);
            // hub -> all hubs in next layer
            for (int j2 = 0; j2 < m; j2++) D.add_arc(h, hub(cnext, j2));
            // hub -> own leaves; leaves -> other hubs in same layer
            for (int t = 0; t < L; t++) {
                int lf = leaf(c, j, t);
                D.add_arc(h, lf);
                for (int j2 = 0; j2 < m; j2++)
                    if (j2 != j) D.add_arc(lf, hub(c, j2));
            }
        }
    }
    return D;
}

// Check Theorem 2.1+ across 3 peeling modes + random peeling orders
int check_thm21_plus_full(const Digraph& D, bool verbose = false) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    int parity = (n % 2 == 0) ? 1 : 0;
    int worst = 1e9;
    mt19937 rng(12345);
    for (int v = 0; v < n; v++) {
        int dv = __builtin_popcountll(D.out[v]);
        if (dv == 0) continue;
        u64 J = all & ~(D.out[v] | (1ULL << v));
        u64 Sv = 0, tmp = J;
        while (tmp) {
            int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
            if ((D.in[u] & J) == 0) Sv |= (1ULL << u);
        }
        int v_worst = 1e9;
        for (int mode = 0; mode < 10; mode++) {
            u64 Jrem = J;
            int q0 = 0, r0 = 0;
            while (true) {
                vector<int> cands;
                u64 t = Jrem;
                while (t) {
                    int u = __builtin_ctzll(t); t &= t - 1;
                    if ((D.in[u] & Jrem) == 0 && (D.out[u] & Jrem)) cands.push_back(u);
                }
                if (cands.empty()) break;
                int pick = cands[0];
                if (mode == 1) pick = cands.back();
                else if (mode == 2) {
                    pick = *max_element(cands.begin(), cands.end(), [&](int a, int b) {
                        return __builtin_popcountll(D.out[a] & Jrem) < __builtin_popcountll(D.out[b] & Jrem);
                    });
                } else if (mode >= 3) {
                    pick = cands[rng() % cands.size()];
                }
                u64 rem = (1ULL << pick) | (D.out[pick] & Jrem);
                q0++; r0 += __builtin_popcountll(rem); Jrem &= ~rem;
            }
            int s_iso = 0, i_cov = 0;
            u64 t = Jrem;
            while (t) {
                int u = __builtin_ctzll(t); t &= t - 1;
                if ((D.in[u] & Jrem) == 0) {
                    if (Sv & (1ULL << u)) s_iso++;
                    else i_cov++;
                }
            }
            int m = s_iso - (dv + 2 + (r0 - 2 * q0) + i_cov + parity);
            v_worst = min(v_worst, m);
        }
        worst = min(worst, v_worst);
        if (verbose && (v == 0 || v == 9)) {
            cout << "  v=" << v << " (d+=" << dv << ", d-=" << __builtin_popcountll(D.in[v])
                 << "): min margin across 10 peelings = " << v_worst << "\n";
        }
    }
    return worst;
}

// Check Theorem U+: for every v, Delta(v) = |S_v| - d^+(v) - 1?
// Wait: Lane 120 Thm U+: Delta_U+(v) = |S_v| - d^+(v) (actually source-omitting:
// if v is omitted, S_v is added? Let's compute exact |S_v| - d^+(v) - 1 and also U+ deficit!)
// In Lane 120 Thm U+: removing N^+[v] creates |S_v| sources; if |S_v| - (d^+(v) + 1) <= 0 (or <= +1 for odd n)
// Specifically, Lane 120 Thm U+ says in a min-CE: |S_v| - d^+(v) >= 2 (i.e. Delta = |S_v| - d^+(v) - 1 >= 1, wait:
// in Lane 141, P7_3sinks had min_U+ = +3 where d^+(h)=6, |S_h|=9 -> |S_h| - d^+(h) = 3!
// And C5_2_hub_4leaves_prev had min_U+ = +2 where d^+(h)=6, |S_h|=8 -> |S_h| - d^+(h) = 2!)
// Let's report min_v (|S_v| - d^+(v))!
int min_U_plus(const Digraph& D) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    int best = 1e9;
    for (int v = 0; v < n; v++) {
        int dv = __builtin_popcountll(D.out[v]);
        if (dv == 0) continue;
        u64 J = all & ~(D.out[v] | (1ULL << v));
        int sv = 0;
        u64 tmp = J;
        while (tmp) {
            int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
            if ((D.in[u] & J) == 0) sv++;
        }
        best = min(best, sv - dv);
    }
    return best;
}

// Check Lane 141 Theorem 2.3 (2-Seed CL Source-Repair) for ALL independent pairs A = {u, v}!
// For independent A of size k=2:
// J = D - N^+[A], S_A = sources of J.
// Peel non-isolated sources of J_rem -> Q0, R0, S_iso(A), I_cov(A).
// Check condition: |N^+(A)| + |S_iso(A)| + (|R0| - 2|Q0|) + |I_cov(A)| >= k - 1[n odd] (here >= 1 if odd, >= 2 if even)
// Theorem 2.3 requires: there exists non-empty B' <= A such that
// |S_iso(A; B')| - |S_iso(A) \ S_iso(A; B')| >= |N^+(A)| + 2|B'| - k + 1 + (|R0| - 2|Q0|) + |I_cov(A)| + 1[n even],
// where S_iso(A; B') = {s in S_iso(A) : N^-(s) cap N^+(B') != empty} (vertices of S_iso(A) 2-reached from B')!
// Wait: let's double check S_iso(A; B'): in k-seed repair, if we keep B' and drop A\B', then vertices of S_iso(A)
// NOT 2-reached from B' must be added to Q, while vertices 2-reached from B' are covered!
// Wait: if we KEEP A\B' and DROP B', then B' is the DROPPED set (killed by Q0 u Q_res -> B')!
// So S_iso(A; B') = {s in S_iso(A) : N^-(s) <= N^+(B') \ N^+(A\B')? No: s is NOT 2-reached from A\B' iff N^-(s) cap N^+(A\B') == empty!}
// Let's check BOTH interpretations!
pair<int, int> check_2seed(const Digraph& D) {
    int n = D.n;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    int parity = (n % 2 == 0) ? 1 : 0;
    int min_margin = 1e9, pairs = 0;
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            if (((D.out[u] >> v) & 1) || ((D.out[v] >> u) & 1)) continue;
            pairs++;
            u64 NA = (D.out[u] | D.out[v]) & ~((1ULL << u) | (1ULL << v));
            u64 UA = NA | (1ULL << u) | (1ULL << v);
            u64 J = all & ~UA;
            u64 SA = 0, tmp = J;
            while (tmp) {
                int x = __builtin_ctzll(tmp); tmp &= tmp - 1;
                if ((D.in[x] & J) == 0) SA |= (1ULL << x);
            }
            u64 Jrem = J;
            int q0 = 0, r0 = 0;
            while (true) {
                int pick = -1;
                u64 t = Jrem;
                while (t) {
                    int x = __builtin_ctzll(t); t &= t - 1;
                    if ((D.in[x] & Jrem) == 0 && (D.out[x] & Jrem)) { pick = x; break; }
                }
                if (pick == -1) break;
                u64 rem = (1ULL << pick) | (D.out[pick] & Jrem);
                q0++; r0 += __builtin_popcountll(rem); Jrem &= ~rem;
            }
            u64 Siso = 0;
            int i_cov = 0;
            u64 t = Jrem;
            while (t) {
                int x = __builtin_ctzll(t); t &= t - 1;
                if ((D.in[x] & Jrem) == 0) {
                    if (SA & (1ULL << x)) Siso |= (1ULL << x);
                    else i_cov++;
                }
            }
            int s_iso_cnt = __builtin_popcountll(Siso);
            int na_cnt = __builtin_popcountll(NA);
            // For each non-empty B' <= {u, v} (the dropped set!):
            // A \ B' is kept. A vertex s in S_iso needs to be added to Q iff s is NOT 2-reached from A \ B',
            // i.e., N^-(s) cap N^+(A \ B') == empty!
            int best_B = -1e9;
            for (int mask = 1; mask <= 3; mask++) {
                int bsz = __builtin_popcount(mask);
                u64 N_kept = 0;
                if (!(mask & 1)) N_kept |= D.out[u];
                if (!(mask & 2)) N_kept |= D.out[v];
                int need_add = 0;
                u64 ts = Siso;
                while (ts) {
                    int s = __builtin_ctzll(ts); ts &= ts - 1;
                    if ((D.in[s] & N_kept) == 0) need_add++;
                }
                int kept_cov = s_iso_cnt - need_add;
                int lhs = need_add - kept_cov;
                int rhs = na_cnt + 2 * bsz - 2 + 1 + (r0 - 2 * q0) + i_cov + parity;
                best_B = max(best_B, lhs - rhs);
            }
            min_margin = min(min_margin, best_B);
        }
    }
    return {min_margin, pairs};
}

int main() {
    auto G = make_G(3, 3, 4);
    cout << "=== G(3, 3, 4) ===\n";
    cout << "n=" << G.n << " ori=" << G.is_oriented() << " sf=" << G.is_sink_free()
         << " srcf=" << G.is_source_free() << " Delta+=" << G.max_out() << " Delta-=" << G.max_in() << "\n";
    cout << "trans_out_arcs=" << G.count_trans_out_arcs() << "\n";
    int m21 = check_thm21_plus_full(G, true);
    cout << "Theorem 2.1+ min_margin (all vertices, 10 peelings each) = " << m21 << "\n";
    cout << "Theorem U+ min(|S_v| - d^+(v)) = " << min_U_plus(G) << "\n";
    auto [m2s, npairs] = check_2seed(G);
    cout << "Theorem 2.3 (2-Seed CL Repair) across " << npairs << " indep pairs: min_margin = " << m2s << "\n";

    cout << "\n=== Testing G(k, m, L) parameter sweep ===\n";
    for (int k : {3, 4, 5}) {
        for (int m : {3, 4}) {
            for (int L = 2; L <= 6; L++) {
                int n = k * m * (1 + L);
                if (n > 64) continue;
                auto D = make_G(k, m, L);
                int mm = check_thm21_plus_full(D, false);
                if (mm >= 0) {
                    auto [ms2, _] = check_2seed(D);
                    cout << "PASS G(" << k << "," << m << "," << L << "): n=" << n
                         << " Delta+=" << D.max_out() << " Delta-=" << D.max_in()
                         << " Thm2.1+_min=" << mm << " 2Seed_min=" << ms2
                         << " U+_min=" << min_U_plus(D) << " trans_out=" << D.count_trans_out_arcs() << "\n";
                }
            }
        }
    }
    return 0;
}
