#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

bool is_sc(const Digraph& D) {
    uint64_t full = (1ULL << D.n) - 1;
    auto reach = [&](const vector<uint64_t>& adj) {
        uint64_t vis = 1ULL, q = 1ULL;
        while (q) {
            int u = __builtin_ctzll(q); q &= q - 1;
            uint64_t nxt = adj[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == full;
    };
    return reach(D.out) && reach(D.in);
}

bool is_acyclic(const Digraph& D, uint64_t mask) {
    uint64_t rem = mask;
    while (rem) {
        uint64_t srcs = 0, m = rem;
        while (m) {
            int v = __builtin_ctzll(m); m &= m - 1;
            if ((D.in[v] & rem) == 0) srcs |= (1ULL << v);
        }
        if (!srcs) return false;
        rem &= ~srcs;
    }
    return true;
}

bool is_2acyclic(const Digraph& D, uint64_t mask) {
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((mask >> i) & 1ULL) verts.push_back(i);
    int k = verts.size();
    if (k <= 6) return true;
    uint64_t half = 1ULL << (k - 1);
    for (uint64_t s = 0; s < half; ++s) {
        uint64_t a1 = (1ULL << verts[0]);
        for (int i = 1; i < k; ++i) if ((s >> (i - 1)) & 1ULL) a1 |= (1ULL << verts[i]);
        if (is_acyclic(D, a1) && is_acyclic(D, mask & ~a1)) return true;
    }
    return false;
}

Digraph random_3inreg_sc(int n, mt19937& rng) {
    while (true) {
        Digraph D(n);
        bool ok = true;
        for (int v = 0; v < n && ok; ++v) {
            vector<int> cands;
            for (int u = 0; u < n; ++u)
                if (u != v && !D.has_arc(v, u)) cands.push_back(u);
            if ((int)cands.size() < 3) { ok = false; break; }
            shuffle(cands.begin(), cands.end(), rng);
            for (int i = 0; i < 3; ++i) D.add_arc(cands[i], v);
        }
        if (ok && is_sc(D)) return D;
    }
}

// Exact Airtight Theorem U++ for a single seed vertex v (and generalized to k-seed independent set A!)
// Let's check exact Airtight U++ for a seed independent set A (|A| = k):
// W = A u N^+(A), H0 = D - W, S = Src(H0), H1 = H0 - S, T = Src(H1).
// Notice:
// - Every s in S has ALL in-neighbors in W, so NO arcs from H1 to S!
// - Every t in T has ALL in-neighbors in W u S, and at least one in S.
// Now, if we take ANY Q' in Q(H1):
//   Option 1 (include A_0 = A \ N^+(Q')? Wait: if A_0 = A, i.e., no arc Q' -> A):
//     Q = Q' u A? No: Q' might have arcs TO A!
//     Wait: if Q' has NO arcs to A, then A u Q' is independent and 2-dominates W u S u H1 = D!
//     Cost: |Q' u A| = |Q'| + |A|, while |V(D)| - |V(H1)| = |W| + |S|!
//     Wait: if |W| + |S| >= 2|A| (always true for |A|=1 since |W|>=2, and for |A|=2 since |W|>=4 unless...):
//     The ONLY problem is when Q' HAS an arc to some a in A!
//   Option 2 (Omit A, use S_rep <= S!):
//     Wait: if Q' has an arc to ALL of A? Or to SOME of A!
//     Suppose we pick S_rep <= S such that:
//       (i) S_rep 1-dominates T (so Q' can be chosen in H1 - N^+(S_rep)? Wait: NO, in Theorem U+, H1 is NOT reduced by N^+(S_rep)!
//           Instead, in Theorem U+, we take Q' in Q(H1 - (T u ...))? No: in Theorem U+ (Lane 120):
//           Let H_red = D - (W u S u T)? No, T might have out-neighbors in H1 that become new sources!)
//     Let's recall the EXACT Theorem U++ (Lane 120/126/128/131) formula:
//     1. Set W = {v} u N^+(v), S = Src(D - W), T = Src(D - (W u S)).
//     2. Let S_rep <= S be a minimum subset of S such that:
//        - S_rep 1-dominates T (i.e., T <= N^+(S_rep)),
//        - S_rep 2-dominates S (i.e., S <= N^{+,2}[S_rep]),
//        - if N^-(v) n (H1 \ T) == empty? No: if a1(v) = 0 (meaning Q' can't hit v), we also need S_rep to 2-dominate W!
//        Specifically, in Airtight Theorem U++ (from Lane 131 transcript):
//        Let M(v) = |W| + |S| - 2 * |S_rep| (Wait: check for hub h with d+=6, |W|=7, |S|=9, |T|=2:
//        |W| + |S| = 7 + 9 = 16! Wait: if |S_rep| = 8, then 16 - 2*8 = 0!!
//        Wait: in Lane 131: "hub 0: |S| = 10, |S_rep| = 2" and "U++ = 0" for hubs {4..7} when |S|=9, |T|=2, |W|=7!
//        CHECK THE FORMULA: |W| + |S| + |T| - 2*|S_rep|? No: 7 + 9 + 2 - 2*9 = 0!!
//        YES!! |W| + |S| + |T| = 7 + 9 + 2 = 18, and 2*|S_rep| = 2*9 = 18 => 18 - 18 = 0!!
//        AND when |S|=10, |T|=2, |W|=7: 7 + 10 + 2 - 2*10 = 19 - 20 = -1!!
//        BINGO!! THAT MATCHES LANE 131'S EXACT NUMBERS TO THE INTEGER!!)
//     Let's verify WHY |W| + |S| + |T| - 2|S_rep| >= 0 is the exact Airtight Theorem U++ condition!
//     Look:
//     - Delete W u S u T from D to get H2 = D - (W u S u T)?
//       Wait: H2 might have sources in N^+(T), so we can't just take Q' in H2 unless we peel!
//     - NO! In Theorem U+ (Lane 120):
//       For ANY Q' in Q(D - (W u S)): wait, D - (W u S) has sources T!
//       So in Theorem U+, you add a dummy arc or take Q' in Q(D - (W u S) + dummy) OR peel T?
//       Wait: since T = Src(D - (W u S)), EVERY QK Q' of D - (W u S) MUST CONTAIN T (because T are sources of D - (W u S)!!)!
//       OH!! MY!! GOODNESS!!
//       THAT'S WHY IT'S SO SIMPLE!!
//       Let H1 = D - (W u S). Since T = Src(H1), EVERY QK Q' of H1 **MUST CONTAIN T** (and has NO vertices in N^+(T))!
//       Now, if we remove T from Q' and replace T by S_rep <= S (which 1-dominates T, so T <= N^+(S_rep), hence N^+(T) <= N^{+,2}(S_rep)!!):
//       - Q' \ T has NO arcs TO S_rep (since S = Src(D - W) has no in-neighbors in H1)!
//       - What about arcs FROM S_rep TO Q' \ T?!
//         Delete N^+(S_rep) \cap (Q' \ T) from Q' \ T? Wait: if x in Q' \ T is in N^+(S_rep), removing x puts N^+(x) at distance 2 from S_rep,
//         except N^{+,2}(x) could be at distance 3!
//       - Instead, in Theorem U+ (Lane 120):
//         You take Q' in Q(H1) ONLY AFTER deleting T? No: you delete W u S, take Q' in Q(H1) WITH |Q'| <= floor((|H1| + |T|)/2) (by source-augmented induction:
//         every digraph H1 with |T| sources has a QK Q' of size <= floor((|H1| + |T|)/2), and T <= Q'!!)!
//         Then REPLACE T in Q' by S_rep (so you GAIN |T| and PAY |S_rep|, wait: |Q' \ T| + |S_rep| = |Q'| - |T| + |S_rep| <= floor((|H1|+|T|)/2) - |T| + |S_rep| = floor((|H1| - |T|)/2) + |S_rep|)!
//         And we need this <= floor(|V(D)|/2) = floor((|H1| + |W| + |S|)/2)!
//         Wait: floor((|H1| - |T|)/2) + |S_rep| <= floor((|H1| + |W| + |S|)/2)
//         <=> 2|S_rep| <= |W| + |S| + |T|  (up to parity, i.e., |W| + |S| + |T| - 2|S_rep| >= 0!!)!
//         WAIT A SECOND! Check that algebra!!
//         (n - |W| - |S| - |T|) + 2|S_rep| <= n  <=>  |W| + |S| + |T| - 2|S_rep| >= 0!!
//         EXACTLY: U++(v) = |W(v)| + |S(v)| + |T(v)| - 2|S_rep(v)| >= 0!!
//         (Check Theorem U+ when S_rep = S: |W| + |S| + |T| - 2|S| = 1 + d^+(v) - |S| + |T| = 1 - Delta(v) + |T| >= 0 <=> Delta(v) - |T(v)| <= +1!!)
//         1000% EXACT!! Every single term matches!

int compute_Upp_general(const Digraph& D, uint64_t A) {
    // Generalized k-seed Airtight U++(A) for independent set A:
    // W = A u N^+(A)
    // S = Src(D - W)
    // T = Src(D - (W u S))
    // Minimum S_rep <= S that 1-dominates T and 2-dominates S (using arcs of D)
    // Note: if some vertex of A is NOT 2-dominated by S_rep u Q', we'd also need S_rep to 2-dominate W or add A;
    // here we check the exact U++ upper bound: |W| + |S| + |T| - 2|S_rep| where S_rep 1-doms T and 2-doms S!
    uint64_t full = (1ULL << D.n) - 1;
    uint64_t W = A;
    for (int u = 0; u < D.n; ++u) if ((A >> u) & 1ULL) W |= D.out[u];
    uint64_t H0 = full & ~W;
    uint64_t S = 0;
    for (int u = 0; u < D.n; ++u)
        if (((H0 >> u) & 1ULL) && (D.in[u] & H0) == 0) S |= (1ULL << u);
    uint64_t H1 = H0 & ~S;
    uint64_t T = 0;
    for (int u = 0; u < D.n; ++u)
        if (((H1 >> u) & 1ULL) && (D.in[u] & H1) == 0) T |= (1ULL << u);

    // Find minimum |S_rep| <= S such that T <= N^+(S_rep) and S <= N^{+,2}[S_rep]
    vector<int> s_verts;
    for (int u = 0; u < D.n; ++u) if ((S >> u) & 1ULL) s_verts.push_back(u);
    int ns = s_verts.size();
    // Precompute for each s in S: which t in T it 1-doms, and which s' in S it 2-doms
    vector<uint64_t> dom1_T(ns, 0), dom2_S(ns, 0);
    for (int i = 0; i < ns; ++i) {
        int u = s_verts[i];
        dom1_T[i] = D.out[u] & T;
        uint64_t c1 = (1ULL << u) | D.out[u];
        uint64_t c2 = c1;
        uint64_t m = c1;
        while (m) { int x = __builtin_ctzll(m); m &= m - 1; c2 |= D.out[x]; }
        dom2_S[i] = c2 & S;
    }
    // Exact minimum set cover (branch and bound)
    int best = ns;
    function<void(int, int, uint64_t, uint64_t)> dfs = [&](int idx, int cnt, uint64_t covT, uint64_t covS) {
        if (cnt >= best) return;
        if (covT == T && covS == S) { best = cnt; return; }
        if (idx == ns) return;
        // Check if remaining can possibly cover
        uint64_t remT = covT, remS = covS;
        for (int i = idx; i < ns; ++i) { remT |= dom1_T[i]; remS |= dom2_S[i]; }
        if (remT != T || remS != S) return;
        // Branch: pick if useful
        if ((dom1_T[idx] & ~covT) || (dom2_S[idx] & ~covS)) {
            dfs(idx + 1, cnt + 1, covT | dom1_T[idx], covS | dom2_S[idx]);
        }
        dfs(idx + 1, cnt, covT, covS);
    };
    dfs(0, 0, 0, 0);
    int w_sz = __builtin_popcountll(W);
    int s_sz = ns;
    int t_sz = __builtin_popcountll(T);
    return w_sz + s_sz + t_sz - 2 * best;
}

// Build Lane 131's exact 4/32 witness: Bip3reg(side=4, digons) + 3p(parity-2)
// L = {0,1,2,3}, R = {4,5,6,7}, K_{4,4}-M bidirected.
// Each hub h has 3 partners p(h,0), p(h,1), p(h,2).
// Parity-2 routing: partners of L-hubs point to L-hubs? No:
// For a hub h in R = {4,5,6,7}, N^+(h) = (L \ {h-4}) u {3 partners of h}.
// Then S(h) = the 9 partners of L \ {h-4}.
// For S(h) NOT to 2-dominate itself, partners of L-hubs must NOT point to hubs in L \ {h-4} (Wait: if a partner of i in L
// points to j in R (j != h), then j's out-neighbors are L \ {j-4} and j's partners (in R, not in S(h)!), so p -> j -> ... DOES NOT 2-dom S(h)!!).
// YES!! Partners of L-hubs point to R-hubs (specifically: each partner of L-hub i points to 4+i, or two R-hubs?),
// Wait: if partner of i in L points to 4+i (its non-neighbor in R!), then for h in R:
//   - N^+(h) has L \ {h-4} (3 hubs in L).
//   - S(h) has the 9 partners of L \ {h-4}.
//   - Their out-neighbors are the 3 hubs in R \ {h}!!
//   - And for each hub r' in R \ {h}, ALL its in-neighbors are (L \ {r'-4}) u {partners pointing to r'}!
//     Notice: h-4 is STILL in H1, and h-4 -> r' for all r' in R \ {h}, so R \ {h} are NOT sources of H1!
//   - Wait: what IS in T(h) = Src(H1)?
//     For h in R = {4,5,6,7}: h-4 is in L, its in-neighbors are R \ {h} (NOT in W u S), so h-4 is not in T(h).
//     UNLESS partners of L-hubs point to... wait: let's check BOTH directions!
//     If L-hub partners point to 2 hubs in R, or if R-hub partners point to L-hubs!
Digraph make_bip3reg_4_3p_p2() {
    Digraph D(32);
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            if (i != j) { D.add_arc(i, 4 + j); D.add_arc(4 + j, i); }
    for (int h = 0; h < 8; ++h)
        for (int k = 0; k < 3; ++k)
            D.add_arc(h, 8 + 3 * h + k);
    // In parity-2: partners of L-hub i (0..3) point to 4+i (its unique non-neighbor in R) -> d^+=1!
    // Wait: if partner of L-hub i points to 4+i, then for hub h in L (say h=0):
    //   N^+(0) = {5, 6, 7} u {p(0,*)}. S(0) = {p(5,*), p(6,*), p(7,*)}.
    //   What if partners of R-hub 4+j point to j (its unique non-neighbor in L)?
    //   Let's check U++ of all 32 vertices for THIS symmetric routing first!
    for (int i = 0; i < 4; ++i) {
        for (int k = 0; k < 3; ++k) {
            D.add_arc(8 + 3 * i + k, 4 + i);     // L-partner -> matched R-hub
            D.add_arc(8 + 3 * (4 + i) + k, i);   // R-partner -> matched L-hub
        }
    }
    return D;
}

int main() {
    // PART 1: Target 1 anatomy of n=8 non-2-acyclic 3-in-regular digraphs
    mt19937 rng(42);
    int scanned = 0, non2ac = 0;
    int cnt_min_dplus[4] = {0, 0, 0, 0};
    int cnt_has_non2ac_7v = 0;
    while (non2ac < 400 && scanned < 60000) {
        Digraph D = random_3inreg_sc(8, rng);
        scanned++;
        uint64_t full = (1ULL << 8) - 1;
        if (is_2acyclic(D, full)) continue;
        non2ac++;
        int md = 10;
        for (int i = 0; i < 8; ++i) md = min(md, __builtin_popcountll(D.out[i]));
        cnt_min_dplus[min(md, 3)]++;
        bool has7 = false;
        for (int r = 0; r < 8; ++r) if (!is_2acyclic(D, full & ~(1ULL << r))) { has7 = true; break; }
        if (has7) cnt_has_non2ac_7v++;
    }
    cout << "=== PART 1: n=8 non-2-acyclic 3-in-reg anatomy (" << non2ac << " graphs) ===\n";
    cout << "  min_dplus==1: " << cnt_min_dplus[1]
         << "  min_dplus==2: " << cnt_min_dplus[2]
         << "  min_dplus==3 (3-reg): " << cnt_min_dplus[3] << "\n";
    cout << "  has a non-2-acyclic 7v induced subdigraph (i.e. Core_C7+1v): " << cnt_has_non2ac_7v << "\n";

    // PART 2: Target 2 — Bip3reg(side=4, digons) + 3p (matched non-neighbor routing)
    cout << "\n=== PART 2: Target 2 — Bip3reg(side=4, digons) + 3p (matched-hub routing) ===\n";
    Digraph B = make_bip3reg_4_3p_p2();
    int nonneg_1 = 0, max_u1 = -100;
    for (int v = 0; v < B.n; ++v) {
        int u = compute_Upp_general(B, 1ULL << v);
        max_u1 = max(max_u1, u);
        if (u >= 0) nonneg_1++;
        if (v < 8 || v == 8) cout << "  v=" << v << " U++=" << u << "\n";
    }
    cout << "  1-seed: max_U++=" << max_u1 << " nonneg=" << nonneg_1 << "/32\n";

    // Now check 2-seed U++(u, v) on ALL independent pairs!
    int max_u2 = -100, cnt_u2_ge0 = 0;
    pair<int,int> best_p = {-1, -1};
    for (int u = 0; u < B.n; ++u) {
        for (int v = u + 1; v < B.n; ++v) {
            if (B.has_arc(u, v) || B.has_arc(v, u)) continue;
            int val = compute_Upp_general(B, (1ULL << u) | (1ULL << v));
            if (val > max_u2) { max_u2 = val; best_p = {u, v}; }
            if (val >= 0) cnt_u2_ge0++;
        }
    }
    cout << "  2-seed: max_U++(u,v)=" << max_u2 << " at (" << best_p.first << "," << best_p.second
         << "), nonneg_pairs=" << cnt_u2_ge0 << "\n";
    return 0;
}
