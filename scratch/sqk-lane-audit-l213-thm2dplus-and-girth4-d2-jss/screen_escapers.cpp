#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n_=0): n(n_) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add(int u, int v) { out[u] |= (1u<<v); in[v] |= (1u<<u); }
};

bool is_sc(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u<<n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q-1; uint32_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) return false;
    vis = 1; q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q-1; uint32_t nxt = D.in[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == all;
}

int girth(const Digraph& D) {
    int n = D.n, best = 999;
    for (int s = 0; s < n; ++s) {
        int dist[20]; fill(dist, dist+n, -1);
        queue<int> q;
        for (int v = 0; v < n; ++v) if (D.out[s] & (1u<<v)) { dist[v] = 1; q.push(v); }
        while (!q.empty()) {
            int u = q.front(); q.pop();
            if (u == s) { best = min(best, dist[u]); break; }
            if (dist[u] + 1 >= best) continue;
            uint32_t m = D.out[u];
            while (m) {
                int v = __builtin_ctz(m); m &= m-1;
                if (dist[v] == -1) { dist[v] = dist[u] + 1; q.push(v); }
            }
        }
    }
    return best;
}

// Check if U (bitmask) has a half-blocker x in H_mask for target set M_mask (subset of H_mask)
// x in H_mask is a half-blocker for M_mask in D[H_mask] if:
// N^-_H[x] cap M_mask == 0 AND for every q in N^-_H[x] and every m in M_mask, q adj m in H.
bool has_hb_in_sub(const Digraph& D, uint32_t H_mask, uint32_t M_mask) {
    if (__builtin_popcount(M_mask) <= 1) return true;
    uint32_t hm = H_mask;
    while (hm) {
        int x = __builtin_ctz(hm); hm &= hm - 1;
        uint32_t cl_in = ((D.in[x] & H_mask) | (1u << x));
        if (cl_in & M_mask) continue;
        bool ok = true;
        uint32_t qm = cl_in;
        while (qm && ok) {
            int q = __builtin_ctz(qm); qm &= qm - 1;
            uint32_t adj_q = (D.out[q] | D.in[q]) & H_mask;
            if ((M_mask & adj_q) != M_mask) ok = false;
        }
        if (ok) return true;
    }
    return false;
}

// Check if D has a single-vertex Unified HB+ / Common-Blocker 3-cycle elimination
bool hit_unified_hb_single(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u<<n) - 1;
    for (int k = 0; k < n; ++k) {
        uint32_t H = all ^ (1u<<k);
        // Check H source-free
        bool sf = true;
        for (int v = 0; v < n; ++v) if ((H & (1u<<v)) && (D.in[v] & H) == 0) { sf = false; break; }
        if (!sf) continue;
        uint32_t Ak = D.in[k] & H;
        uint32_t Bk = (D.out[k] & H) & ~Ak; // digon neighbors already 1-cover k
        // Check 2-reachability: every b in Bk must 2-reach k or be forced out
        // Standard sufficient: Bk subset of N^-_H(Ak), OR for each bad b in Bk \ N^-_H(Ak)
        // there is an Any-v witness v in H whose N^{--}_H[v] \subseteq Ak U N^-_H(Ak) U N^{+-}_H(b)
        uint32_t N1_Ak = Ak;
        {
            uint32_t m = Ak;
            while (m) { int a = __builtin_ctz(m); m &= m-1; N1_Ak |= (D.in[a] & H); }
        }
        uint32_t bad_B = Bk & ~N1_Ak;
        bool reach_ok = true;
        if (bad_B) {
            // Check Any-v for each b in bad_B
            uint32_t bm = bad_B;
            while (bm && reach_ok) {
                int b = __builtin_ctz(bm); bm &= bm - 1;
                uint32_t forb = ((D.out[b] | D.in[b]) & H) | (1u<<b);
                uint32_t rem = H & ~forb & ~N1_Ak;
                // Any Q in QK(H) with b in Q and Q cap N1_Ak == 0 must satisfy Q \subseteq rem U {b}
                // Check if some v in H cannot be 2-reached by {b} U rem
                uint32_t allowed = rem | (1u<<b);
                // Wait: v is 2-reached only by N^{--}_H[v]; if N^{--}_H[v] cap allowed == 0 -> contradiction!
                // Even stronger: check if N^{--}_H[v] cap rem == 0 and v not 2-reached by b
                uint32_t r1_b = (1u<<b) | (D.out[b] & H);
                uint32_t r2_b = r1_b;
                { uint32_t m = r1_b; while (m) { int u = __builtin_ctz(m); m &= m-1; r2_b |= (D.out[u] & H); } }
                bool blocked = false;
                uint32_t vm = H & ~r2_b;
                while (vm) {
                    int v = __builtin_ctz(vm); vm &= vm - 1;
                    uint32_t in1 = (D.in[v] & H) | (1u<<v);
                    uint32_t in2 = in1;
                    uint32_t m = in1;
                    while (m) { int u = __builtin_ctz(m); m &= m-1; in2 |= (D.in[u] & H); }
                    if ((in2 & rem) == 0) { blocked = true; break; }
                }
                if (!blocked) reach_ok = false;
            }
        }
        if (!reach_ok) continue;
        // Now check coverage: Bk has a half-blocker in H (or |Bk| <= 1), or a in Ak with N^-_H[a] subset Ak
        if (has_hb_in_sub(D, H, Bk)) return true;
        // Also check if some a in Ak has N^-_H[a] subset Ak (then Ak already 1-covers k with prob >= 1/2!)
        uint32_t am = Ak;
        while (am) {
            int a = __builtin_ctz(am); am &= am - 1;
            if (((D.in[a] & H) & ~Ak) == 0) return true;
        }
    }
    return false;
}

// Compute a single branch for Thm 2.D+ given independent nonempty A_mask
struct Branch {
    uint32_t A, U, S;
    int p_ub[20]; // in {0, 1, 2} representing {0, 1/2, 1}
    int c_lb[20]; // in {0, 1, 2} representing {0, 1/2, 1}
    bool valid;
};

Branch build_branch(const Digraph& D, uint32_t A_mask) {
    int n = D.n;
    Branch B; B.A = A_mask; B.valid = false;
    uint32_t all = (1u<<n) - 1;
    // Check A independent
    uint32_t outA = 0;
    { uint32_t m = A_mask; while (m) { int a = __builtin_ctz(m); m &= m-1; outA |= D.out[a]; } }
    if (outA & A_mask) return B;
    uint32_t R = all & ~(A_mask | outA);
    // Iterative source peeling on R
    uint32_t U = R;
    while (true) {
        uint32_t peeled = 0;
        uint32_t m = U;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if ((D.in[u] & U) == 0) peeled |= (1u<<u);
        }
        if (!peeled) break;
        U &= ~peeled;
    }
    uint32_t S = R & ~U;
    B.U = U; B.S = S;
    // Classify A_safe and A_hb
    uint32_t A_safe = 0, A_hb = 0, A_drop_half = 0;
    {
        uint32_t m = A_mask;
        while (m) {
            int a = __builtin_ctz(m); m &= m - 1;
            uint32_t Ma = D.in[a] & U;
            if (Ma == 0) { A_safe |= (1u<<a); A_hb |= (1u<<a); }
            else {
                if (has_hb_in_sub(D, U, Ma)) A_hb |= (1u<<a);
                // Check if some x in U has N^-_U[x] subset Ma (gives p_ub(a) = 1/2)
                uint32_t xm = U;
                while (xm) {
                    int x = __builtin_ctz(xm); xm &= xm - 1;
                    uint32_t cl_in = (D.in[x] & U) | (1u<<x);
                    if ((cl_in & ~Ma) == 0) { A_drop_half |= (1u<<a); break; }
                }
            }
        }
    }
    // Check 2-reachability of S: sufficient condition S \subseteq N^+(N^+(A_safe))
    if (S) {
        uint32_t n1_safe = 0, n2_safe = 0;
        uint32_t m = A_safe;
        while (m) { int a = __builtin_ctz(m); m &= m-1; n1_safe |= D.out[a]; }
        m = n1_safe;
        while (m) { int w = __builtin_ctz(m); m &= m-1; n2_safe |= D.out[w]; }
        if ((S & ~n2_safe) != 0) return B;
    }
    B.valid = true;
    uint32_t n1_safe = 0, n1_hb = 0;
    { uint32_t m = A_safe; while (m) { int a = __builtin_ctz(m); m &= m-1; n1_safe |= D.out[a]; } }
    { uint32_t m = A_hb;   while (m) { int a = __builtin_ctz(m); m &= m-1; n1_hb   |= D.out[a]; } }
    for (int v = 0; v < n; ++v) {
        uint32_t vb = 1u << v;
        if (A_mask & vb) {
            B.p_ub[v] = (A_drop_half & vb) ? 1 : 2;
            B.c_lb[v] = 2;
        } else if (outA & vb) {
            B.p_ub[v] = 0;
            if (n1_safe & vb) B.c_lb[v] = 2;
            else if (n1_hb & vb) B.c_lb[v] = 1;
            else {
                // Check if some x in U has N^-_U[x] subset N^-_D(v) cap U
                uint32_t mv = D.in[v] & U;
                int cl = 0;
                uint32_t xm = U;
                while (xm) {
                    int x = __builtin_ctz(xm); xm &= xm - 1;
                    if ((((D.in[x] & U) | (1u<<x)) & ~mv) == 0) { cl = 1; break; }
                }
                B.c_lb[v] = cl;
            }
        } else if (S & vb) {
            B.p_ub[v] = 0; B.c_lb[v] = 0;
        } else { // U
            B.p_ub[v] = 1; B.c_lb[v] = 1;
        }
    }
    return B;
}

// Check if uniform combination of a set of branches satisfies sum p_ub <= k and sum c_lb >= k
bool check_branches_unif(const vector<Branch>& bs, int n) {
    int k = (int)bs.size();
    for (int v = 0; v < n; ++v) {
        int sp = 0, sc = 0;
        for (int i = 0; i < k; ++i) { sp += bs[i].p_ub[v]; sc += bs[i].c_lb[v]; }
        if (sp > k || sc < k) return false;
    }
    return true;
}

// Check Thm 2.D+ with k=2 or k=3 singletons/pairs, AND separately check directed cycle branches of length L >= 3
bool hit_thm2dp_small(const Digraph& D) {
    int n = D.n;
    vector<Branch> sb(n);
    for (int i = 0; i < n; ++i) sb[i] = build_branch(D, 1u<<i);
    // k=2 singletons
    for (int i = 0; i < n; ++i) if (sb[i].valid)
        for (int j = i+1; j < n; ++j) if (sb[j].valid)
            if (check_branches_unif({sb[i], sb[j]}, n)) return true;
    // k=3 singletons
    for (int i = 0; i < n; ++i) if (sb[i].valid)
        for (int j = i+1; j < n; ++j) if (sb[j].valid)
            for (int l = j+1; l < n; ++l) if (sb[l].valid)
                if (check_branches_unif({sb[i], sb[j], sb[l]}, n)) return true;
    // k=2 pairs (size <= 2)
    vector<Branch> pb;
    for (int i = 0; i < n; ++i) {
        if (sb[i].valid) pb.push_back(sb[i]);
        for (int j = i+1; j < n; ++j) {
            if ((D.out[i] & (1u<<j)) || (D.out[j] & (1u<<i))) continue;
            Branch b = build_branch(D, (1u<<i)|(1u<<j));
            if (b.valid) pb.push_back(b);
        }
    }
    int m = (int)pb.size();
    for (int i = 0; i < m; ++i)
        for (int j = i+1; j < m; ++j)
            if (check_branches_unif({pb[i], pb[j]}, n)) return true;
    return false;
}

// Check if ANY directed cycle C of length L = 3..n gives a valid uniform Thm 2.D+ lift with A_i = {v_i}!
int hit_cycle_thm2dp(const Digraph& D) {
    int n = D.n;
    vector<Branch> sb(n);
    for (int i = 0; i < n; ++i) sb[i] = build_branch(D, 1u<<i);
    // Find elementary directed cycles (up to length n)
    vector<int> path;
    int found_len = 0;
    function<void(int, int, uint32_t)> dfs = [&](int start, int cur, uint32_t vis) {
        if (found_len) return;
        uint32_t nxt = D.out[cur];
        if ((nxt & (1u<<start)) && path.size() >= 3) {
            vector<Branch> bs;
            bool all_v = true;
            for (int v : path) { if (!sb[v].valid) { all_v = false; break; } bs.push_back(sb[v]); }
            if (all_v && check_branches_unif(bs, n)) { found_len = (int)path.size(); return; }
        }
        if ((int)path.size() >= min(n, 8)) return;
        while (nxt && !found_len) {
            int v = __builtin_ctz(nxt); nxt &= nxt - 1;
            if (v > start && !(vis & (1u<<v)) && sb[v].valid) {
                path.push_back(v);
                dfs(start, v, vis | (1u<<v));
                path.pop_back();
            }
        }
    };
    for (int s = 0; s < n && !found_len; ++s) if (sb[s].valid) {
        path = {s};
        dfs(s, s, 1u<<s);
    }
    return found_len;
}

// Modular check: two distinct vertices u, v with same out and in neighborhoods outside {u,v}
bool hit_modular(const Digraph& D) {
    int n = D.n;
    for (int u = 0; u < n; ++u)
        for (int v = u+1; v < n; ++v) {
            uint32_t mask = ~((1u<<u)|(1u<<v));
            if ((D.out[u] & mask) == (D.out[v] & mask) && (D.in[u] & mask) == (D.in[v] & mask))
                return true;
        }
    return false;
}

Digraph gen_ori_sc_dmax(int n, int dmax, bool bound_in, mt19937& rng) {
    while (true) {
        Digraph D(n);
        vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < n; ++i) D.add(perm[i], perm[(i+1)%n]);
        double p = (dmax == 2) ? 0.55 : 0.45;
        for (int u = 0; u < n; ++u) {
            int extra = dmax - 1;
            for (int e = 0; e < extra; ++e) {
                if ((double)(rng() % 1000) / 1000.0 >= p) continue;
                vector<int> cand;
                for (int v = 0; v < n; ++v) {
                    if (v == u || (D.out[u] & (1u<<v)) || (D.out[v] & (1u<<u))) continue;
                    if (bound_in && __builtin_popcount(D.in[v]) >= dmax) continue;
                    cand.push_back(v);
                }
                if (!cand.empty()) D.add(u, cand[rng() % cand.size()]);
            }
        }
        if (is_sc(D)) return D;
    }
}

int main() {
    mt19937 rng(215002);
    cout << "=== Target 2: Escaper Anatomy & Cycle Thm 2.D+ Screen ===\n";
    for (int cfg = 0; cfg < 2; ++cfg) {
        int dmax = (cfg == 0 ? 2 : 3);
        bool bound_in = (cfg == 1);
        cout << (cfg == 0 ? "\n--- Oriented SC Delta^+ <= 2 ---\n" : "\n--- Oriented SC Delta^+- <= 3 ---\n");
        for (int n : (cfg == 0 ? vector<int>{7, 8, 9, 10, 11, 12} : vector<int>{8, 9, 10, 11, 12})) {
            int N = (cfg == 0 ? 1000 : 1000);
            int hit_l213 = 0, esc = 0, hit_cyc = 0;
            int has_d11 = 0, has_dplus1 = 0, has_dminus1 = 0, girth_ge4 = 0, has_sf_del = 0;
            int has_d11_after_cyc = 0, has_dplus1_after_cyc = 0, has_dminus1_after_cyc = 0, girth_ge4_after_cyc = 0;
            int esc_after_cyc = 0;
            int printed = 0;
            for (int t = 0; t < N; ++t) {
                Digraph D = gen_ori_sc_dmax(n, dmax, bound_in, rng);
                if (hit_modular(D) || hit_unified_hb_single(D) || hit_thm2dp_small(D)) {
                    hit_l213++;
                    continue;
                }
                esc++;
                int g = girth(D);
                int c11 = 0, cp1 = 0, cm1 = 0;
                bool sf_del = false;
                uint32_t all = (1u<<n) - 1;
                for (int v = 0; v < n; ++v) {
                    int dp = __builtin_popcount(D.out[v]);
                    int dm = __builtin_popcount(D.in[v]);
                    if (dp == 1) cp1++;
                    if (dm == 1) cm1++;
                    if (dp == 1 && dm == 1) c11++;
                    uint32_t H = all ^ (1u<<v);
                    bool sf = true;
                    for (int u = 0; u < n; ++u) if ((H & (1u<<u)) && (D.in[u] & H) == 0) { sf = false; break; }
                    if (sf) sf_del = true;
                }
                if (c11) has_d11++;
                if (cp1) has_dplus1++;
                if (cm1) has_dminus1++;
                if (g >= 4) girth_ge4++;
                if (sf_del) has_sf_del++;

                int clen = hit_cycle_thm2dp(D);
                if (clen > 0) {
                    hit_cyc++;
                } else {
                    esc_after_cyc++;
                    if (c11) has_d11_after_cyc++;
                    if (cp1) has_dplus1_after_cyc++;
                    if (cm1) has_dminus1_after_cyc++;
                    if (g >= 4) girth_ge4_after_cyc++;
                    if (n == 8 && printed < 2) {
                        printed++;
                        cout << "  [Sample esc_after_cyc n=" << n << " g=" << g << " c11=" << c11 << " cp1=" << cp1 << " cm1=" << cm1 << "] arcs=";
                        for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (D.out[u]&(1u<<v)) cout << "(" << u << "," << v << ")";
                        cout << "\n";
                    }
                }
            }
            cout << "n=" << n << ": L213_hit=" << hit_l213 << "/" << N << " (" << fixed << setprecision(1) << (100.0*hit_l213/N) << "%)"
                 << " | esc=" << esc
                 << " [d11=" << has_d11 << " d+1=" << has_dplus1 << " d-1=" << has_dminus1 << " g>=4=" << girth_ge4 << " sfDel=" << has_sf_del << "]"
                 << " | +Cycle2D+_hit=" << hit_cyc << " -> total=" << (hit_l213+hit_cyc) << "/" << N
                 << " (" << (100.0*(hit_l213+hit_cyc)/N) << "%), rem=" << esc_after_cyc
                 << " [rem d11=" << has_d11_after_cyc << " d+1=" << has_dplus1_after_cyc << " g>=4=" << girth_ge4_after_cyc << "]\n";
        }
    }
    return 0;
}
