#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn;
    Digraph(int n=0) : n(n), out(n, 0), inn(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        inn[v] &= ~(1ULL << u);
    }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (!inn[i]) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; i++) if (out[i] & inn[i]) return false;
        return true;
    }
    bool is_sc() const {
        u64 all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
        for (int dir = 0; dir < 2; dir++) {
            const auto& adj = (dir == 0 ? out : inn);
            u64 vis = 1, q = 1;
            while (q) {
                int u = __builtin_ctzll(q); q &= q - 1;
                u64 nxt = adj[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != all) return false;
        }
        return true;
    }
};

struct QKInfo {
    vector<u64> qks;
    int min_sz = 1e9;
    bool truncated = false;
};

QKInfo enum_qks_mask(int n, u64 mask, const vector<u64>& out, const vector<u64>& inn, int limit = 100000, int max_sz = -1) {
    vector<int> vs;
    for (int i = 0; i < n; i++) if ((mask >> i) & 1) vs.push_back(i);
    int m = vs.size();
    vector<u64> r2(n, 0), adj(n, 0);
    for (int u : vs) {
        u64 o = out[u] & mask;
        u64 r = (1ULL << u) | o;
        u64 t = o;
        while (t) { int j = __builtin_ctzll(t); t &= t - 1; r |= (out[j] & mask); }
        r2[u] = r;
        adj[u] = ((1ULL << u) | out[u] | inn[u]) & mask;
    }
    QKInfo info;
    function<void(int, u64, u64, u64, int)> dfs = [&](int idx, u64 cur, u64 cov, u64 avail, int sz) {
        if ((int)info.qks.size() >= limit) { info.truncated = true; return; }
        if (cov == mask) {
            info.qks.push_back(cur);
            if (sz < info.min_sz) info.min_sz = sz;
        }
        if (max_sz >= 0 && sz >= max_sz) return;
        if (idx >= m) return;
        u64 rem = avail;
        for (int k = 0; k < idx; k++) rem &= ~(1ULL << vs[k]);
        if (cov != mask) {
            u64 mc = cov, t = rem;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= r2[u]; }
            if (mc != mask) return;
        }
        if (!rem) return;
        int u = __builtin_ctzll(rem);
        int next_idx = idx;
        while (next_idx < m && vs[next_idx] <= u) next_idx++;
        dfs(next_idx, cur | (1ULL << u), cov | r2[u], avail & ~adj[u], sz + 1);
        dfs(next_idx, cur, cov, avail & ~(1ULL << u), sz);
    };
    dfs(0, 0, 0, mask, 0);
    return info;
}

vector<vector<u64>> build_balls(const Digraph& D, int max_r = 4) {
    int n = D.n;
    vector<u64> undir(n, 0);
    for (int i = 0; i < n; i++) undir[i] = D.out[i] | D.inn[i];
    vector<vector<u64>> ball(max_r + 1, vector<u64>(n, 0));
    for (int i = 0; i < n; i++) ball[0][i] = (1ULL << i);
    for (int r = 1; r <= max_r; r++) {
        for (int i = 0; i < n; i++) {
            u64 prev = ball[r - 1][i], cur = prev, t = prev;
            while (t) { int j = __builtin_ctzll(t); t &= t - 1; cur |= undir[j]; }
            ball[r][i] = cur;
        }
    }
    return ball;
}

int max_matching(int n, u64 q_mask, const vector<u64>& nb) {
    int mr[64];
    fill(mr, mr + n, -1);
    u64 all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    u64 vmq = all & ~q_mask;
    function<bool(int, u64&)> aug = [&](int u, u64& vis) -> bool {
        u64 cand = nb[u] & vmq & ~vis;
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= cand - 1;
            vis |= (1ULL << v);
            if (mr[v] == -1 || aug(mr[v], vis)) { mr[v] = u; return true; }
        }
        return false;
    };
    int m = 0;
    u64 qm = q_mask;
    while (qm) {
        int u = __builtin_ctzll(qm); qm &= qm - 1;
        u64 vis = 0;
        if (aug(u, vis)) m++;
    }
    return m;
}

int cluster_hall_deficit(int n, u64 q_mask, int k, const vector<vector<u64>>& ball) {
    u64 rem = q_mask;
    int max_def = -1000000;
    while (rem) {
        int s = __builtin_ctzll(rem);
        u64 comp = (1ULL << s), frontier = comp;
        rem &= ~comp;
        while (frontier) {
            int u = __builtin_ctzll(frontier); frontier &= frontier - 1;
            u64 nxt = ball[2 * k][u] & rem;
            comp |= nxt; frontier |= nxt; rem &= ~nxt;
        }
        u64 bk = 0, t = comp;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; bk |= ball[k][u]; }
        bk &= ~q_mask;
        int def = __builtin_popcountll(comp) - __builtin_popcountll(bk);
        if (def > max_def) max_def = def;
    }
    return max_def;
}

// Strongly connected oriented C_H1_anymin counterexample:
// Take CH1_CE(m=2, k=5) (n=24) and add a C_3 return hub (x->y->z->x) with all leaves -> x, a3,a4 -> x, and z -> 0?
// Careful: if a3, a4 -> x, then x is in N_undir(A), increasing |B_1(A)| from 4 to 5!
// So just increase m from 2 to 3 (so |A|=6, |B_1(A)|=5 < 6!) and k=6!
// Wait: leaves -> x -> y -> z -> 0, and a3, a4, a5 -> x? No, a3..a5 don't need out-arcs if we only want leaves -> x -> y -> z -> 3 (or 0), wait: to make a3..a5 reach 0, a3..a5 MUST have out-arcs!
// Put a3, a4, a5 -> x, and x -> y -> z -> 3!
// Check: A = {a0,a1,a2,a3,a4,a5} (size 6), B_1(A) = {0,1,2,3,x} (size 5 < 6!), and A 2-dominates y (via a3->x->y), wait: what about z?
// Add a3->x->y->z->3: z is NOT 2-dominated by A! So add y->z and z->0, and a0->0->z? No, then z in B_1(A) (size 6).
// Instead, just add ONE return vertex r with leaves -> r, a3..a5 -> r, and r -> 0, 1, 2 (or r -> 3)!
// Check! If r -> 3 (and a3..a5 -> r, leaves -> r):
// Every vertex reaches r -> 3 -> a0 -> 0 -> 1 -> 2 -> leaves! 100% STRONGLY CONNECTED & ORIENTED!
// Wait: is r in B_1(A)? YES, so B_1(A) = {0,1,2,3,r} (size 5), and |A| = 3 + m_extra! For m_extra = 3: |A| = 6 > 5!
// AND A 1-dominates r (via a3 -> r), so A 2-dominates EVERYTHING!
Digraph make_sc_ch1_ce(int m_extra, int k) {
    int a_sz = 3 + m_extra;
    int n = 5 + a_sz + 3 * k; // 0,1,2 (B+), 3 (B-), 4 (r), A, leaves
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    D.add_arc(0, 3); D.add_arc(1, 3); D.add_arc(2, 3);
    int r = 4;
    D.add_arc(r, 3);
    int a_start = 5;
    for (int i = 0; i < 3; i++) D.add_arc(a_start + i, i);
    D.add_arc(0, a_start + 2); D.add_arc(1, a_start + 0); D.add_arc(2, a_start + 1);
    for (int j = 0; j < a_sz; j++) D.add_arc(3, a_start + j);
    for (int j = 3; j < a_sz; j++) D.add_arc(a_start + j, r);
    int l_start = a_start + a_sz;
    for (int i = 0; i < 3; i++)
        for (int t = 0; t < k; t++) {
            int lf = l_start + i * k + t;
            D.add_arc(i, lf);
            D.add_arc(lf, r);
        }
    return D;
}

// Tight digraphs T(C4, k): chain of k copies of C4? Wait: T(K2*, k) has n = 2k+3 (one C3 + k digons? or k+1 copies with arcs)
Digraph make_tight_T_C4(int k) {
    // One C_3 (0->1->2->0) plus k copies of C_4 with arcs from C_3? No, C_4 has min_qk = 2, C_3 has 1.
    // Total n = 3 + 4*k, min_qk = 1 + 2*k = floor(n/2)!
    // Add all forward arcs from copy i to copy j (i < j)? Wait: that might reduce min_qk!
    // In Lane 55: T(C_4, k) has arcs from C_4 copies to C_3 (backward), preserving min_qk = 2k+1!
    int n = 3 + 4 * k;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    for (int c = 0; c < k; c++) {
        int b = 3 + 4 * c;
        D.add_arc(b, b+1); D.add_arc(b+1, b+2); D.add_arc(b+2, b+3); D.add_arc(b+3, b);
        // Add arc from b to 0 (makes it connected, preserves min_qk?)
        D.add_arc(b, 0);
    }
    return D;
}

// Test optimal-Q' Lemma 1 lift on 5-colorable digraphs!
u64 lemma1_is(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    u64 rem = (1ULL << n) - 1, S = 0;
    while (rem) {
        int best_v = -1; double best_m = -1e18, tot = 0;
        u64 t = rem;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            tot += w[v];
            u64 np = ((1ULL << v) | D.out[v]) & rem;
            u64 nm = (D.inn[v] & ~np) & rem;
            double wp = 0, wm = 0;
            u64 x = np; while (x) { int u = __builtin_ctzll(x); x &= x - 1; wp += w[u]; }
            x = nm; while (x) { int u = __builtin_ctzll(x); x &= x - 1; wm += w[u]; }
            if (wp - wm > best_m) { best_m = wp - wm; best_v = v; }
        }
        if (tot <= 1e-12) break;
        S |= (1ULL << best_v);
        rem &= ~((1ULL << best_v) | D.out[best_v] | D.inn[best_v]);
    }
    return S;
}

int main() {
    cout << "=== 1. Strongly Connected Oriented C_H1_anymin Counterexample ===\n";
    for (int k : {5, 6}) {
        Digraph D = make_sc_ch1_ce(3, k);
        auto info = enum_qks_mask(D.n, (1ULL << D.n) - 1, D.out, D.inn, 100000, 7);
        auto ball = build_balls(D, 4);
        int min_fail = 0, min_pass = 0;
        for (u64 q : info.qks) {
            if (__builtin_popcountll(q) == info.min_sz) {
                if (cluster_hall_deficit(D.n, q, 1, ball) > 0) min_fail++; else min_pass++;
            }
        }
        cout << "SC_CH1_CE(m=3, k=" << k << ") n=" << D.n << " ori=" << D.is_oriented()
             << " sc=" << D.is_sc() << " min_qk=" << info.min_sz
             << " min_C_H1[fail=" << min_fail << ",pass=" << min_pass << "]\n";
    }

    cout << "\n=== 2. Optimal-Q' Lemma 1 Lift on 5-Colorable Weighted Digraphs ===\n";
    mt19937_64 rng(777);
    for (int n : {7, 8, 10}) {
        int opt_l1_fails = 0, any_qk_fails = 0;
        int trials = 2000;
        for (int tr = 0; tr < trials; tr++) {
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if ((i % 5) == (j % 5)) continue;
                    int r = rng() % 100;
                    if (r < 35) D.add_arc(i, j);
                    else if (r < 70) D.add_arc(j, i);
                }
            vector<double> w(n);
            double W = 0;
            for (int i = 0; i < n; i++) { w[i] = (rng() % 20) + 1; W += w[i]; }
            u64 S = lemma1_is(D, w);
            u64 npS = S;
            for (int i = 0; i < n; i++) if ((S >> i) & 1) npS |= D.out[i];
            u64 all = (1ULL << n) - 1;
            u64 R = all & ~npS;
            auto qps = enum_qks_mask(n, R, D.out, D.inn, 5000);
            double best_wQ = -1;
            for (u64 Qp : qps.qks) {
                u64 npQp = 0;
                for (int i = 0; i < n; i++) if ((Qp >> i) & 1) npQp |= D.out[i];
                u64 Q = Qp | (S & ~npQp);
                u64 npQ = Q;
                for (int i = 0; i < n; i++) if ((Q >> i) & 1) npQ |= D.out[i];
                double wQ = 0;
                for (int i = 0; i < n; i++) if ((npQ >> i) & 1) wQ += w[i];
                best_wQ = max(best_wQ, wQ);
            }
            if (best_wQ < W / 2.0 - 1e-9) {
                opt_l1_fails++;
                if (opt_l1_fails == 1 && n == 7) {
                    cout << "[OPT-Q' L1-LIFT FAIL] n=" << n << " best_wQ=" << best_wQ << " W/2=" << W/2.0 << "\n";
                    cout << "  masks:"; for (int i = 0; i < n; i++) cout << " " << D.out[i]; cout << "\n";
                    cout << "  w:"; for (int i = 0; i < n; i++) cout << " " << (int)w[i]; cout << "\n";
                }
                // Check if SOME QK of D still gets >= W/2
                auto allq = enum_qks_mask(n, all, D.out, D.inn, 5000);
                double best_any = -1;
                for (u64 Q : allq.qks) {
                    u64 npQ = Q;
                    for (int i = 0; i < n; i++) if ((Q >> i) & 1) npQ |= D.out[i];
                    double wQ = 0;
                    for (int i = 0; i < n; i++) if ((npQ >> i) & 1) wQ += w[i];
                    best_any = max(best_any, wQ);
                }
                if (best_any < W / 2.0 - 1e-9) any_qk_fails++;
            }
        }
        cout << "5-col n=" << n << " (" << trials << " trials): opt-Q' L1-lift fails=" << opt_l1_fails
             << ", ALL-QK WLQK<1/2 fails=" << any_qk_fails << "\n";
    }

    cout << "\n=== 3. Check 3-Colorable & 4-Colorable Two Disjoint QKs ===\n";
    for (int kcol : {3, 4, 5}) {
        int n = 10, no_disj = 0;
        for (int tr = 0; tr < 2000; tr++) {
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if ((i % kcol) == (j % kcol)) continue;
                    int r = rng() % 100;
                    if (r < 35) D.add_arc(i, j);
                    else if (r < 70) D.add_arc(j, i);
                }
            if (!D.is_sf()) continue;
            auto info = enum_qks_mask(n, (1ULL << n) - 1, D.out, D.inn, 10000);
            bool has_disj = false;
            for (size_t i = 0; i < info.qks.size() && !has_disj; i++)
                for (size_t j = i + 1; j < info.qks.size(); j++)
                    if ((info.qks[i] & info.qks[j]) == 0) { has_disj = true; break; }
            if (!has_disj) no_disj++;
        }
        cout << kcol << "-col sf n=" << n << ": no_disjoint_QK_pair=" << no_disj << "\n";
    }
    return 0;
}
