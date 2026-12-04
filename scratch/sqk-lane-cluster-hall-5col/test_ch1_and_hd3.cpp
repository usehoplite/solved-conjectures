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
};

struct QKInfo {
    vector<u64> qks;
    int min_sz = 1e9;
    bool truncated = false;
};

QKInfo enum_qks(const Digraph& D, int limit = 200000, int max_sz = -1) {
    int n = D.n;
    vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; i++) {
        u64 r = (1ULL << i) | D.out[i];
        u64 o = D.out[i];
        while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
        adj[i] = (1ULL << i) | D.out[i] | D.inn[i];
    }
    u64 all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    QKInfo info;
    function<void(int, u64, u64, u64, int)> dfs = [&](int v, u64 cur, u64 cov, u64 avail, int sz) {
        if ((int)info.qks.size() >= limit) { info.truncated = true; return; }
        if (cov == all) {
            info.qks.push_back(cur);
            if (sz < info.min_sz) info.min_sz = sz;
        }
        if (max_sz >= 0 && sz >= max_sz) return;
        if (v >= n) return;
        u64 rem = avail & (~((1ULL << v) - 1));
        if (cov != all) {
            u64 mc = cov, t = rem;
            while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= r2[u]; }
            if (mc != all) return;
        }
        if (!rem) return;
        int u = __builtin_ctzll(rem);
        dfs(u + 1, cur | (1ULL << u), cov | r2[u], avail & ~adj[u], sz + 1);
        dfs(u + 1, cur, cov, avail & ~(1ULL << u), sz);
    };
    dfs(0, 0, 0, all, 0);
    return info;
}

vector<vector<u64>> build_balls(const Digraph& D, int max_r = 6) {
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

// Fixed C_H1_allmin counterexample:
// B+ = {0,1,2} (C_3: 0->1->2->0), B- = {3} (single vertex! fed by 0->3, so a0->0->3 2-doms 3!)
// Wait: if B- = {3} (size 1!), then |B| = 4!
// A = {a0, a1, a2, a3, a4} (size 5 > 4 = |B|!):
// a0->0, a1->1, a2->2; 3->a0,a1,a2,a3,a4; 0->3 (or 0->3, 1->3, 2->3)!
// Each i in {0,1,2} has k sink leaves x_{i,1..k}.
// Wait: if 0->3, then {0, x_{2,1..k}} has size 1+k (since 0 2-doms a3,a4 via 0->3->a3,a4)!
// So pick k = 5 (then 1+k = 6 > 5 = |A|)!
// Wait: what about {1, x_{0,1..k}, a3, a4}? If 1->3 NOT present, size = 3+k. If 1->3 present, size = 1+k = 6 > 5!
// Total vertices: 3 + 1 + 5 + 3*5 = 24!
// Even smaller: can we use k = 4 (Wait: 1+k = 5 = |A|, ties with A! So k = 5 gives STRICT min QK = A of size 5, n = 24)!
// Wait: what if B+ = {0,1,2} (C_3), B- = {3}, |A| = 5, k = 4? Then BOTH A (size 5, FAILS C_H1!) and {0, x_{2,1..4}} (size 5, PASSES C_H1) are min QKs -> STILL refutes C_H1_allmin at n = 21!
Digraph make_ch1_ce_v2(int m_extra, int k) {
    // B+ = {0,1,2}, B- = {3}, A = {4 .. 4+2+m_extra}, leaves = 3*k
    int a_sz = 3 + m_extra;
    int n = 4 + a_sz + 3 * k;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    // 0->3, 1->3, 2->3 so B- is 2-dominated by a0,a1,a2 (in fact any of them)
    D.add_arc(0, 3); D.add_arc(1, 3); D.add_arc(2, 3);
    int a_start = 4;
    for (int i = 0; i < 3; i++) D.add_arc(a_start + i, i);
    D.add_arc(0, a_start + 2); D.add_arc(1, a_start + 0); D.add_arc(2, a_start + 1);
    for (int j = 0; j < a_sz; j++) D.add_arc(3, a_start + j);
    int l_start = a_start + a_sz;
    for (int i = 0; i < 3; i++)
        for (int r = 0; r < k; r++)
            D.add_arc(i, l_start + i * k + r);
    return D;
}

Digraph make_ch1_any_candidate(int m_extra, int k) {
    int a_sz = 3 + m_extra;
    int n = 7 + a_sz + 3 * k;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    D.add_arc(0, 3); D.add_arc(1, 3); D.add_arc(2, 3);
    for (int i = 0; i < 3; i++) {
        D.add_arc(i, 4 + i);
        D.add_arc(4 + (i + 2) % 3, i);
        D.add_arc((i + 1) % 3, 4 + (i + 2) % 3);
    }
    int a_start = 7;
    for (int i = 0; i < 3; i++) D.add_arc(a_start + i, i);
    D.add_arc(0, a_start + 2); D.add_arc(1, a_start + 0); D.add_arc(2, a_start + 1);
    for (int j = 0; j < a_sz; j++) D.add_arc(3, a_start + j);
    int l_start = a_start + a_sz;
    for (int i = 0; i < 3; i++)
        for (int r = 0; r < k; r++)
            D.add_arc(4 + i, l_start + i * k + r);
    return D;
}

// Exact Petal_Hd3(a, b) from Lane 54!
// Core: C_3 (0->1->2->0), or hub q with b-leaf backward hub h->q and a children u_1..u_a -> leaves!
Digraph make_petal_hd3(int a, int b) {
    // Core: q=0, h=1, c=2 with h->q, q->u_1..u_a, u_j -> {w_{j,1}, w_{j,2}}, u_1->h (or q->c->h)
    // Let's test: C_3 = (0->1->2->0), 0 has a children u_j -> {w_{j,1}, w_{j,2}},
    // and h -> 0, 2 -> h, h -> {l_1..l_b}.
    //Wait: if 0 in Q: 0 1-doms 1, u_j; 0 2-doms 2, w_{j,r}; 0 does NOT 2-dom h or l_i!
    // Wait: if 2->h, then 0->1->2 doesn't 2-dom h, so h IS NOT 2-dom by 0, and h->0 blocks h, so ALL b leaves of h must be in Q!
    // Wait: is h 2-dom by {0, l_1..l_b}? NO! h needs to be 2-dom by Q! So add 1 -> h (0->1->h 2-doms h, does NOT 2-dom l_i)!
    int n = 4 + 3 * a + b;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    int h = 3;
    D.add_arc(1, h); D.add_arc(h, 0);
    int id = 4;
    for (int j = 0; j < a; j++) {
        int u = id++;
        D.add_arc(0, u);
        D.add_arc(u, id++);
        D.add_arc(u, id++);
    }
    for (int i = 0; i < b; i++) D.add_arc(h, id++);
    return D;
}

int main() {
    cout << "=== 1. Testing Fixed C_H1_allmin Counterexample ===\n";
    for (int m_extra : {2}) {
        for (int k : {3, 4, 5}) {
            Digraph D = make_ch1_ce_v2(m_extra, k);
            auto info = enum_qks(D, 100000, -1);
            auto ball = build_balls(D, 6);
            vector<u64> nb3(D.n);
            for (int i = 0; i < D.n; i++) nb3[i] = ball[3][i] & ~(1ULL << i);
            int min_fail_ch1 = 0, min_pass_ch1 = 0, any_pass_ch1 = 0;
            int min_fail_hd3 = 0, any_pass_hd3 = 0;
            for (u64 q : info.qks) {
                int sz = __builtin_popcountll(q);
                int d1 = cluster_hall_deficit(D.n, q, 1, ball);
                int m3 = max_matching(D.n, q, nb3);
                if (d1 <= 0) any_pass_ch1++;
                if (m3 == sz) any_pass_hd3++;
                if (sz == info.min_sz) {
                    if (d1 > 0) min_fail_ch1++; else min_pass_ch1++;
                    if (m3 < sz) min_fail_hd3++;
                }
            }
            cout << "CH1_CE(m=" << m_extra << ", k=" << k << ") n=" << D.n
                 << " ori=" << D.is_oriented() << " sf=" << D.is_sf()
                 << " min_qk=" << info.min_sz << " #qks=" << info.qks.size()
                 << " min_C_H1[fail=" << min_fail_ch1 << ",pass=" << min_pass_ch1 << "]"
                 << " any_C_H1=" << any_pass_ch1
                 << " min_Hd3_fail=" << min_fail_hd3 << " any_Hd3=" << any_pass_hd3 << "\n";
        }
    }

    cout << "\n=== 1b. Testing C_H1_any Candidate ===\n";
    for (int k : {3, 4, 5}) {
        Digraph D = make_ch1_any_candidate(2, k);
        auto info = enum_qks(D, 50000, 10);
        auto ball = build_balls(D, 6);
        int min_fail_ch1 = 0, min_pass_ch1 = 0, any_pass_ch1 = 0;
        for (u64 q : info.qks) {
            int sz = __builtin_popcountll(q);
            int d1 = cluster_hall_deficit(D.n, q, 1, ball);
            if (d1 <= 0) any_pass_ch1++;
            if (sz == info.min_sz) {
                if (d1 > 0) min_fail_ch1++; else min_pass_ch1++;
            }
        }
        cout << "CH1_any_cand(m=2, k=" << k << ") n=" << D.n
             << " ori=" << D.is_oriented() << " sf=" << D.is_sf()
             << " min_qk=" << info.min_sz << " #qks=" << info.qks.size()
             << " min_C_H1[fail=" << min_fail_ch1 << ",pass=" << min_pass_ch1 << "]"
             << " any_C_H1=" << any_pass_ch1 << "\n";
    }

    cout << "\n=== 2. Testing Petal_Hd3(a, b) ===\n";
    for (auto [a, b] : vector<pair<int,int>>{{3, 6}, {4, 7}, {4, 8}}) {
        Digraph D = make_petal_hd3(a, b);
        auto info = enum_qks(D, 100000, b + 3);
        auto ball = build_balls(D, 6);
        vector<u64> nb3(D.n);
        for (int i = 0; i < D.n; i++) nb3[i] = ball[3][i] & ~(1ULL << i);
        int min_fail_hd3 = 0, min_pass_hd3 = 0, any_pass_hd3 = 0;
        int min_fail_ch1 = 0, min_pass_ch1 = 0;
        for (u64 q : info.qks) {
            int sz = __builtin_popcountll(q);
            int m3 = max_matching(D.n, q, nb3);
            int d1 = cluster_hall_deficit(D.n, q, 1, ball);
            if (m3 == sz) any_pass_hd3++;
            if (sz == info.min_sz) {
                if (m3 < sz) min_fail_hd3++; else min_pass_hd3++;
                if (d1 > 0) min_fail_ch1++; else min_pass_ch1++;
            }
        }
        cout << "Petal_Hd3(" << a << "," << b << ") n=" << D.n
             << " min_qk=" << info.min_sz << " #qks=" << info.qks.size()
             << " min_Hd3[fail=" << min_fail_hd3 << ",pass=" << min_pass_hd3 << "]"
             << " any_Hd3=" << any_pass_hd3
             << " min_C_H1[fail=" << min_fail_ch1 << ",pass=" << min_pass_ch1 << "]\n";
    }
    return 0;
}
