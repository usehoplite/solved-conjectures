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
        while (o) {
            int j = __builtin_ctzll(o);
            o &= o - 1;
            r |= D.out[j];
        }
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
            int v = __builtin_ctzll(cand);
            cand &= cand - 1;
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

// Construct our exact C_H1_allmin counterexample candidate!
// B+ = C_3 (0->1->2->0), B- = C_3 (3->4->5->3) [or digon (3<->4) for smaller n!]
// A = {a0, a1, a2} (1-dom B+) U {a_3..a_{2+m}} (fed by B-)
// Each b_i in B+ has k sink leaves x_{i,1..k}.
// Every vertex of B- has arcs to ALL of A (so B- blocks a0,a1,a2 and feeds all of A)!
Digraph make_ch1_ce(bool use_digon_Bminus, int m, int k) {
    int bminus_sz = use_digon_Bminus ? 2 : 3;
    int n = 3 + bminus_sz + (3 + m) + 3 * k;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    if (use_digon_Bminus) {
        D.add_arc(3, 4); D.add_arc(4, 3);
    } else {
        D.add_arc(3, 4); D.add_arc(4, 5); D.add_arc(5, 3);
    }
    int a_start = 3 + bminus_sz;
    for (int i = 0; i < 3; i++) D.add_arc(a_start + i, i);
    for (int b = 3; b < 3 + bminus_sz; b++) {
        for (int j = 0; j < 3 + m; j++) {
            D.add_arc(b, a_start + j);
        }
    }
    int l_start = a_start + 3 + m;
    for (int i = 0; i < 3; i++) {
        for (int r = 0; r < k; r++) {
            D.add_arc(i, l_start + i * k + r);
        }
    }
    return D;
}

Digraph make_tight_seed(int n, bool allow_digon, mt19937_64& rng) {
    Digraph D(n);
    if (allow_digon) {
        int i = 0;
        while (i + 3 <= n && (n - i) % 2 == 1) {
            D.add_arc(i, i + 1); D.add_arc(i + 1, i + 2); D.add_arc(i + 2, i);
            i += 3;
        }
        while (i + 2 <= n) {
            D.add_arc(i, i + 1); D.add_arc(i + 1, i);
            i += 2;
        }
    } else {
        vector<int> lens;
        int rem = n;
        if (rem % 4 == 1) { lens.push_back(5); rem -= 5; }
        else if (rem % 4 == 3) { lens.push_back(7); rem -= 7; }
        while (rem >= 4) { lens.push_back(4); rem -= 4; }
        int id = 0;
        for (int L : lens) {
            for (int j = 0; j < L; j++) D.add_arc(id + j, id + (j + 1) % L);
            id += L;
        }
    }
    return D;
}

int main() {
    cout << "=== 1. Testing C_H1_allmin Counterexample Construction ===\n";
    for (bool digon : {true, false}) {
        for (int m : {3, 4}) {
            for (int k : {3, 4, 5, 6}) {
                Digraph D = make_ch1_ce(digon, m, k);
                if (D.n > 35) continue;
                auto info = enum_qks(D, 100000, 3 + m + 2);
                auto ball = build_balls(D, 4);
                bool ch1_allmin = true, ch1_any_small = false;
                int min_def = 1e9;
                for (u64 q : info.qks) {
                    int sz = __builtin_popcountll(q);
                    int d1 = cluster_hall_deficit(D.n, q, 1, ball);
                    if (d1 <= 0) ch1_any_small = true;
                    if (sz == info.min_sz) {
                        if (d1 > 0) ch1_allmin = false;
                        min_def = min(min_def, d1);
                    }
                }
                if (!ch1_allmin) {
                    cout << "[HIT!] C_H1_allmin REFUTED: digon=" << digon << " m=" << m << " k=" << k
                         << " n=" << D.n << " ori=" << D.is_oriented() << " sf=" << D.is_sf()
                         << " min_qk=" << info.min_sz << " #qks_checked=" << info.qks.size()
                         << " min_qk_ch1_def=" << min_def << " ch1_any_small=" << ch1_any_small << "\n";
                }
            }
        }
    }

    cout << "\n=== 2. Seeded Tight-Digraph SA for H2_allmin & Hd2_allmin (n = 7, 9, 11, 13) ===\n";
    mt19937_64 rng(99991);
    for (int n : {7, 9, 11, 13}) {
        int target_qk = n / 2;
        int tight_checked = 0, h2_fails = 0, hd2_fails = 0, ch1_fails = 0;
        for (int trial = 0; trial < 300; trial++) {
            bool allow_digon = (trial % 2 == 1);
            Digraph D = make_tight_seed(n, allow_digon, rng);
            auto info = enum_qks(D, 10000, target_qk);
            if (info.min_sz != target_qk) continue;
            int cur_max_h2_def = 0;
            for (int step = 0; step < 250; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool had = (D.out[u] >> v) & 1;
                if (had) {
                    if (__builtin_popcountll(D.inn[v]) <= 1) continue;
                    D.del_arc(u, v);
                } else {
                    if (!allow_digon && ((D.out[v] >> u) & 1)) continue;
                    D.add_arc(u, v);
                }
                auto ninfo = enum_qks(D, 5000, target_qk);
                if (ninfo.min_sz == target_qk && !ninfo.truncated) {
                    tight_checked++;
                    auto nball = build_balls(D, 2);
                    vector<u64> nb1(n), nb2(n);
                    for (int i = 0; i < n; i++) {
                        nb1[i] = nball[1][i] & ~(1ULL << i);
                        nb2[i] = nball[2][i] & ~(1ULL << i);
                    }
                    int max_d1 = 0, max_d2 = 0, max_ch1 = -100;
                    for (u64 q : ninfo.qks) {
                        if (__builtin_popcountll(q) != target_qk) continue;
                        int m1 = max_matching(n, q, nb1);
                        int m2 = max_matching(n, q, nb2);
                        max_d1 = max(max_d1, target_qk - m1);
                        max_d2 = max(max_d2, target_qk - m2);
                        max_ch1 = max(max_ch1, cluster_hall_deficit(n, q, 1, nball));
                    }
                    if (max_d1 > 0) {
                        h2_fails++;
                        if (h2_fails <= 3) {
                            cout << "[FOUND TIGHT H2_allmin FAIL] n=" << n << " ori=" << D.is_oriented()
                                 << " h2_def=" << max_d1 << " hd2_def=" << max_d2 << " masks:";
                            for (int i = 0; i < n; i++) cout << " " << D.out[i];
                            cout << "\n";
                        }
                    }
                    if (max_d2 > 0) hd2_fails++;
                    if (max_ch1 > 0) ch1_fails++;
                    if (max_d1 >= cur_max_h2_def || (rng() % 5 == 0)) {
                        cur_max_h2_def = max_d1;
                    } else {
                        if (had) D.add_arc(u, v); else D.del_arc(u, v);
                    }
                } else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
        }
        cout << "Seeded Tight SA n=" << n << " (target=" << target_qk << "): tight_checked=" << tight_checked
             << ", H2_allmin_fails=" << h2_fails << ", Hd2_allmin_fails=" << hd2_fails
             << ", C_H1_allmin_fails=" << ch1_fails << "\n";
    }
    return 0;
}
