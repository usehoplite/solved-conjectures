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

bool is_bipartite_mask(int n, u64 mask, const vector<u64>& out, const vector<u64>& inn) {
    int c[64]; fill(c, c + n, -1);
    u64 rem = mask;
    while (rem) {
        int s = __builtin_ctzll(rem); c[s] = 0;
        queue<int> q; q.push(s); rem &= ~(1ULL << s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            u64 nb = (out[u] | inn[u]) & mask;
            while (nb) {
                int v = __builtin_ctzll(nb); nb &= nb - 1;
                if (c[v] == -1) { c[v] = 1 - c[u]; rem &= ~(1ULL << v); q.push(v); }
                else if (c[v] == c[u]) return false;
            }
        }
    }
    return true;
}

bool has_out_kernel(int n, u64 mask, const vector<u64>& out, const vector<u64>& inn) {
    if (!mask) return true;
    vector<u64> r1(n, 0), adj(n, 0);
    for (int u = 0; u < n; u++) if ((mask >> u) & 1) {
        r1[u] = ((1ULL << u) | out[u]) & mask;
        adj[u] = ((1ULL << u) | out[u] | inn[u]) & mask;
    }
    function<bool(u64, u64)> dfs = [&](u64 uncov, u64 avail) -> bool {
        if (!uncov) return true;
        int best_v = -1, best_d = 1e9;
        u64 t = uncov;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            int d = __builtin_popcountll(((1ULL << v) | inn[v]) & avail);
            if (d == 0) return false;
            if (d < best_d) { best_d = d; best_v = v; if (d == 1) break; }
        }
        u64 doms = ((1ULL << best_v) | inn[best_v]) & avail;
        while (doms) {
            int u = __builtin_ctzll(doms); doms &= doms - 1;
            if (dfs(uncov & ~r1[u], avail & ~adj[u])) return true;
        }
        return false;
    };
    return dfs(mask, mask);
}

// Fixed SC oriented C_H1_anymin counterexample: ALL of A point to r!
Digraph make_sc_ch1_ce_v2(int m_extra, int k) {
    int a_sz = 3 + m_extra;
    int n = 5 + a_sz + 3 * k;
    Digraph D(n);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    D.add_arc(0, 3); D.add_arc(1, 3); D.add_arc(2, 3);
    int r = 4;
    D.add_arc(r, 3);
    int a_start = 5;
    for (int i = 0; i < 3; i++) D.add_arc(a_start + i, i);
    D.add_arc(0, a_start + 2); D.add_arc(1, a_start + 0); D.add_arc(2, a_start + 1);
    for (int j = 0; j < a_sz; j++) {
        D.add_arc(3, a_start + j);
        D.add_arc(a_start + j, r);
    }
    int l_start = a_start + a_sz;
    for (int i = 0; i < 3; i++)
        for (int t = 0; t < k; t++) {
            int lf = l_start + i * k + t;
            D.add_arc(i, lf);
            D.add_arc(lf, r);
        }
    return D;
}

// Coupled multi-hub Hd3_any attack:
// C_3 core (0->1->2->0), each i has:
//   - backward hub h_i -> i, with (i+1) -> h_i (so i->(i+1)->h_i 2-doms h_i), h_i -> b leaves
//   - AND h_0 -> h_1 -> h_2 -> h_0 (coupled cycle on hubs!)
Digraph make_coupled_hub_hd3(int b, bool add_sub_layer) {
    // Core 0,1,2; Hubs 3,4,5; Leaves: 3*b (or 3*b + 3*2 if sub_layer)
    int n = 6 + 3 * b + (add_sub_layer ? 6 : 0);
    Digraph D(n);
    for (int i = 0; i < 3; i++) {
        D.add_arc(i, (i + 1) % 3);
        D.add_arc(3 + i, 3 + (i + 1) % 3);
        D.add_arc(3 + i, i);           // h_i -> i
        D.add_arc((i + 1) % 3, 3 + i); // (i+1) -> h_i
    }
    int id = 6;
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < b; j++) D.add_arc(3 + i, id++);
    }
    if (add_sub_layer) {
        for (int i = 0; i < 3; i++) {
            int p = id++, q = id++;
            D.add_arc(i, p); D.add_arc(p, q);
        }
    }
    return D;
}

int main() {
    cout << "=== 1. SC Oriented C_H1_anymin Counterexample ===\n";
    for (int k : {5, 6}) {
        Digraph D = make_sc_ch1_ce_v2(3, k);
        auto info = enum_qks(D, 100000, 7);
        auto ball = build_balls(D, 4);
        int min_fail = 0, min_pass = 0, any_pass = 0;
        for (u64 q : info.qks) {
            int sz = __builtin_popcountll(q);
            int d1 = cluster_hall_deficit(D.n, q, 1, ball);
            if (d1 <= 0) any_pass++;
            if (sz == info.min_sz) {
                if (d1 > 0) min_fail++; else min_pass++;
            }
        }
        cout << "SC_CH1_CE_v2(m=3, k=" << k << ") n=" << D.n << " ori=" << D.is_oriented()
             << " sc=" << D.is_sc() << " min_qk=" << info.min_sz << " #qks=" << info.qks.size()
             << " min_C_H1[fail=" << min_fail << ",pass=" << min_pass << "] any_C_H1=" << any_pass << "\n";
    }

    cout << "\n=== 2. Coupled Multi-Hub Hd3_any Attack ===\n";
    for (int b : {4, 5, 6}) {
        for (bool sub : {false, true}) {
            Digraph D = make_coupled_hub_hd3(b, sub);
            auto info = enum_qks(D, 100000, b + 4);
            auto ball = build_balls(D, 4);
            vector<u64> nb3(D.n);
            for (int i = 0; i < D.n; i++) nb3[i] = ball[3][i] & ~(1ULL << i);
            int min_fail_hd3 = 0, any_pass_hd3 = 0, any_pass_ch1 = 0;
            for (u64 q : info.qks) {
                int sz = __builtin_popcountll(q);
                int m3 = max_matching(D.n, q, nb3);
                int d1 = cluster_hall_deficit(D.n, q, 1, ball);
                if (m3 == sz) any_pass_hd3++;
                if (d1 <= 0) any_pass_ch1++;
                if (sz == info.min_sz && m3 < sz) min_fail_hd3++;
            }
            cout << "CoupledHub(b=" << b << ", sub=" << sub << ") n=" << D.n
                 << " min_qk=" << info.min_sz << " #qks=" << info.qks.size()
                 << " min_Hd3_fail=" << min_fail_hd3 << " any_Hd3=" << any_pass_hd3
                 << " any_C_H1=" << any_pass_ch1 << "\n";
        }
    }

    cout << "\n=== 3. 4-Colorable & 5-Colorable Bipartite / Out-Kernel Remainder SA ===\n";
    mt19937_64 rng(20261204);
    for (auto [kcol, n] : vector<pair<int,int>>{{4, 12}, {4, 16}, {5, 16}, {5, 20}, {5, 22}}) {
        int bip_fails = 0, outk_fails = 0, min_bip_seen = 1e9, min_outk_seen = 1e9;
        int trials = (n <= 16 ? 40 : 20);
        for (int tr = 0; tr < trials; tr++) {
            Digraph D(n);
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = i % kcol;
            int p = 25 + (tr % 4) * 15; // 25%, 40%, 55%, 70%
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if (col[i] == col[j]) continue;
                    int r = rng() % 100;
                    if (r < p / 2) D.add_arc(i, j);
                    else if (r < p) D.add_arc(j, i);
                }
            auto eval_rem = [&](const Digraph& G) -> pair<int,int> {
                auto qinfo = enum_qks(G, 3000);
                if (qinfo.truncated) return {999, 999};
                u64 all = (1ULL << G.n) - 1;
                int bc = 0, oc = 0;
                for (u64 q : qinfo.qks) {
                    u64 np = q;
                    u64 t = q;
                    while (t) { int u = __builtin_ctzll(t); t &= t - 1; np |= G.out[u]; }
                    u64 rem = all & ~np;
                    if (is_bipartite_mask(G.n, rem, G.out, G.inn)) { bc++; oc++; }
                    else if (has_out_kernel(G.n, rem, G.out, G.inn)) oc++;
                }
                return {bc, oc};
            };
            auto cur = eval_rem(D);
            for (int step = 0; step < 120; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                bool had = (D.out[u] >> v) & 1;
                if (had) D.del_arc(u, v);
                else {
                    if ((D.out[v] >> u) & 1) continue; // oriented
                    D.add_arc(u, v);
                }
                auto nxt = eval_rem(D);
                if (nxt.first < 999 && (nxt.first < cur.first || (nxt.first == cur.first && nxt.second <= cur.second))) {
                    cur = nxt;
                    if (cur.first < min_bip_seen) min_bip_seen = cur.first;
                    if (cur.second < min_outk_seen) min_outk_seen = cur.second;
                    if (cur.first == 0) {
                        bip_fails++;
                        cout << "[FOUND " << kcol << "-COL BIPARTITE REM FAIL] n=" << n << " outk=" << cur.second << " masks:";
                        for (int i = 0; i < n; i++) cout << " " << D.out[i];
                        cout << "\n";
                        if (cur.second == 0) outk_fails++;
                        break;
                    }
                } else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
        }
        cout << kcol << "-col SA n=" << n << " (" << trials << " trials): bip_fails=" << bip_fails
             << " (min_bip=" << min_bip_seen << "), outk_fails=" << outk_fails
             << " (min_outk=" << min_outk_seen << ")\n";
    }
    return 0;
}
