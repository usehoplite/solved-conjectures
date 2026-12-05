#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; i++) if (out[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        if (n == 0) return true;
        u64 vis = 1; queue<int> q; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            u64 nxt = out[u] & ~vis;
            while (nxt) { int v = __builtin_ctzll(nxt); nxt &= nxt - 1; vis |= (1ULL << v); q.push(v); }
        }
        if (__builtin_popcountll(vis) != n) return false;
        vis = 1; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            u64 nxt = in[u] & ~vis;
            while (nxt) { int v = __builtin_ctzll(nxt); nxt &= nxt - 1; vis |= (1ULL << v); q.push(v); }
        }
        return __builtin_popcountll(vis) == n;
    }
};

vector<u64> all_qks(const Digraph& D) {
    int n = D.n;
    u64 all = (1ULL << n) - 1;
    vector<u64> qks;
    function<void(int, u64, u64)> dfs = [&](int idx, u64 cur, u64 blocked) {
        if (idx == n) {
            u64 n1 = cur, tmp = cur;
            while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; n1 |= D.out[v]; }
            u64 n2 = n1; tmp = n1 & ~cur;
            while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; n2 |= D.out[v]; }
            if (n2 == all) qks.push_back(cur);
            return;
        }
        dfs(idx + 1, cur, blocked);
        if (!((blocked >> idx) & 1))
            dfs(idx + 1, cur | (1ULL << idx), blocked | D.out[idx] | D.in[idx] | (1ULL << idx));
    };
    dfs(0, 0, 0);
    return qks;
}

int count_d2_pairs(const vector<u64>& qks) {
    int m = qks.size(), cnt = 0;
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            if ((qks[i] & qks[j]) == 0) cnt++;
    return cnt;
}

bool has_out_kernel(const Digraph& D, u64 mask) {
    if (mask == 0) return true;
    vector<int> vs;
    for (u64 m = mask; m; m &= m - 1) vs.push_back(__builtin_ctzll(m));
    int k = vs.size();
    function<bool(int, u64, u64, u64)> dfs = [&](int idx, u64 cur, u64 blocked, u64 cov) -> bool {
        if (cov == mask) return true;
        if (idx == k) return false;
        int v = vs[idx];
        if (!((blocked >> v) & 1))
            if (dfs(idx + 1, cur | (1ULL << v), blocked | D.out[v] | D.in[v] | (1ULL << v), cov | (1ULL << v) | (D.out[v] & mask)))
                return true;
        return dfs(idx + 1, cur, blocked, cov);
    };
    return dfs(0, 0, 0, 0);
}

bool is_okp(const Digraph& D, u64 mask) {
    for (u64 sub = mask; sub; sub = (sub - 1) & mask) {
        if (__builtin_popcountll(sub) < 3) continue;
        bool sf = true;
        for (u64 m = sub; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            if ((D.in[v] & sub) == 0) { sf = false; break; }
        }
        if (!sf) continue;
        if (!has_out_kernel(D, sub)) return false;
    }
    return true;
}

bool is_two_kp(const Digraph& D, u64 mask) {
    int k = __builtin_popcountll(mask);
    if (k <= 6) return true;
    vector<int> vs;
    for (u64 m = mask; m; m &= m - 1) vs.push_back(__builtin_ctzll(m));
    int half = 1 << (k - 1);
    for (int s = 0; s < half; s++) {
        u64 U = 0;
        for (int i = 0; i < k - 1; i++) if ((s >> i) & 1) U |= (1ULL << vs[i]);
        if (is_okp(D, U) && is_okp(D, mask ^ U)) return true;
    }
    return false;
}

bool covered_by_thm2A(const Digraph& D) {
    int n = D.n;
    u64 all = (1ULL << n) - 1;
    for (u64 I = 0; I < (1ULL << n); I++) {
        u64 H = all ^ I;
        if (H == 0) continue;
        bool ok = true;
        for (int v = 0; v < n; v++) if ((D.in[v] & H) == 0) { ok = false; break; }
        if (!ok) continue;
        if (!is_okp(D, I)) continue;
        if (is_two_kp(D, H)) return true;
    }
    return false;
}

int main() {
    mt19937_64 rng(20261205);

    // Test 1: Check ALL n=8 SF digraphs that contain P7 + 1 vertex (arbitrary arcs to/from vertex 7)
    // and random sparse/dense n=8, 9 SF digraphs for Thm 2.A coverage
    {
        int fail8 = 0, tested8 = 0;
        for (int t = 0; t < 2000; t++) {
            Digraph D(8);
            int p = 15 + (rng() % 70);
            for (int u = 0; u < 8; u++)
                for (int v = 0; v < 8; v++)
                    if (u != v && (int)(rng() % 100) < p) D.add_arc(u, v);
            if (!D.is_sf()) continue;
            tested8++;
            if (!covered_by_thm2A(D)) {
                fail8++;
                cout << "FOUND n=8 SF NOT COVERED BY THM 2.A!\n";
            }
        }
        cout << "Random n=8 SF digraphs: tested=" << tested8 << " not_Thm2A=" << fail8 << "\n";
    }

    // Check P7 + 2 vertices (n=9) and P7 + 3 vertices (n=10) with sinks
    {
        int fail9 = 0, tested9 = 0;
        for (int t = 0; t < 500; t++) {
            Digraph D(9);
            for (int i = 0; i < 7; i++)
                for (int d : {1, 2, 4}) D.add_arc(i, (i + d) % 7);
            // Give vertices 7, 8 random in/out arcs (at least 1 in-arc)
            for (int v : {7, 8}) {
                int src = rng() % 7;
                D.add_arc(src, v);
                for (int u = 0; u < 9; u++) {
                    if (u == v) continue;
                    if (rng() % 4 == 0) D.add_arc(u, v);
                    if (rng() % 4 == 0) D.add_arc(v, u);
                }
            }
            if (!D.is_sf()) continue;
            tested9++;
            if (!covered_by_thm2A(D)) fail9++;
        }
        cout << "P7 + 2 vertices (n=9): tested=" << tested9 << " not_Thm2A=" << fail9 << "\n";
    }

    // Test 2: Can we construct a sink-free / SC D2 counterexample?
    // Idea A: Take D14_sink, add a vertex 14? Or add a directed 7-cycle or C2's on {7..13} so {7..13} has no big IS,
    // OR connect each sink i+7 to some vertex in P7 so D is SC, AND run SA minimizing count_d2_pairs!
    {
        // Start from P7 + 7 vertices with i -> i+7, and each i+7 -> (i+k)%7 for some k, plus optional arcs among {7..13}
        // Run SA on n=14, 15, 16 sink-free oriented & general digraphs minimizing count_d2_pairs
        int best_d2_sc = 1e9, best_d2_sf = 1e9;
        for (int n : {10, 12, 14}) {
            for (int restart = 0; restart < 20; restart++) {
                Digraph D(n);
                if (n == 14 && restart < 10) {
                    for (int i = 0; i < 7; i++)
                        for (int d : {1, 2, 4}) D.add_arc(i, (i + d) % 7);
                    for (int i = 0; i < 7; i++) {
                        D.add_arc(i, i + 7);
                        D.add_arc(i + 7, (i + 3) % 7);
                    }
                } else {
                    for (int u = 0; u < n; u++)
                        for (int v = u + 1; v < n; v++) {
                            int r = rng() % 3;
                            if (r == 0) D.add_arc(u, v);
                            else if (r == 1) D.add_arc(v, u);
                        }
                    for (int u = 0; u < n; u++) {
                        if (D.in[u] == 0) D.add_arc((u + 1) % n, u);
                        if (D.out[u] == 0) D.add_arc(u, (u + 2) % n);
                    }
                }
                auto qks = all_qks(D);
                int cur = count_d2_pairs(qks);
                for (int step = 0; step < 300; step++) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool had = D.has_arc(u, v);
                    if (had) D.rem_arc(u, v); else D.add_arc(u, v);
                    if (!D.is_sf() || !D.is_sink_free()) {
                        if (had) D.add_arc(u, v); else D.rem_arc(u, v);
                        continue;
                    }
                    auto nqks = all_qks(D);
                    int nxt = count_d2_pairs(nqks);
                    if (nxt <= cur || (rng() % 100 < 5 && nxt <= cur + 5)) {
                        cur = nxt;
                        if (cur < best_d2_sf) {
                            best_d2_sf = cur;
                            if (cur == 0) {
                                cout << "FOUND SINK-FREE D2 COUNTEREXAMPLE! n=" << n << " sc=" << D.is_sc() << " qks=" << nqks.size() << "\n";
                                for (int i = 0; i < n; i++) {
                                    cout << i << ":";
                                    for (int j = 0; j < n; j++) if (D.has_arc(i, j)) cout << " " << j;
                                    cout << "\n";
                                }
                                goto done_sa;
                            }
                        }
                        if (D.is_sc() && cur < best_d2_sc) best_d2_sc = cur;
                    } else {
                        if (had) D.add_arc(u, v); else D.rem_arc(u, v);
                    }
                }
            }
        }
        done_sa:;
        cout << "SA sink-free D2 search best: sink_free=" << best_d2_sf << " sc=" << best_d2_sc << "\n";
    }

    // Test 3: Check specific gadget: P7 + 7 sinks, then add a single C2 (or C3) fed by ALL 7 sinks?
    // Wait: if every sink i+7 has an arc to a new C2 = {14, 15} (14 <-> 15), then:
    // D is SINK-FREE (every i+7 -> 14, and 14 <-> 15)!
    // Let's check D2 on P7 + 7 intermediate vertices + C2 (n=16)!
    {
        Digraph D(16);
        for (int i = 0; i < 7; i++)
            for (int d : {1, 2, 4}) D.add_arc(i, (i + d) % 7);
        for (int i = 0; i < 7; i++) {
            D.add_arc(i, i + 7);
            D.add_arc(i + 7, 14);
            D.add_arc(i + 7, 15);
        }
        D.add_arc(14, 15);
        D.add_arc(15, 14);
        auto qks = all_qks(D);
        cout << "P7 + 7 + C2 (n=16, sink-free): sf=" << D.is_sf() << " sink_free=" << D.is_sink_free()
             << " sc=" << D.is_sc() << " qks=" << qks.size() << " d2_pairs=" << count_d2_pairs(qks) << "\n";
    }
    // Same with oriented C3 = {14, 15, 16} (n=17), or single arc i+7 -> 14 only!
    {
        Digraph D(16);
        for (int i = 0; i < 7; i++)
            for (int d : {1, 2, 4}) D.add_arc(i, (i + d) % 7);
        for (int i = 0; i < 7; i++) {
            D.add_arc(i, i + 7);
            D.add_arc(i + 7, 14);
        }
        D.add_arc(14, 15);
        D.add_arc(15, 14);
        auto qks = all_qks(D);
        cout << "P7 + 7 -> 14 <-> 15 (n=16, sink-free): sf=" << D.is_sf() << " sink_free=" << D.is_sink_free()
             << " sc=" << D.is_sc() << " qks=" << qks.size() << " d2_pairs=" << count_d2_pairs(qks) << "\n";
    }
    // Now make it STRONGLY CONNECTED by adding 15 -> 0..6? No, 15 -> 0!
    {
        Digraph D(16);
        for (int i = 0; i < 7; i++)
            for (int d : {1, 2, 4}) D.add_arc(i, (i + d) % 7);
        for (int i = 0; i < 7; i++) {
            D.add_arc(i, i + 7);
            D.add_arc(i + 7, 14);
        }
        D.add_arc(14, 15);
        D.add_arc(15, 14);
        D.add_arc(15, 0);
        auto qks = all_qks(D);
        cout << "P7 + 7 -> 14 <-> 15 -> 0 (n=16, SC): sf=" << D.is_sf() << " sink_free=" << D.is_sink_free()
             << " sc=" << D.is_sc() << " qks=" << qks.size() << " d2_pairs=" << count_d2_pairs(qks) << "\n";
    }
    return 0;
}
