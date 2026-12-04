#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in, undir;
    Digraph(int n_=0) : n(n_), out(n_, 0), in(n_, 0), undir(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
        undir[u] |= (1ULL << v);
        undir[v] |= (1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

void enum_all_qks(const Digraph& D, vector<uint64_t>& qks, int limit = 20000) {
    qks.clear();
    uint64_t full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1));
    vector<uint64_t> n2in(D.n, 0);
    for (int v = 0; v < D.n; ++v) {
        uint64_t s = (1ULL << v) | D.in[v];
        uint64_t t = D.in[v];
        while (t) { int w = __builtin_ctzll(t); t &= t - 1; s |= D.in[w]; }
        n2in[v] = s;
    }
    function<void(uint64_t, uint64_t, uint64_t)> dfs = [&](uint64_t cur, uint64_t avail, uint64_t dom2) {
        if ((int)qks.size() >= limit) return;
        if (dom2 == full) qks.push_back(cur);
        if (avail == 0) return;
        uint64_t undom = full ^ dom2;
        if (undom) {
            int best_v = -1, best_deg = 100;
            uint64_t t = undom;
            while (t) {
                int v = __builtin_ctzll(t);
                t &= t - 1;
                uint64_t cands = n2in[v] & avail;
                int c = __builtin_popcountll(cands);
                if (c == 0) return;
                if (c < best_deg) { best_deg = c; best_v = v; }
            }
            uint64_t cands = n2in[best_v] & avail;
            uint64_t cur_avail = avail;
            while (cands) {
                int u = __builtin_ctzll(cands);
                cands &= cands - 1;
                cur_avail &= ~(1ULL << u);
                uint64_t next_avail = cur_avail & ~(D.out[u] | D.in[u]);
                uint64_t d2 = dom2 | (1ULL << u) | D.out[u];
                uint64_t o = D.out[u];
                while (o) { int w = __builtin_ctzll(o); o &= o - 1; d2 |= D.out[w]; }
                dfs(cur | (1ULL << u), next_avail, d2);
            }
        } else {
            int u = __builtin_ctzll(avail);
            uint64_t rest = avail & ~(1ULL << u);
            dfs(cur | (1ULL << u), rest & ~(D.out[u] | D.in[u]), dom2);
            dfs(cur, rest, dom2);
        }
    };
    dfs(0, full, 0);
}

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size()-1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q;
        level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto& e : g[u]) if (e.cap > 0 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push(e.to); }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int& cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto& e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                long long tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) { e.cap -= tr; g[e.to][e.rev].cap += tr; return tr; }
            }
        }
        return 0;
    }
    long long max_flow(int s, int t) {
        long long flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (long long pushed = dfs(s, t, 1e18)) flow += pushed;
        }
        return flow;
    }
};

long long hplus_deficiency(const Digraph& H, uint64_t qh, const vector<long long>& m) {
    uint64_t d1 = qh, t = qh;
    while (t) { int u = __builtin_ctzll(t); t &= t - 1; d1 |= H.out[u]; }
    int n = H.n, S = n, T = n + 1;
    Dinic dinic(n + 2);
    long long need = 0;
    for (int u = 0; u < n; ++u) {
        if (!((d1 >> u) & 1)) {
            if (m[u] > 0) {
                dinic.add_edge(S, u, m[u]);
                need += m[u];
                uint64_t nb = H.undir[u] & d1;
                while (nb) { int v = __builtin_ctzll(nb); nb &= nb - 1; if (m[v] > 0) dinic.add_edge(u, v, 1e15); }
            }
        } else if (m[u] > 0) {
            dinic.add_edge(u, T, m[u]);
        }
    }
    return need == 0 ? 0 : need - dinic.max_flow(S, T);
}

vector<uint64_t> compute_dist_k(const Digraph& D, int max_d) {
    int n = D.n;
    vector<uint64_t> cur(n), nxt(n);
    for (int u = 0; u < n; ++u) cur[u] = (1ULL << u);
    for (int step = 0; step < max_d; ++step) {
        for (int u = 0; u < n; ++u) {
            uint64_t s = cur[u], t = cur[u];
            while (t) { int w = __builtin_ctzll(t); t &= t - 1; s |= D.undir[w]; }
            nxt[u] = s;
        }
        cur = nxt;
    }
    return cur;
}

bool check_matching(int n, uint64_t Q, const vector<uint64_t>& adj) {
    vector<int> qv;
    uint64_t t = Q;
    while (t) { qv.push_back(__builtin_ctzll(t)); t &= t - 1; }
    uint64_t VmQ = ((n == 64 ? ~0ULL : ((1ULL << n) - 1))) ^ Q;
    int k = qv.size();
    if (k > __builtin_popcountll(VmQ)) return false;
    vector<int> matchR(n, -1);
    for (int i = 0; i < k; ++i) {
        uint64_t vis = 0;
        function<bool(int)> dfs = [&](int u_idx) -> bool {
            uint64_t cands = adj[qv[u_idx]] & VmQ & ~vis;
            while (cands) {
                int v = __builtin_ctzll(cands);
                cands &= cands - 1;
                vis |= (1ULL << v);
                if (matchR[v] == -1 || dfs(matchR[v])) { matchR[v] = u_idx; return true; }
            }
            return false;
        };
        if (!dfs(i)) return false;
    }
    return true;
}

bool is_local_in_king_covered(const Digraph& D) {
    uint64_t kings = 0;
    for (int u = 0; u < D.n; ++u) {
        uint64_t d2 = (1ULL << u) | D.out[u];
        uint64_t o = D.out[u];
        while (o) { int w = __builtin_ctzll(o); o &= o - 1; d2 |= D.out[w]; }
        if ((D.in[u] & ~d2) == 0) kings |= (1ULL << u);
    }
    for (int v = 0; v < D.n; ++v) if ((D.in[v] & kings) == 0) return false;
    return true;
}

int main() {
    mt19937_64 rng(202612041);

    cout << "=== 1. Structured Non-OKP Circulants (n=7,9,11,13) Weighted-Hall-WLQK ===\n";
    int circ_tested = 0, circ_ce = 0;
    for (int n : {7, 9, 11, 13}) {
        int half = (n - 1) / 2;
        int max_mask = (1 << half);
        // Sample circulant orientations (all for n<=11, 200 random for n=13)
        for (int mask = 1; mask < max_mask; ++mask) {
            if (n == 13 && (rng() % 3 != 0)) continue;
            Digraph H(n);
            for (int d = 1; d <= half; ++d) {
                if ((mask >> (d - 1)) & 1) {
                    for (int i = 0; i < n; ++i) H.add_arc(i, (i + d) % n);
                }
            }
            if (!H.is_source_free()) continue;
            vector<uint64_t> qks;
            enum_all_qks(H, qks, 5000);
            if (qks.empty() || qks.size() >= 5000) continue;
            circ_tested++;
            // Test 25 random weight vectors per circulant
            for (int wt = 0; wt < 25; ++wt) {
                vector<long long> m(n);
                for (int i = 0; i < n; ++i) m[i] = (wt == 0) ? 1 : (rng() % 4 == 0 ? 0 : 1 + rng() % 20);
                bool any_pass = false;
                for (uint64_t q : qks) if (hplus_deficiency(H, q, m) == 0) { any_pass = true; break; }
                if (!any_pass) {
                    circ_ce++;
                    cout << "  !!! CIRCULANT CE n=" << n << " mask=" << mask << " !!!\n";
                    break;
                }
            }
        }
    }
    cout << "  Circulants tested: " << circ_tested << " (x25 weights), CEs: " << circ_ce << "\n";

    cout << "\n=== 2. Unblocked / Local-In-King-Covered Digraphs: Strict Even-Order SQK & Hd3_any ===\n";
    int unb_even_tested = 0, unb_even_ce = 0, unb_hd3_ce = 0;
    for (int tr = 0; tr < 4000; ++tr) {
        int n = 4 + 2 * (rng() % 6); // even n in {4,6,8,10,12,14}
        Digraph D(n);
        // Build unblocked/local-in-king-covered digraph via C3s + digons + transitive/random arcs
        int i = 0;
        while (i < n) {
            if (i + 3 <= n && (n - i != 4) && (rng() % 2 == 0)) {
                D.add_arc(i, i+1); D.add_arc(i+1, i+2); D.add_arc(i+2, i);
                i += 3;
            } else if (i + 2 <= n) {
                D.add_arc(i, i+1); D.add_arc(i+1, i);
                i += 2;
            } else {
                D.add_arc(0, i); D.add_arc(i, 0);
                i++;
            }
        }
        // Add random arcs while preserving local-in-king-covered
        int extra = 1 + (rng() % (2 * n));
        for (int e = 0; e < extra; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.has_arc(u, v)) continue;
            Digraph D2 = D;
            D2.add_arc(u, v);
            if (is_local_in_king_covered(D2)) D = D2;
        }
        // Check if D is k*C2
        bool is_kC2 = true;
        for (int u = 0; u < n; ++u) if (__builtin_popcountll(D.out[u]) != 1 || __builtin_popcountll(D.in[u]) != 1) { is_kC2 = false; break; }
        if (is_kC2) continue;
        vector<uint64_t> qks;
        enum_all_qks(D, qks, 10000);
        if (qks.empty() || qks.size() >= 10000) continue;
        unb_even_tested++;
        int min_q = 1e9;
        for (uint64_t q : qks) min_q = min(min_q, __builtin_popcountll(q));
        if (min_q > n / 2 - 1) { unb_even_ce++; cout << "  !!! UNBLOCKED STRICT EVEN CE n=" << n << " min_q=" << min_q << " !!!\n"; }
        auto d3 = compute_dist_k(D, 3);
        bool ok3 = false;
        for (uint64_t q : qks) if (check_matching(n, q, d3)) { ok3 = true; break; }
        if (!ok3) { unb_hd3_ce++; cout << "  !!! UNBLOCKED Hd3_any CE n=" << n << " !!!\n"; }
    }
    cout << "  Local-in-king-covered even non-kC2 tested: " << unb_even_tested
         << ", Strict-Even CEs: " << unb_even_ce << ", Hd3_any CEs: " << unb_hd3_ce << "\n";

    cout << "\n=== 3. Tight-Digraph H2_allmin & Hd2_allmin Check (odd n=7..15) ===\n";
    // H2(D, Q): directed <=2 out-reach matching from Q into V\Q (i.e. q matched to v in N^+[q] U N^{++}[q])
    int tight_found = 0, tight_h2_fail = 0, tight_hd2_fail = 0;
    for (int tr = 0; tr < 8000; ++tr) {
        int n = 7 + 2 * (rng() % 4); // odd n in {7,9,11,13}
        Digraph D(n);
        // Seed near tight: k copies of C2 (digon) + 1 vertex, or k copies of C3/C4
        int k = (n - 1) / 2;
        if (tr % 2 == 0) {
            for (int i = 0; i < k; ++i) {
                D.add_arc(2*i, 2*i+1); D.add_arc(2*i+1, 2*i);
                D.add_arc(2*i, n-1);
            }
        } else {
            for (int i = 0; i < k; ++i) {
                D.add_arc(2*i, 2*i+1); D.add_arc(2*i+1, 2*i);
            }
            D.add_arc(0, n-1); D.add_arc(2, n-1);
        }
        // Add 0..3 random arcs
        int ex = rng() % 4;
        for (int e = 0; e < ex; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u != v) D.add_arc(u, v);
        }
        vector<uint64_t> qks;
        enum_all_qks(D, qks, 5000);
        if (qks.empty() || qks.size() >= 5000) continue;
        int min_q = 1e9;
        for (uint64_t q : qks) min_q = min(min_q, __builtin_popcountll(q));
        if (min_q != (n - 1) / 2) continue; // only tight digraphs (gamma_QK = (n-1)/2)
        tight_found++;
        // Compute directed <=2 reach and undirected <=2 reach
        vector<uint64_t> dir2(n);
        for (int u = 0; u < n; ++u) {
            uint64_t s = D.out[u], o = D.out[u];
            while (o) { int w = __builtin_ctzll(o); o &= o - 1; s |= D.out[w]; }
            dir2[u] = s;
        }
        auto und2 = compute_dist_k(D, 2);
        for (uint64_t q : qks) {
            if (__builtin_popcountll(q) == min_q) {
                if (!check_matching(n, q, dir2)) tight_h2_fail++;
                if (!check_matching(n, q, und2)) tight_hd2_fail++;
            }
        }
    }
    cout << "  Tight odd digraphs tested: " << tight_found
         << ", H2_allmin fails: " << tight_h2_fail << ", Hd2_allmin fails: " << tight_hd2_fail << "\n";
    return 0;
}
