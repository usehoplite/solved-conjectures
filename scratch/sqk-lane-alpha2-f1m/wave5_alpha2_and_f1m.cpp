#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    uint32_t nonadj(int v) const { return ((1u << n) - 1) & ~(out[v] | in[v] | (1u << v)); }
    bool is_alpha2() const {
        for (int v = 0; v < n; v++) {
            uint32_t m = nonadj(v);
            for (int u = 0; u < n; u++) if (m & (1u << u))
                if ((m & ~(1u << u)) & ~(out[u] | in[u])) return false;
        }
        return true;
    }
    bool has_indom() const {
        for (int w = 0; w < n; w++) for (int v = 0; v < n; v++)
            if ((out[w] & (1u << v)) && (in[w] & ~in[v]) == 0) return true;
        return false;
    }
    bool is_qk(uint32_t m) const {
        for (int u = 0; u < n; u++) if ((m & (1u << u)) && (out[u] & m)) return false;
        uint32_t d1 = m; for (int u = 0; u < n; u++) if (m & (1u << u)) d1 |= out[u];
        uint32_t d2 = d1; for (int u = 0; u < n; u++) if (d1 & (1u << u)) d2 |= out[u];
        return d2 == ((1u << n) - 1);
    }
    uint32_t nplus(uint32_t m) const {
        uint32_t r = m; for (int u = 0; u < n; u++) if (m & (1u << u)) r |= out[u]; return r;
    }
    vector<uint32_t> all_qks() const {
        vector<uint32_t> qks;
        for (int v = 0; v < n; v++) if (is_qk(1u << v)) qks.push_back(1u << v);
        for (int u = 0; u < n; u++) {
            uint32_t mu = nonadj(u);
            for (int v = u + 1; v < n; v++) if ((mu & (1u << v)) && is_qk((1u << u) | (1u << v)))
                qks.push_back((1u << u) | (1u << v));
        }
        return qks;
    }
    vector<uint32_t> f1m_alpha2() const {
        set<uint32_t> res;
        for (int v = 0; v < n; v++) {
            uint32_t mv = nonadj(v);
            if (mv == 0) { if (is_qk(1u << v)) res.insert(1u << v); }
            else {
                for (int u = 0; u < n; u++) if (mv & (1u << u)) {
                    uint32_t d1 = (1u << u) | (out[u] & mv);
                    uint32_t d2 = d1;
                    for (int x = 0; x < n; x++) if (d1 & (1u << x)) d2 |= (out[x] & mv);
                    if (d2 == mv && is_qk((1u << v) | (1u << u))) res.insert((1u << v) | (1u << u));
                }
            }
        }
        return vector<uint32_t>(res.begin(), res.end());
    }
};

bool has_handshaking_assignment(int n, const vector<uint32_t>& covs) {
    vector<vector<uint32_t>> cand(n);
    for (uint32_t c : covs) for (int v = 0; v < n; v++) if (c & (1u << v)) cand[v].push_back(c);
    for (int v = 0; v < n; v++) {
        sort(cand[v].begin(), cand[v].end());
        cand[v].erase(unique(cand[v].begin(), cand[v].end()), cand[v].end());
        vector<uint32_t> maxc;
        for (uint32_t c : cand[v]) {
            bool sub = false;
            for (uint32_t d : cand[v]) if (d != c && (d & c) == c) { sub = true; break; }
            if (!sub) maxc.push_back(c);
        }
        cand[v] = maxc;
        if (cand[v].empty()) return false;
    }
    vector<uint32_t> chosen(n, 0);
    function<bool(int)> dfs = [&](int v) -> bool {
        if (v == n) return true;
        for (uint32_t c : cand[v]) {
            bool ok = true;
            for (int u = 0; u < v; u++) if (!(c & (1u << u)) && !(chosen[u] & (1u << v))) { ok = false; break; }
            if (ok) { chosen[v] = c; if (dfs(v + 1)) return true; }
        }
        return false;
    };
    return dfs(0);
}

// Part 1: Test the 7-vertex in-domination-free alpha=2 blocked-0 gadget, and try to break alpha=2 handshaking!
void test_alpha2_7v_and_extensions() {
    cout << "=== Part 1: 7-vertex in-domination-free alpha=2 blocked-0 gadget + extensions ===\n";
    Digraph G7(7);
    // 1,2,3 -> 0; 1->2->3->1; 4->5->6->4; 4->1, 5->2, 6->3 (non-adj on non-matching)
    G7.add(1, 0); G7.add(2, 0); G7.add(3, 0);
    G7.add(1, 2); G7.add(2, 3); G7.add(3, 1);
    G7.add(4, 5); G7.add(5, 6); G7.add(6, 4);
    G7.add(4, 1); G7.add(5, 2); G7.add(6, 3);
    auto q7 = G7.all_qks();
    auto f7 = G7.f1m_alpha2();
    vector<uint32_t> q7c, f7c;
    for (uint32_t q : q7) q7c.push_back(G7.nplus(q));
    for (uint32_t q : f7) f7c.push_back(G7.nplus(q));
    cout << "G7: alpha<=2=" << G7.is_alpha2() << " indom_free=" << !G7.has_indom()
         << " |Q|=" << q7.size() << " |F1M|=" << f7.size()
         << " Q_hs=" << has_handshaking_assignment(7, q7c)
         << " F1M_hs=" << has_handshaking_assignment(7, f7c) << "\n";

    // Now search for ANY alpha=2 digraph (n=7..12, even WITH in-domination or WITHOUT) where Q_hs or F1M_hs FAILS!
    mt19937 rng(707);
    int total_if = 0, q_hs_fail = 0, f1m_hs_fail = 0;
    int total_all = 0, q_hs_fail_all = 0, f1m_hs_fail_all = 0;
    int max_blocked = 0;
    for (int n : {7, 8, 9, 10, 11}) {
        for (int t = 0; t < 3000; t++) {
            // Generate triangle-free complement (e.g. random bipartite complement => alpha<=2!)
            Digraph D(n);
            int split = 1 + rng() % (n - 1); // bipartite complement: non-edges only between [0..split-1] and [split..n-1]
            double p_non = uniform_real_distribution<double>(0.2, 0.8)(rng);
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                bool cross = (i < split && j >= split);
                if (cross && uniform_real_distribution<double>(0, 1)(rng) < p_non) continue;
                if (rng() % 2) D.add(i, j); else D.add(j, i);
            }
            total_all++;
            bool indf = !D.has_indom();
            if (indf) total_if++;
            auto qks = D.all_qks();
            auto f1m = D.f1m_alpha2();
            vector<uint32_t> qcovs, fcovs;
            for (uint32_t q : qks) qcovs.push_back(D.nplus(q));
            for (uint32_t q : f1m) fcovs.push_back(D.nplus(q));
            bool ok_q = has_handshaking_assignment(n, qcovs);
            bool ok_f = has_handshaking_assignment(n, fcovs);
            if (!ok_q) {
                q_hs_fail_all++;
                if (indf) {
                    q_hs_fail++;
                    if (q_hs_fail == 1) {
                        cout << "FOUND INDOM-FREE ALPHA=2 WHERE Q_HS FAILS (n=" << n << ")!\n";
                        for (int i = 0; i < n; i++) {
                            cout << "  " << i << " ->";
                            for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                            cout << "\n";
                        }
                    }
                }
            }
            if (!ok_f) {
                f1m_hs_fail_all++;
                if (indf) f1m_hs_fail++;
            }
            if (indf) {
                int blk = 0;
                for (int v = 0; v < n; v++) {
                    bool has_v = false;
                    for (uint32_t q : f1m) if (q & (1u << v)) { has_v = true; break; }
                    if (!has_v) blk++;
                }
                if (blk > max_blocked) max_blocked = blk;
            }
        }
    }
    cout << "Bipartite-complement alpha<=2 sweep: total=" << total_all << " indom_free=" << total_if << "\n";
    cout << "  ALL:        Q_hs_fail=" << q_hs_fail_all << " F1M_hs_fail=" << f1m_hs_fail_all << "\n";
    cout << "  INDOM-FREE: Q_hs_fail=" << q_hs_fail << " F1M_hs_fail=" << f1m_hs_fail << " max_blocked_verts=" << max_blocked << "\n";
}

// Part 2: Exhaustive check of 2-shift and 3-shift Z_k x Z_3 block-circulants for F1M(D) = empty!
void test_block_circulant_empty() {
    cout << "\n=== Part 2: Systematic Z_k x Z_3 block-circulant search for F1M(D) = empty ===\n";
    // In Z_k x Z_3 (n = 3k <= 36), block 0 is C_3.
    // Fix shift 1: B_0 -> B_1 is matching (c_i -> w_i), so B_0 and B_1 have non-matching non-adj!
    // Then for v in B_1, B_0 -> B_1 matching, and we want B_0 <= M(v)?? Wait: v in B_1 has 1 in-neighbor in B_0!
    // Wait: to get 3 in-neighbors w_0, w_1, w_2 of v in B_0 with c_i -> w_i:
    //   We need B_r -> B_0 COMPLETE (all 9 arcs, so all 3 of B_r are in N^-(v)!),
    //   B_m NON-ADJ B_0 (so B_m <= M(v) is C_3!),
    //   B_m -> B_r MATCHING (shift r - m has matching!).
    //   And NO s in N^+(B_0) can have B_s -> B_r!
    // Test k = 5..10 with randomized shift patterns enforcing:
    //   shift r is comp-, shift m is none, shift (r-m) is match+!
    mt19937 rng(9999);
    for (int k : {5, 6, 7, 8, 9, 10}) {
        int n = 3 * k;
        int empty_cnt = 0;
        for (int trial = 0; trial < 3000; trial++) {
            // Pick m in 1..k-1, r in 1..k-1, m != r, m != k-m? (if 2m==k, m is self-opposite => none!)
            int m = 1 + rng() % (k - 1);
            int r = 1 + rng() % (k - 1);
            if (r == m || r == (k - m) % k) continue;
            int d = (r - m + k) % k; // shift from B_m to B_r
            if (d == 0 || d == m || d == (k - m) % k || d == r || d == (k - r) % k) continue;
            // Assign relations for each shift s in 1..k/2:
            // rel[s]: 0=none, 1=comp+, 2=match+, 3=comp-, 4=match-
            vector<int> rel(k, 0);
            auto set_rel = [&](int s, int v) {
                int ns = (k - s) % k;
                if (s == ns) { rel[s] = 0; return; }
                rel[s] = v;
                if (v == 0) rel[ns] = 0;
                else if (v == 1) rel[ns] = 3;
                else if (v == 2) rel[ns] = 4;
                else if (v == 3) rel[ns] = 1;
                else if (v == 4) rel[ns] = 2;
            };
            for (int s = 1; s <= k / 2; s++) set_rel(s, rng() % 5);
            set_rel(m, 0); // B_m non-adj B_0
            set_rel(r, 3); // B_r -> B_0 complete
            set_rel(d, 2); // B_m -> B_r matching

            // Build 64-bit digraph
            vector<uint64_t> out(n, 0), in(n, 0);
            auto add = [&](int u, int v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); };
            for (int b = 0; b < k; b++) {
                add(3*b+0, 3*b+1); add(3*b+1, 3*b+2); add(3*b+2, 3*b+0);
                for (int s = 1; s < k; s++) {
                    int nb = (b + s) % k;
                    int rv = rel[s];
                    if (rv == 1) { for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) add(3*b+i, 3*nb+j); }
                    else if (rv == 2) { for (int i = 0; i < 3; i++) add(3*b+i, 3*nb+i); }
                }
            }
            uint64_t all = (1ULL << n) - 1;
            uint64_t mv = all & ~(out[0] | in[0] | 1ULL);
            int msz = __builtin_popcountll(mv);
            if (msz > 12) continue;
            // Check if vertex 0 has ANY valid M(0)-lift!
            vector<int> verts;
            uint64_t tmp = mv;
            while (tmp) { verts.push_back(__builtin_ctzll(tmp)); tmp &= tmp - 1; }
            auto nplus = [&](uint64_t mask) {
                uint64_t res = mask, t = mask;
                while (t) { res |= out[__builtin_ctzll(t)]; t &= t - 1; }
                return res;
            };
            auto is_qk_sub = [&](uint64_t mask, uint64_t sub) {
                uint64_t t = mask;
                while (t) { if (out[__builtin_ctzll(t)] & mask) return false; t &= t - 1; }
                uint64_t d1 = mask | (nplus(mask) & sub);
                uint64_t d2 = d1 | (nplus(d1) & sub);
                return d2 == sub;
            };
            bool has_lift = false;
            function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t cur, uint64_t forb) {
                if (has_lift) return;
                if (idx == (int)verts.size()) {
                    if (cur && is_qk_sub(cur, mv)) {
                        if (is_qk_sub(1ULL | cur, all)) has_lift = true;
                    }
                    return;
                }
                int v = verts[idx];
                dfs(idx + 1, cur, forb);
                if (!(forb & (1ULL << v))) dfs(idx + 1, cur | (1ULL << v), forb | out[v] | in[v]);
            };
            dfs(0, 0, 0);
            if (!has_lift) {
                empty_cnt++;
                cout << "!!! FOUND VERTEX-TRANSITIVE EMPTY F1M(D) !!! k=" << k << " n=" << n
                     << " m=" << m << " r=" << r << " d=" << d << " |M(0)|=" << msz << "\n";
                cout << "  rel:";
                for (int s = 1; s < k; s++) cout << " " << s << ":" << rel[s];
                cout << "\n";
                return;
            }
        }
        cout << "  k=" << k << " (n=" << n << "): empty_cnt=" << empty_cnt << "\n";
    }
}

int main() {
    test_alpha2_7v_and_extensions();
    test_block_circulant_empty();
    return 0;
}
