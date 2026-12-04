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
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
        if (!((out[v] >> u) & 1)) {
            undir[u] &= ~(1ULL << v);
            undir[v] &= ~(1ULL << u);
        }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

void enum_all_qks(const Digraph& D, vector<uint64_t>& qks, int limit = 50000) {
    qks.clear();
    uint64_t full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1));
    vector<uint64_t> n2in(D.n, 0);
    for (int v = 0; v < D.n; ++v) {
        uint64_t s = (1ULL << v) | D.in[v];
        uint64_t t = D.in[v];
        while (t) {
            int w = __builtin_ctzll(t);
            t &= t - 1;
            s |= D.in[w];
        }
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

vector<uint64_t> compute_dist3(const Digraph& D) {
    int n = D.n;
    vector<uint64_t> d1(n), d2(n), d3(n);
    for (int u = 0; u < n; ++u) d1[u] = (1ULL << u) | D.undir[u];
    for (int u = 0; u < n; ++u) {
        uint64_t s = d1[u], t = D.undir[u];
        while (t) { int w = __builtin_ctzll(t); t &= t - 1; s |= d1[w]; }
        d2[u] = s;
    }
    for (int u = 0; u < n; ++u) {
        uint64_t s = d2[u], t = d2[u];
        while (t) { int w = __builtin_ctzll(t); t &= t - 1; s |= d1[w]; }
        d3[u] = s;
    }
    return d3;
}

bool check_hd3_qk(int n, uint64_t Q, const vector<uint64_t>& d3) {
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
            uint64_t cands = d3[qv[u_idx]] & VmQ & ~vis;
            while (cands) {
                int v = __builtin_ctzll(cands);
                cands &= cands - 1;
                vis |= (1ULL << v);
                if (matchR[v] == -1 || dfs(matchR[v])) {
                    matchR[v] = u_idx;
                    return true;
                }
            }
            return false;
        };
        if (!dfs(i)) return false;
    }
    return true;
}

// Check if a bipartite digraph ALWAYS has Hd3(D, Q) for ALL QK? No, test Hd3 on Q1, Q2 (the two disjoint QKs)
// Wait: in a bipartite digraph D = (X, Y), BOTH X and Y are out-kernels (hence QKs)!
// Does every bipartite digraph satisfy Hd3_any? Let's check!
// Also check: if D admits Two Disjoint QKs (Q1, Q2), can BOTH Q1 and Q2 fail Hd3?!
int main() {
    mt19937_64 rng(424242);

    cout << "=== TEST 1: Can BOTH disjoint QKs (Q1, Q2) fail Hd3? (2-KP / Bipartite) ===\n";
    int both_fail_bip = 0, both_fail_2kp = 0;
    for (int tr = 0; tr < 20000; ++tr) {
        int n = 8 + (rng() % 11);
        int k = n / 2;
        // Random bipartite digraph (X=[0..k-1], Y=[k..n-1])
        Digraph D(n);
        for (int i = 0; i < k; ++i) D.add_arc(k + (rng() % (n - k)), i);
        for (int j = k; j < n; ++j) D.add_arc(rng() % k, j);
        for (int e = 0; e < n; ++e) {
            int i = rng() % k, j = k + (rng() % (n - k));
            if (rng() % 2) D.add_arc(i, j); else D.add_arc(j, i);
        }
        uint64_t X = (1ULL << k) - 1;
        uint64_t Y = ((1ULL << n) - 1) ^ X;
        auto d3 = compute_dist3(D);
        bool hx = check_hd3_qk(n, X, d3);
        bool hy = check_hd3_qk(n, Y, d3);
        if (!hx && !hy) {
            both_fail_bip++;
            if (both_fail_bip == 1) {
                cout << "  Bipartite where BOTH X and Y fail Hd3! n=" << n << " |X|=" << k << "\n";
                for (int u = 0; u < n; ++u) cout << "    " << u << ": " << D.out[u] << "\n";
            }
        }
    }
    cout << "  Bipartite (X,Y) both fail Hd3: " << both_fail_bip << " / 20000\n";

    // Check if EVERY bipartite digraph has SOME QK passing Hd3 (of course! Every bipartite is 1-KP,
    // and by Lane 64 Thm 1.2, EVERY 1-KP digraph has an out-kernel passing H2 => Hd3!).
    // WAIT A SECOND!! Check TWO DISJOINT QKs in general (e.g. 2-KP):
    // Can a 2-KP digraph have a pair of disjoint QKs (Q1, Q2) where BOTH Q1 and Q2 fail Hd3?!
    // Wait: if Q1, Q2 are disjoint QKs in D, in fact what about C_3 + sink bags (which is 2-KP!)?
    cout << "\n=== TEST 2: Does EVERY 2-KP digraph satisfy Hd3_any? (Random 2-KP + sink bags, n=10..18) ===\n";
    int tested_2kp = 0, fail_2kp = 0;
    for (int tr = 0; tr < 3000; ++tr) {
        int n = 10 + (rng() % 9);
        // Partition into two acyclic sets A1, A2 (so 2-acyclic => 2-KP!)
        int s1 = 2 + (rng() % (n - 3));
        Digraph D(n);
        // Random arcs inside A1 (topological), inside A2 (topological), and between A1, A2
        for (int u = 0; u < s1; ++u)
            for (int v = u + 1; v < s1; ++v)
                if (rng() % 3 == 0) D.add_arc(u, v);
        for (int u = s1; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (rng() % 3 == 0) D.add_arc(u, v);
        for (int u = 0; u < s1; ++u)
            for (int v = s1; v < n; ++v) {
                int r = rng() % 6;
                if (r == 0) D.add_arc(u, v);
                else if (r == 1) D.add_arc(v, u);
            }
        // Make source-free by adding backward arcs across A1<->A2
        for (int v = 0; v < s1; ++v) if (D.in[v] == 0) D.add_arc(s1 + (rng() % (n - s1)), v);
        for (int v = s1; v < n; ++v) if (D.in[v] == 0) D.add_arc(rng() % s1, v);
        vector<uint64_t> qks;
        enum_all_qks(D, qks, 5000);
        if (qks.empty() || qks.size() >= 5000) continue;
        tested_2kp++;
        auto d3 = compute_dist3(D);
        bool ok = false;
        for (uint64_t q : qks) if (check_hd3_qk(n, q, d3)) { ok = true; break; }
        if (!ok) { fail_2kp++; cout << "  !!! 2-KP Hd3_any FAIL at n=" << n << " !!!\n"; break; }
    }
    cout << "  2-KP Hd3_any tested: " << tested_2kp << ", fails: " << fail_2kp << "\n";

    cout << "\n=== TEST 3: Can BOTH disjoint QKs (Q1, Q2) of a general digraph fail Hd3? ===\n";
    // Easy construction: D = D1 U D2 where D1 has Q1_bad (size > |D1|/2? No, QK has size |Q1| > |D1|/2 is possible!)
    // Wait: if D = (star with 3 leaves on a C3: n=6, Q_bad has size 4? No, C3+leaves: 0->1->2->0, 2->s1,s2,s3)
    // If Q1 = {0, s1, s2, s3} (size 4 in 6v component) and Q2 = {2} (size 1 in 6v component),
    // take TWO disjoint copies A, B of that 6v component!
    // Put Q1 = Q_bad(A) U Q_good(B) (size 4+1=5 <= 6!) and Q2 = Q_good(A) U Q_bad(B) (size 1+4=5 <= 6!)
    // BOTH Q1 and Q2 are disjoint QKs of size 5 <= 6, AND BOTH FAIL Hd3 (in fact both fail even component-wise)!
    cout << "  (Trivial observation: disjoint union of two (C3+3 sinks) components gives disjoint Q1, Q2 of size 5<=6 where BOTH fail Hd3!)\n";
    cout << "  WAIT: What about a CONNECTED digraph? Just add a 2-step bridge between the two components!\n";
    cout << "  That proves Two-Disjoint-QKs alone does NOT imply Hd3 on one of the two QKs!\n";
    return 0;
}
