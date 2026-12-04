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
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_is(uint64_t mask) const {
        uint64_t m = mask;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            if (out[u] & mask) return false;
        }
        return true;
    }
    uint64_t nplus_closed(uint64_t mask) const {
        uint64_t res = mask, m = mask;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            res |= out[u];
        }
        return res;
    }
    bool is_qk(uint64_t mask) const {
        if (!is_is(mask)) return false;
        uint64_t full = (1ULL << n) - 1;
        return nplus_closed(nplus_closed(mask)) == full;
    }
    uint64_t find_ok_subset(uint64_t S) const {
        vector<int> vs;
        for (int i = 0; i < n; i++) if (S & (1ULL << i)) vs.push_back(i);
        int m = (int)vs.size();
        uint64_t ans = ~0ULL;
        function<bool(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t cur, uint64_t ban) {
            if (idx == m) {
                if ((nplus_closed(cur) & S) == S) { ans = cur; return true; }
                return false;
            }
            int v = vs[idx];
            if (!(ban & (1ULL << v))) {
                if (dfs(idx + 1, cur | (1ULL << v), ban | out[v] | in[v] | (1ULL << v))) return true;
            }
            return dfs(idx + 1, cur, ban);
        };
        dfs(0, 0, 0);
        return ans;
    }
};

void enum_qks_dfs(const Digraph& D, int idx, uint64_t cur, uint64_t banned, vector<uint64_t>& qks) {
    if (idx == D.n) {
        if (D.is_qk(cur)) qks.push_back(cur);
        return;
    }
    enum_qks_dfs(D, idx + 1, cur, banned, qks);
    if (!(banned & (1ULL << idx))) {
        enum_qks_dfs(D, idx + 1, cur | (1ULL << idx), banned | D.out[idx] | D.in[idx] | (1ULL << idx), qks);
    }
}

uint64_t out_of_set(const Digraph& D, uint64_t S) {
    uint64_t res = 0, m = S;
    while (m) {
        int u = __builtin_ctzll(m);
        m &= m - 1;
        res |= D.out[u];
    }
    return res;
}

bool is_2kp(const Digraph& D) {
    int N = 1 << D.n;
    vector<uint8_t> is_okp(N, 0);
    is_okp[0] = 1;
    for (int mask = 1; mask < N; mask++) {
        bool sub_ok = true;
        int m = mask;
        while (m) {
            int b = m & -m;
            if (!is_okp[mask ^ b]) { sub_ok = false; break; }
            m ^= b;
        }
        if (!sub_ok) continue;
        if (D.find_ok_subset(mask) != ~0ULL) is_okp[mask] = 1;
    }
    int full = N - 1;
    for (int mask = 0; mask <= full; mask++) {
        if (is_okp[mask] && is_okp[full ^ mask]) return true;
    }
    return false;
}

// Check if D[S] is OKP (for small S)
bool is_okp_subset(const Digraph& D, uint64_t S) {
    vector<int> vs;
    for (int i = 0; i < D.n; i++) if (S & (1ULL << i)) vs.push_back(i);
    int m = (int)vs.size();
    for (int sub = 1; sub < (1 << m); sub++) {
        uint64_t mask = 0;
        for (int i = 0; i < m; i++) if (sub & (1 << i)) mask |= (1ULL << vs[i]);
        if (D.find_ok_subset(mask) == ~0ULL) return false;
    }
    return true;
}

// Check if split (A1, A2) has an out-kernel of W' OR Case 1 OR 2-KP
bool split_succeeds(const Digraph& D, uint64_t A1, uint64_t A2, int r) {
    uint64_t rbit = 1ULL << r;
    uint64_t nplusA1 = out_of_set(D, A1);
    uint64_t tA1 = A1 | (A2 & ~nplusA1);
    uint64_t tA2 = A2 & nplusA1;
    if ((D.in[r] & tA1) == 0 || (D.in[r] & tA2) == 0) return true;
    // Also check if tA1 U {r} or tA2 U {r} is OKP (e.g. Lane 75 Two-Stage Shift)!
    if (is_okp_subset(D, tA1 | rbit) || is_okp_subset(D, tA2 | rbit)) return true;
    uint64_t W = tA2 | rbit;
    uint64_t U = tA1 & ~out_of_set(D, W);
    uint64_t KU = D.find_ok_subset(U);
    if (out_of_set(D, KU) & rbit) return true;
    uint64_t Wp = W & ~out_of_set(D, KU);
    if (D.find_ok_subset(Wp) != ~0ULL) return true;
    return false;
}

// Also check: what if we delete N^+[r] from D?
// If H = D - N^+[r] is source-free, we get (Q1*, Q2*) of H by Lane 68;
// if at least one of Q1*, Q2* hits N^-(r), we get Disjoint Pair-Covering!
// Even better: what if we check whether D - N^+[r] is source-free, or has a 2-KP lift?
int main() {
    // 1. Inspect the n=9 all6_in_2b digraph
    Digraph D9(9);
    vector<vector<int>> adj = {
        {2, 8}, {0, 3, 4, 7}, {1, 7, 8}, {0, 2}, {2, 5, 7},
        {0, 2, 6, 7}, {0, 1, 7}, {0, 8}, {1, 3, 4, 5, 6}
    };
    for (int u = 0; u < 9; u++) for (int v : adj[u]) D9.add_arc(u, v);
    cout << "=== 1. Inspect n=9 all6_in_2b digraph ===\n";
    cout << "is_2kp = " << is_2kp(D9) << "\n";
    uint64_t C[4] = {(1ULL<<0)|(1ULL<<4), (1ULL<<1)|(1ULL<<5), (1ULL<<2)|(1ULL<<6), (1ULL<<3)|(1ULL<<7)};
    static const int pairs[6][4] = {
        {0,1, 2,3}, {2,3, 0,1}, {0,2, 1,3}, {1,3, 0,2}, {0,3, 1,2}, {1,2, 0,3}
    };
    int good_with_okp_check = 0;
    for (int s = 0; s < 6; s++) {
        if (split_succeeds(D9, C[pairs[s][0]] | C[pairs[s][1]], C[pairs[s][2]] | C[pairs[s][3]], 8))
            good_with_okp_check++;
    }
    cout << "good_with_okp_check = " << good_with_okp_check << "/6\n";
    vector<uint64_t> qks;
    enum_qks_dfs(D9, 0, 0, 0, qks);
    uint64_t full = (1ULL << 9) - 1;
    int dqk = 0, dpc = 0;
    for (size_t i = 0; i < qks.size(); i++) {
        for (size_t j = i + 1; j < qks.size(); j++) {
            if ((qks[i] & qks[j]) == 0) {
                dqk++;
                if ((D9.nplus_closed(qks[i]) | D9.nplus_closed(qks[j])) == full) dpc++;
            }
        }
    }
    cout << "qks=" << qks.size() << " disj_qk=" << dqk << " disj_pc=" << dpc << "\n";
    // Check H = D9 - N^+[8]
    uint64_t Hmask = full & ~D9.nplus_closed(1ULL << 8);
    cout << "H = D9 - N^+[8] = {";
    for (int i = 0; i < 9; i++) if (Hmask & (1ULL << i)) cout << i << ",";
    cout << "}\n";
    bool H_sf = true;
    for (int i = 0; i < 9; i++) if ((Hmask & (1ULL << i)) && (D9.in[i] & Hmask) == 0) H_sf = false;
    cout << "H source-free = " << H_sf << "\n";

    // 2. Check our NEW idea: What if we pick ANY vertex v in D (not just r=8) and check if D[C_i U C_j U {r}] has an out-kernel?
    // Wait: why did ALL 6 splits fail in D9? Let's print W' for each of the 6 splits!
    for (int s = 0; s < 6; s++) {
        uint64_t A1 = C[pairs[s][0]] | C[pairs[s][1]];
        uint64_t A2 = C[pairs[s][2]] | C[pairs[s][3]];
        uint64_t tA1 = A1 | (A2 & ~out_of_set(D9, A1));
        uint64_t tA2 = A2 & out_of_set(D9, A1);
        uint64_t W = tA2 | (1ULL << 8);
        uint64_t U = tA1 & ~out_of_set(D9, W);
        uint64_t KU = D9.find_ok_subset(U);
        uint64_t Wp = W & ~out_of_set(D9, KU);
        cout << "Split " << s << ": U=" << __builtin_popcountll(U) << " KU=" << __builtin_popcountll(KU)
             << " Wp={";
        for (int i = 0; i < 9; i++) if (Wp & (1ULL << i)) cout << i << ",";
        cout << "}\n";
    }

    // 3. Test: On 4-col+1v, does AT LEAST ONE of the following ALWAYS succeed?
    //    (a) 6-way 2-OKP+1v theorem (2-KP, Case 1, or Subcase 2a)
    //    (b) D - N^+[r] is source-free AND its Lane 68 (Q1*, Q2*) lifts to Disjoint PC!
    //    Wait: even simpler! In D9, look at (Q1*, Q2*) of H = {0, 2, 7} (C_3):
    //    Q1* = {0}, Q2* = {2}: BOTH hit 8 (0->8, 2->8), so Q1 = {0}, Q2 = {2}, wait: do they 1-cover N^+(8)?
    //    N^+[0] = {0, 2, 8}, N^+[2] = {2, 1, 7, 8} -> misses {3, 4, 5, 6}! So they give TWO DISJOINT QKs, NOT Disjoint PC!
    //    WAIT A SECOND!!
    //    IF H = D - N^+[r] IS SOURCE-FREE, THEN LANE 68 ON H GIVES (Q1*, Q2*) WITH Q1* & Q2* = 0!
    //    Wait: what if NEITHER Q1* NOR Q2* hits r (both have r not in N^+(Q_i*))?
    //    Let's test BOTH (Two Disjoint QKs via H = D - N^+[r]) AND (Full FSQK <= 1/2)!
    //    Actually, let's test: can we find a 4-col+1v digraph where BOTH all6_in_2b AND H = D - N^+[r] has a source?!
    cout << "\n=== 2. Check if 4-col+1v can have BOTH all6_in_2b AND H=D-N^+[r] not source-free ===\n";
    mt19937 rng(42);
    for (int n = 9; n <= 12; n++) {
        int r = n - 1;
        vector<int> col(n);
        uint64_t Cn[4] = {};
        for (int i = 0; i < r; i++) { col[i] = i % 4; Cn[col[i]] |= (1ULL << i); }
        col[r] = 4;
        auto score = [&](const Digraph& D) {
            int sc = 0;
            for (int s = 0; s < 6; s++) {
                if (split_succeeds(D, Cn[pairs[s][0]] | Cn[pairs[s][1]], Cn[pairs[s][2]] | Cn[pairs[s][3]], r))
                    sc += 2;
            }
            uint64_t fulln = (1ULL << n) - 1;
            uint64_t H = fulln & ~D.nplus_closed(1ULL << r);
            bool hsf = (H != 0);
            for (int i = 0; i < n; i++) if ((H & (1ULL << i)) && (D.in[i] & H) == 0) hsf = false;
            if (hsf) sc += 1;
            return sc;
        };
        int best = 99;
        for (int rep = 0; rep < 30; rep++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (col[i] == col[j]) continue;
                if ((rng() % 100) < 75) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
            }
            if (!D.source_free()) continue;
            int cur = score(D);
            if (cur < best) best = cur;
            double temp = 2.0;
            for (int st = 0; st < 500; st++) {
                temp *= 0.995;
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                Digraph D2 = D;
                int state = D2.has_arc(u, v) ? 1 : (D2.has_arc(v, u) ? 2 : 0);
                int nstate = (state + 1 + (rng() % 2)) % 3;
                D2.del_arc(u, v); D2.del_arc(v, u);
                if (nstate == 1) D2.add_arc(u, v);
                else if (nstate == 2) D2.add_arc(v, u);
                if (!D2.source_free()) continue;
                int nxt = score(D2);
                if (nxt <= cur || exp(-(nxt - cur) / max(0.05, temp)) > (double)(rng() % 10000) / 10000.0) {
                    D = D2; cur = nxt;
                    if (cur < best) { best = cur; if (best == 0) break; }
                }
            }
            if (best == 0) break;
        }
        cout << "n=" << n << ": min combined score (0 = all6_in_2b AND H has source) = " << best << "\n";
    }
    return 0;
}
