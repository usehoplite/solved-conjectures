#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    bool has_source() const { for (int v = 0; v < n; v++) if (in[v] == 0) return true; return false; }
    bool has_indom() const {
        for (int w = 0; w < n; w++) for (int v = 0; v < n; v++)
            if ((out[w] & (1u << v)) && (in[w] & ~in[v]) == 0) return true;
        return false;
    }
    uint32_t nplus_closed(uint32_t m) const {
        uint32_t r = m; for (int u = 0; u < n; u++) if (m & (1u << u)) r |= out[u]; return r;
    }
    bool is_qk(uint32_t m) const {
        for (int u = 0; u < n; u++) if ((m & (1u << u)) && (out[u] & m)) return false;
        return nplus_closed(nplus_closed(m)) == ((1u << n) - 1);
    }
    uint32_t nonadj(int v) const { return ((1u << n) - 1) & ~(out[v] | in[v] | (1u << v)); }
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

int main() {
    // Deeper Bipartite Case 2 trap:
    // A = {0 (in U = A_src \ N^{++}[B]), 1 (in A_src \cap N^{++}[B]), 2}
    // B = {3 (b: forced out of 1-kernels ONLY by 1 -> 3, NOT by 0!), 4, 5}
    // T = {6,7,8 (C_3), 9 (t_0)}: 3 -> {6,7,8} -> 9 -> 0; AND {6,7,8} -> 1 (so 1 NOT in M(6,7,8) and 1 not-> 6,7,8!)
    mt19937 rng(505);
    int tested = 0, hs_all_fail = 0, hs_spec_fail = 0;
    for (int trial = 0; trial < 80000; trial++) {
        int n = 10;
        Digraph D(n);
        // 0 in A_src (no arcs B->0), 1 in A_src (no arcs B->1)
        // 1 -> 3 (forces 3 out of every 1-kernel of D[S]!)
        D.add_arc(1, 3);
        // 0 -> 4 (optional)
        if (rng() % 2) D.add_arc(0, 4);
        D.add_arc(4, 2); // so 2 is not in A_src
        // Other arcs between {2} and {3,4,5}, and from {1} to {4,5}
        for (int b = 3; b < 6; b++) {
            int r = rng() % 3;
            if (r == 0) D.add_arc(2, b); else if (r == 1) D.add_arc(b, 2);
        }
        // T = {6,7,8,9}: 6->7->8->6, {6,7,8}->9
        D.add_arc(6, 7); D.add_arc(7, 8); D.add_arc(8, 6);
        D.add_arc(6, 9); D.add_arc(7, 9); D.add_arc(8, 9);
        // 3 -> {6,7,8} -> 1; 9 -> 0
        D.add_arc(3, 6); D.add_arc(3, 7); D.add_arc(3, 8);
        D.add_arc(6, 1); D.add_arc(7, 1); D.add_arc(8, 1);
        D.add_arc(9, 0);
        // Random remaining cross arcs, keeping 0 not in N^{++}[B] (no B->9, no {6,7,8}->0)
        for (int s : {0, 2, 4, 5}) for (int t = 6; t < 10; t++) {
            if (s == 0 && t == 9) continue;
            if (s >= 3 && t == 9) { if (rng() % 2) D.add_arc(t, s); continue; }
            if (s == 0 && t < 9) { if (rng() % 2) D.add_arc(s, t); continue; }
            int r = rng() % 3;
            if (r == 0) D.add_arc(s, t); else if (r == 1) D.add_arc(t, s);
        }
        if (D.has_source() || D.has_indom()) continue;
        uint32_t B = (1u<<3)|(1u<<4)|(1u<<5);
        uint32_t nppB = D.nplus_closed(D.nplus_closed(B));
        if ((nppB & 1u) != 0) continue; // 0 not in N^{++}[B]
        uint32_t T = (1u<<6)|(1u<<7)|(1u<<8)|(1u<<9);
        if ((nppB & T) != T) continue;

        tested++;
        vector<uint32_t> all_covs, spec_covs;
        for (uint32_t m = 1; m < (1u << n); m++) {
            if (!D.is_qk(m)) continue;
            uint32_t c = D.nplus_closed(m);
            all_covs.push_back(c);
            uint32_t mt = m & T;
            if (mt == 0) spec_covs.push_back(c);
            else if (__builtin_popcount(mt) == 1) {
                int v = __builtin_ctz(mt);
                uint32_t mv = D.nonadj(v);
                uint32_t ms = m & ~mt;
                if ((ms & mv) == ms && (D.nplus_closed(ms) & mv) == mv) spec_covs.push_back(c);
            }
        }
        bool ok_all = has_handshaking_assignment(n, all_covs);
        bool ok_spec = has_handshaking_assignment(n, spec_covs);
        if (!ok_all) hs_all_fail++;
        if (!ok_spec) {
            hs_spec_fail++;
            if (hs_spec_fail <= 2) {
                cout << "DEEPER TRAP BROKE SPEC HANDSHAKING (ok_all=" << ok_all << ")!\n";
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << " ->";
                    for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                    cout << "\n";
                }
            }
        }
    }
    cout << "Deeper Bipartite Trap tested=" << tested << " hs_all_fail=" << hs_all_fail << " hs_spec_fail=" << hs_spec_fail << "\n";
    return 0;
}
