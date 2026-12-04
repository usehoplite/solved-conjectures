#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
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
    uint32_t nplus_closed(uint32_t m) const {
        uint32_t r = m; for (int u = 0; u < n; u++) if (m & (1u << u)) r |= out[u]; return r;
    }
    vector<uint32_t> all_qks() const {
        vector<uint32_t> qks;
        for (int v = 0; v < n; v++) if (is_qk(1u << v)) qks.push_back(1u << v);
        for (int u = 0; u < n; u++) {
            uint32_t mu = nonadj(u);
            for (int v = u + 1; v < n; v++) if (mu & (1u << v)) {
                uint32_t m = (1u << u) | (1u << v);
                if (is_qk(m)) qks.push_back(m);
            }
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

int main() {
    // Build in-domination-free alpha(D)=2 digraphs where vertex 0 is blocked from F1M(D)!
    // n = 11: 0 -> {1,2}, {3,4} -> 0 (with 1->3, 2->4 so 0 doesn't in-dominate 1,2!),
    // W = {5,6,7} -> 0, C = {8,9,10} (C_3), c_i -> w_i, W -> {1,2} (so W not in N^{++}[0])
    mt19937 rng(909);
    int indom_free_blocked = 0, q_hs_fail = 0, f1m_hs_fail = 0;
    for (int trial = 0; trial < 30000; trial++) {
        int n = 11;
        Digraph D(n);
        D.add_arc(0, 1); D.add_arc(0, 2);
        D.add_arc(3, 0); D.add_arc(4, 0);
        D.add_arc(1, 3); D.add_arc(2, 4);
        D.add_arc(5, 0); D.add_arc(6, 0); D.add_arc(7, 0);
        D.add_arc(8, 9); D.add_arc(9, 10); D.add_arc(10, 8);
        D.add_arc(8, 5); D.add_arc(9, 6); D.add_arc(10, 7);
        // W -> {1,2}, w_i -> c_j (j!=i)
        for (int w = 5; w <= 7; w++) {
            D.add_arc(w, 1); D.add_arc(w, 2);
            for (int c = 8; c <= 10; c++) if (c - w != 3) D.add_arc(w, c);
        }
        // Remaining pairs among 1..10: complete tournament (so M(0)={8,9,10} are ONLY non-edges => alpha(D)=2!)
        for (int i = 1; i <= 10; i++) for (int j = i + 1; j <= 10; j++) {
            if ((D.out[i] & (1u << j)) || (D.out[j] & (1u << i))) continue;
            if (rng() % 2) D.add_arc(i, j); else D.add_arc(j, i);
        }
        assert(D.is_alpha2());
        if (D.has_indom()) continue;
        auto f1m = D.f1m_alpha2();
        bool has0 = false;
        for (uint32_t q : f1m) if (q & 1u) has0 = true;
        if (has0) continue;
        indom_free_blocked++;
        auto qks = D.all_qks();
        vector<uint32_t> qcovs, fcovs;
        for (uint32_t q : qks) qcovs.push_back(D.nplus_closed(q));
        for (uint32_t q : f1m) fcovs.push_back(D.nplus_closed(q));
        if (!has_handshaking_assignment(n, qcovs)) q_hs_fail++;
        if (!has_handshaking_assignment(n, fcovs)) f1m_hs_fail++;
    }
    cout << "alpha=2 indom-free with vertex 0 blocked from F1M: count=" << indom_free_blocked
         << " Q_hs_fail=" << q_hs_fail << " F1M_hs_fail=" << f1m_hs_fail << "\n";
    return 0;
}
