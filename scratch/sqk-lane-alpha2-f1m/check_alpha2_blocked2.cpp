#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    uint32_t nonadj(int v) const { return ((1u << n) - 1) & ~(out[v] | in[v] | (1u << v)); }
    bool is_alpha2() const {
        for (int v = 0; v < n; v++) {
            uint32_t m = nonadj(v);
            for (int u = 0; u < n; u++) if (m & (1u << u))
                if ((m & ~(1u << u)) & ~(out[u] | in[u])) return false;
        }
        return true;
    }
    int count_indom() const {
        int cnt = 0;
        for (int w = 0; w < n; w++) for (int v = 0; v < n; v++)
            if ((out[w] & (1u << v)) && (in[w] & ~in[v]) == 0) cnt++;
        return cnt;
    }
    bool is_qk(uint32_t m) const {
        for (int u = 0; u < n; u++) if ((m & (1u << u)) && (out[u] & m)) return false;
        uint32_t d1 = m; for (int u = 0; u < n; u++) if (m & (1u << u)) d1 |= out[u];
        uint32_t d2 = d1; for (int u = 0; u < n; u++) if (d1 & (1u << u)) d2 |= out[u];
        return d2 == ((1u << n) - 1);
    }
    int valid_lifts(int v) const {
        uint32_t mv = nonadj(v);
        if (mv == 0) return is_qk(1u << v) ? 1 : 0;
        int cnt = 0;
        for (int u = 0; u < n; u++) if (mv & (1u << u)) {
            uint32_t d1 = (1u << u) | (out[u] & mv);
            uint32_t d2 = d1;
            for (int x = 0; x < n; x++) if (d1 & (1u << x)) d2 |= (out[x] & mv);
            if (d2 == mv && is_qk((1u << v) | (1u << u))) cnt++;
        }
        return cnt;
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
    uint32_t nplus_closed(uint32_t m) const {
        uint32_t r = m; for (int u = 0; u < n; u++) if (m & (1u << u)) r |= out[u]; return r;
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
    // Use SA to find an in-domination-free alpha(D)=2 digraph where vertex 0 has valid_lifts(0)==0!
    mt19937 rng(1111);
    for (int n : {9, 10, 11, 12}) {
        bool found = false;
        for (int rep = 0; rep < 30 && !found; rep++) {
            Digraph D(n);
            // Initialize with M(0) = {n-3, n-2, n-1} = C_3, rest tournament
            D.add_arc(n-3, n-2); D.add_arc(n-2, n-1); D.add_arc(n-1, n-3);
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (i == 0 && j >= n - 3) continue;
                if (i >= n - 3 && j >= n - 3) continue;
                if (rng() % 2) D.add_arc(i, j); else D.add_arc(j, i);
            }
            int cur = D.count_indom() * 10 + D.valid_lifts(0);
            for (int step = 0; step < 2000; step++) {
                Digraph E = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int act = rng() % 3;
                if (act == 0) { // flip
                    if (E.out[u] & (1u << v)) { E.rem_arc(u, v); E.add_arc(v, u); }
                    else if (E.out[v] & (1u << u)) { E.rem_arc(v, u); E.add_arc(u, v); }
                    else E.add_arc(u, v);
                } else if (act == 1) { // remove
                    E.rem_arc(u, v); E.rem_arc(v, u);
                    if (!E.is_alpha2()) continue;
                } else { // add
                    E.rem_arc(v, u); E.add_arc(u, v);
                }
                int nv = E.count_indom() * 10 + E.valid_lifts(0);
                double T = 2.0 * (1.0 - (double)step / 2000.0) + 0.05;
                if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / T)) {
                    D = E; cur = nv;
                }
                if (cur == 0) {
                    found = true;
                    auto f1m = D.f1m_alpha2();
                    vector<uint32_t> fcovs;
                    bool has0 = false;
                    for (uint32_t q : f1m) {
                        if (q & 1u) has0 = true;
                        fcovs.push_back(D.nplus_closed(q));
                    }
                    int blocked_cnt = 0;
                    for (int x = 0; x < n; x++) if (D.valid_lifts(x) == 0) blocked_cnt++;
                    cout << "FOUND in-domination-free alpha=2 with valid_lifts(0)=0 at n=" << n
                         << "! |F1M|=" << f1m.size() << " has0_in_F1M=" << has0
                         << " blocked_verts=" << blocked_cnt
                         << " F1M_handshaking=" << has_handshaking_assignment(n, fcovs) << "\n";
                    break;
                }
            }
        }
        if (!found) cout << "n=" << n << ": NOT found.\n";
    }
    return 0;
}
