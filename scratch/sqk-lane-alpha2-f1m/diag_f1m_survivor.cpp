#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    uint32_t nonadj(int v) const { return ((1u << n) - 1) & ~(out[v] | in[v] | (1u << v)); }
    uint32_t nplus_closed(uint32_t m) const {
        uint32_t r = m; for (int u = 0; u < n; u++) if (m & (1u << u)) r |= out[u]; return r;
    }
    bool is_qk_sub(uint32_t mask, uint32_t sub) const {
        if ((mask & sub) != mask) return false;
        for (int u = 0; u < n; u++) if ((mask & (1u << u)) && (out[u] & mask)) return false;
        uint32_t d1 = mask; for (int u = 0; u < n; u++) if (mask & (1u << u)) d1 |= (out[u] & sub);
        uint32_t d2 = d1; for (int u = 0; u < n; u++) if (d1 & (1u << u)) d2 |= (out[u] & sub);
        return d2 == sub;
    }
    vector<uint32_t> qks_of_sub(uint32_t sub) const {
        vector<int> verts;
        for (int i = 0; i < n; i++) if (sub & (1u << i)) verts.push_back(i);
        vector<uint32_t> res;
        int m = verts.size();
        if (m == 0) { res.push_back(0); return res; }
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbidden) {
            if (idx == m) { if (cur != 0 && is_qk_sub(cur, sub)) res.push_back(cur); return; }
            int v = verts[idx];
            dfs(idx + 1, cur, forbidden);
            if (!(forbidden & (1u << v))) dfs(idx + 1, cur | (1u << v), forbidden | out[v] | in[v]);
        };
        dfs(0, 0, 0);
        return res;
    }
    vector<uint32_t> compute_f1m() const {
        uint32_t all = (1u << n) - 1;
        set<uint32_t> res;
        for (int v = 0; v < n; v++) {
            uint32_t mv = nonadj(v);
            for (uint32_t q : qks_of_sub(mv)) {
                uint32_t cand = (1u << v) | q;
                if (is_qk_sub(cand, all)) res.insert(cand);
            }
        }
        return vector<uint32_t>(res.begin(), res.end());
    }
};

int main() {
    // Test: 11-vertex oriented T_5 + C_3-like gadget (n=10..12) where 0->1, f=(1/2, 1/2),
    // print what the 1 surviving QK is in Attack A!
    mt19937 rng(4242);
    int n = 10;
    Digraph bestD(n);
    int best_both = 1e9;
    for (int rep = 0; rep < 30; rep++) {
        Digraph D(n);
        D.add_arc(0, 1);
        D.add_arc(5, 6); D.add_arc(6, 7); D.add_arc(7, 5);
        for (int i = 0; i < 3; i++) { D.add_arc(2 + i, 0); D.add_arc(5 + i, 2 + i); }
        for (int v = 8; v < n; v++) if (rng() % 2) D.add_arc(0, v); else D.add_arc(v, 0);
        for (int i = 1; i < n; i++) for (int j = i + 1; j < n; j++) {
            if (i >= 5 && i <= 7 && j >= 5 && j <= 7) continue;
            if (i >= 2 && i <= 4 && j >= 5 && j <= 7) {
                if (j - i != 3 && (rng() % 2)) D.add_arc(i, j);
                continue;
            }
            int r = rng() % 3;
            if (r == 0) D.add_arc(i, j); else if (r == 1) D.add_arc(j, i);
        }
        for (int x = 1; x < n; x++) if (D.out[0] & (1u << x))
            for (int w = 2; w <= 4; w++) D.rem_arc(x, w);

        auto eval = [&](const Digraph& G) -> int {
            for (int v = 0; v < n; v++) if (__builtin_popcount(G.nonadj(v)) > 6) return 1000;
            auto f1m = G.compute_f1m();
            if (f1m.empty()) return -1;
            int both = 0;
            for (uint32_t q : f1m) if ((G.nplus_closed(q) & 3u) == 3u) both++;
            return both;
        };
        int cur = eval(D);
        for (int step = 0; step < 500; step++) {
            Digraph E = D;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (u > v) swap(u, v);
            if (u == 0 && v <= 7) continue;
            if (u >= 5 && u <= 7 && v >= 5 && v <= 7) continue;
            if (u >= 2 && u <= 4 && v >= 5 && v <= 7) {
                if (v - u == 3) continue;
                if (E.out[u] & (1u << v)) E.rem_arc(u, v); else E.add_arc(u, v);
            } else if (u == 0 && v >= 8) {
                if (E.out[0] & (1u << v)) { E.rem_arc(0, v); E.add_arc(v, 0); }
                else { E.rem_arc(v, 0); E.add_arc(0, v); for (int w = 2; w <= 4; w++) E.rem_arc(v, w); }
            } else {
                E.rem_arc(u, v); E.rem_arc(v, u);
                int act = rng() % 3;
                if (act == 0) E.add_arc(u, v); else if (act == 1) E.add_arc(v, u);
                if (v >= 2 && v <= 4 && (E.out[0] & (1u << u))) E.rem_arc(u, v);
                if (u >= 2 && u <= 4 && (E.out[0] & (1u << v))) E.rem_arc(v, u);
            }
            int nv = eval(E);
            if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / 0.5)) {
                D = E; cur = nv;
            }
            if (cur < best_both) { best_both = cur; bestD = D; }
        }
    }
    cout << "n=10 best_both=" << best_both << "\n";
    auto f1m = bestD.compute_f1m();
    for (uint32_t q : f1m) if ((bestD.nplus_closed(q) & 3u) == 3u) {
        cout << "  Surviving Q={";
        for (int i = 0; i < n; i++) if (q & (1u << i)) cout << i << ",";
        cout << "} cov={";
        uint32_t c = bestD.nplus_closed(q);
        for (int i = 0; i < n; i++) if (c & (1u << i)) cout << i << ",";
        cout << "}\n";
    }
    for (int i = 0; i < n; i++) {
        cout << "  " << i << " ->";
        for (int j = 0; j < n; j++) if (bestD.out[i] & (1u << j)) cout << " " << j;
        cout << "\n";
    }
    return 0;
}
