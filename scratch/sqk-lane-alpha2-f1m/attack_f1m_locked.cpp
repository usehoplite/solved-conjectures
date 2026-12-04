#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    uint32_t nonadj(int v) const {
        uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1);
        return all & ~(out[v] | in[v] | (1u << v));
    }
    uint32_t nplus_closed(uint32_t mask) const {
        uint32_t res = mask;
        for (int u = 0; u < n; u++) if (mask & (1u << u)) res |= out[u];
        return res;
    }
    bool is_qk_sub(uint32_t mask, uint32_t sub) const {
        if ((mask & sub) != mask) return false;
        for (int u = 0; u < n; u++) if (mask & (1u << u)) if (out[u] & mask) return false;
        uint32_t d1 = mask;
        for (int u = 0; u < n; u++) if (mask & (1u << u)) d1 |= (out[u] & sub);
        uint32_t d2 = d1;
        for (int u = 0; u < n; u++) if (d1 & (1u << u)) d2 |= (out[u] & sub);
        return d2 == sub;
    }
    vector<uint32_t> qks_of_sub(uint32_t sub) const {
        vector<int> verts;
        for (int i = 0; i < n; i++) if (sub & (1u << i)) verts.push_back(i);
        vector<uint32_t> res;
        int m = verts.size();
        if (m == 0) { res.push_back(0); return res; }
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbidden) {
            if (idx == m) {
                if (cur != 0 && is_qk_sub(cur, sub)) res.push_back(cur);
                return;
            }
            int v = verts[idx];
            dfs(idx + 1, cur, forbidden);
            if (!(forbidden & (1u << v))) {
                dfs(idx + 1, cur | (1u << v), forbidden | out[v] | in[v]);
            }
        };
        dfs(0, 0, 0);
        return res;
    }
    vector<uint32_t> compute_f1m() const {
        uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1);
        set<uint32_t> res;
        for (int v = 0; v < n; v++) {
            uint32_t mv = nonadj(v);
            auto qm = qks_of_sub(mv);
            for (uint32_t q : qm) {
                uint32_t cand = (1u << v) | q;
                if (is_qk_sub(cand, all)) res.insert(cand);
            }
        }
        return vector<uint32_t>(res.begin(), res.end());
    }
};

int main() {
    mt19937 rng(7777);

    // Attack A: Minimal 2-weight refutation! f(0)=1/2, f(1)=1/2 (RHS = 3/4), 0 -> 1.
    // We want EVERY Q in F1M(D) to cover AT MOST ONE of {0, 1} (so max = 1/2 < 3/4)!
    // Lock: 0 -> 1; W = {2,3,4} -> 0; C = {5,6,7} (C_3: 5->6->7->5), 0 non-adj to C;
    // c_i -> w_i (5->2, 6->3, 7->4), no other C->W arcs, no 1->W arcs!
    // Add extra vertices 8..n-1 (n = 9, 10, 11, 12) to block 1 or prevent {1, w_i} or w_i->1!
    cout << "=== Attack A: f=(1/2, 1/2, 0..0) on 0->1 (RHS=3/4), locked C_3-block on 0 ===\n";
    for (int n : {8, 9, 10, 11, 12}) {
        int best_both = 1e9;
        for (int rep = 0; rep < 40; rep++) {
            Digraph D(n);
            D.add_arc(0, 1);
            D.add_arc(5, 6); D.add_arc(6, 7); D.add_arc(7, 5);
            for (int i = 0; i < 3; i++) {
                D.add_arc(2 + i, 0);
                D.add_arc(5 + i, 2 + i);
            }
            // Random other arcs, respecting lock:
            // - 0 adj to all except {5,6,7}; for v >= 8, either 0->v or v->0
            // - no arc from N^+(0) to {2,3,4}
            // - no arc from {5,6,7} to {2,3,4} except 5->2, 6->3, 7->4
            for (int v = 8; v < n; v++) {
                if (rng() % 2) D.add_arc(0, v); else D.add_arc(v, 0);
            }
            for (int i = 1; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (i >= 5 && i <= 7 && j >= 5 && j <= 7) continue;
                if (i >= 2 && i <= 4 && j >= 5 && j <= 7) {
                    if (j - i != 3 && (rng() % 2)) D.add_arc(i, j); // only W -> C allowed
                    continue;
                }
                int r = rng() % 3;
                if (r == 0) D.add_arc(i, j);
                else if (r == 1) D.add_arc(j, i);
            }
            // Remove any N^+(0) -> W arcs
            for (int x = 1; x < n; x++) if (D.out[0] & (1u << x)) {
                for (int w = 2; w <= 4; w++) D.rem_arc(x, w);
            }

            auto eval = [&](const Digraph& G) -> int {
                for (int v = 0; v < n; v++) if (__builtin_popcount(G.nonadj(v)) > 7) return 1000;
                auto f1m = G.compute_f1m();
                if (f1m.empty()) return -1;
                int both = 0;
                for (uint32_t q : f1m) {
                    uint32_t c = G.nplus_closed(q);
                    if ((c & 3u) == 3u) both++;
                }
                return both;
            };
            int cur = eval(D);
            for (int step = 0; step < 800; step++) {
                Digraph E = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (u > v) swap(u, v);
                // Keep lock
                if (u == 0 && v <= 7) continue;
                if (u >= 5 && u <= 7 && v >= 5 && v <= 7) continue;
                if (u >= 2 && u <= 4 && v >= 5 && v <= 7) {
                    if (v - u == 3) continue; // keep c_i -> w_i
                    // toggle w_i -> c_j
                    if (E.out[u] & (1u << v)) E.rem_arc(u, v); else E.add_arc(u, v);
                } else if (u == 0 && v >= 8) {
                    // flip 0->v vs v->0
                    if (E.out[0] & (1u << v)) { E.rem_arc(0, v); E.add_arc(v, 0); }
                    else { E.rem_arc(v, 0); E.add_arc(0, v); for (int w = 2; w <= 4; w++) E.rem_arc(v, w); }
                } else {
                    E.rem_arc(u, v); E.rem_arc(v, u);
                    int act = rng() % 3;
                    if (act == 0) E.add_arc(u, v);
                    else if (act == 1) E.add_arc(v, u);
                    // enforce no N^+(0) -> W
                    if (v >= 2 && v <= 4 && (E.out[0] & (1u << u))) E.rem_arc(u, v);
                    if (u >= 2 && u <= 4 && (E.out[0] & (1u << v))) E.rem_arc(v, u);
                }
                int nv = eval(E);
                double T = 3.0 * (1.0 - (double)step / 800.0) + 0.05;
                if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / T)) {
                    D = E; cur = nv;
                }
                best_both = min(best_both, cur);
                if (cur <= 0) {
                    cout << "!!! REFUTED F1M(D) QUADRATIC LQK ON n=" << n << " (both=" << cur << ") !!!\n";
                    cout << "f = (1/2, 1/2, 0, ..., 0), RHS = 3/4, max F1M = " << (cur == -1 ? "EMPTY!" : "<= 1/2") << "\n";
                    for (int i = 0; i < n; i++) {
                        cout << "  " << i << ":";
                        for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                        cout << "\n";
                    }
                    return 0;
                }
            }
        }
        cout << "  n=" << n << " best_both=" << best_both << "\n";
    }

    // Attack B: 3-vertex support {0, 1, 2} (0->1->2->0) with f=(1/3,1/3,1/3), RHS=2/3,
    // OR 3-vertex tournament {0,1,2} (0->1, 0->2, 1->2) with f=(1/2, 1/3, 1/6) (RHS=25/36),
    // where 0 is locked-blocked from F1M(D)!
    cout << "\n=== Attack B: Locked T_3 = {0->1, 0->2, 1->2} with f=(3,2,1)/6 (RHS=25/36), max without {0,1,2} or {0,1} ===\n";
    // Note: {1,2} covers 1/2 < 25/36! {0,2} covers 2/3 < 25/36! ONLY covering {0,1} (5/6) or {0,1,2} (1) beats 25/36!
    // Wait: that's the EXACT same condition as covering BOTH {0, 1}!!
    // So instead try f=(1/3, 1/3, 1/3) on 0->1->2->0, OR T_5 / T_8 with locked 0-block!
    Digraph T8(8);
    vector<double> f8;
    double best_gap = 0;
    for (int trial = 0; trial < 20000; trial++) {
        Digraph T(8);
        for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) {
            if (rng() % 2) T.add_arc(i, j); else T.add_arc(j, i);
        }
        bool all_kings = true;
        for (int v = 0; v < 8; v++) if (!T.is_qk_sub(1u << v, 255)) { all_kings = false; break; }
        if (!all_kings) continue;
        vector<uint32_t> covs;
        for (int v = 1; v < 8; v++) covs.push_back(T.nplus_closed(1u << v));
        for (int w = 0; w < 50; w++) {
            vector<double> f(8);
            double s = 0;
            for (int i = 0; i < 8; i++) { f[i] = (rng() % 4); s += f[i]; }
            if (s == 0) continue;
            for (int i = 0; i < 8; i++) f[i] /= s;
            double l2 = 0; for (double x : f) l2 += x * x;
            if (l2 > 0.35) continue;
            double mx = 0;
            for (uint32_t c : covs) {
                double cs = 0;
                for (int i = 0; i < 8; i++) if (c & (1u << i)) cs += f[i];
                mx = max(mx, cs);
            }
            double gap = (0.5 + 0.5 * l2) - mx;
            if (gap > best_gap) { best_gap = gap; T8 = T; f8 = f; }
        }
    }
    double l2_8 = 0; for (double x : f8) l2_8 += x * x;
    double rhs_8 = 0.5 + 0.5 * l2_8;
    cout << "T_8 (l2=" << l2_8 << "): RHS=" << rhs_8 << " max_without_0=" << (rhs_8 - best_gap) << "\n";
    cout << "f8:"; for (double x : f8) cout << " " << x; cout << "\n";
    double best_mx = 1e9;
    for (int rep = 0; rep < 40; rep++) {
        Digraph D(14);
        for (int i = 0; i < 8; i++) for (int j = 0; j < 8; j++) if (T8.out[i] & (1u << j)) D.add_arc(i, j);
        D.add_arc(11, 12); D.add_arc(12, 13); D.add_arc(13, 11);
        for (int i = 0; i < 3; i++) { D.add_arc(8 + i, 0); D.add_arc(11 + i, 8 + i); }
        for (int x = 1; x < 8; x++) {
            for (int i = 0; i < 3; i++) {
                if (!(T8.out[0] & (1u << x))) {
                    if (rng() % 3 != 0) D.add_arc(x, 8 + i);
                }
                if (rng() % 3 != 0) D.add_arc(x, 11 + i);
            }
        }
        auto eval = [&](const Digraph& G) -> double {
            for (int v = 0; v < 14; v++) if (__builtin_popcount(G.nonadj(v)) > 7) return 2.0;
            auto f1m = G.compute_f1m();
            if (f1m.empty()) return 0.0;
            double mx = 0; int bad = 0;
            for (uint32_t q : f1m) {
                uint32_t c = G.nplus_closed(q);
                double s = 0;
                for (int i = 0; i < 8; i++) if (c & (1u << i)) s += f8[i];
                mx = max(mx, s);
                if (s >= rhs_8 - 1e-9) bad++;
            }
            return mx + 0.005 * bad;
        };
        double cur = eval(D);
        for (int step = 0; step < 600; step++) {
            Digraph E = D;
            int u = 1 + rng() % 13, v = 8 + rng() % 6;
            if (u == v) continue;
            if (u > v) swap(u, v);
            if (u >= 11 && v >= 11) continue;
            if (u >= 8 && u <= 10 && v >= 11) {
                if (v - u == 3) continue;
                if (E.out[u] & (1u << v)) E.rem_arc(u, v); else E.add_arc(u, v);
            } else {
                E.rem_arc(u, v); E.rem_arc(v, u);
                int act = rng() % 3;
                if (act == 0) E.add_arc(u, v);
                else if (act == 1) E.add_arc(v, u);
                // enforce no N^+(0) -> W
                if (u < 8 && v >= 8 && v <= 10 && (T8.out[0] & (1u << u))) E.rem_arc(u, v);
            }
            double nv = eval(E);
            double T = 0.04 * (1.0 - (double)step / 600.0) + 1e-4;
            if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / T)) {
                D = E; cur = nv;
            }
            best_mx = min(best_mx, cur);
            if (cur < rhs_8 - 1e-4) {
                cout << "!!! REFUTED F1M(D) QUADRATIC LQK ON LOCKED T_8+GADGET (n=14) !!! max=" << cur << " < RHS=" << rhs_8 << "\n";
                for (int i = 0; i < 14; i++) {
                    cout << "  " << i << ":";
                    for (int j = 0; j < 14; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                    cout << "\n";
                }
                return 0;
            }
        }
    }
    cout << "Attack B best_mx=" << best_mx << " (RHS=" << rhs_8 << ")\n";
    return 0;
}
