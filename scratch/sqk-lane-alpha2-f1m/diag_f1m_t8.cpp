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
    mt19937 rng(2026);
    cout << "=== Attack 1: C_3 heavy {0,1,2} with f=(1/3,1/3,1/3,0..0), minimize max_{Q in F1M} f(N^+[Q]) ===\n";
    for (int n : {12, 13, 14, 15}) {
        int best_cov = 3;
        for (int rep = 0; rep < 30; rep++) {
            Digraph D(n);
            D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
            D.add_arc(3, 4); D.add_arc(4, 5); D.add_arc(5, 3);
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                if (i < 3 && j < 3) continue;
                if (i >= 3 && i < 6 && j >= 3 && j < 6) continue;
                if (i < 3 && j >= 3 && j < 6) continue;
                int r = rng() % 3;
                if (r == 0) D.add_arc(i, j);
                else if (r == 1) D.add_arc(j, i);
            }
            auto eval = [&](const Digraph& G) -> pair<int, int> {
                for (int v = 0; v < n; v++) if (__builtin_popcount(G.nonadj(v)) > 10) return {3, 100};
                auto f1m = G.compute_f1m();
                if (f1m.empty()) return {0, 0};
                int mx = 0, cnt_ge2 = 0;
                for (uint32_t q : f1m) {
                    uint32_t c = G.nplus_closed(q) & 7u;
                    int pc = __builtin_popcount(c);
                    mx = max(mx, pc);
                    if (pc >= 2) cnt_ge2++;
                }
                return {mx, cnt_ge2};
            };
            auto [cur_mx, cur_cnt] = eval(D);
            for (int step = 0; step < 600; step++) {
                Digraph E = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (u < 3 && v < 3) continue;
                int act = rng() % 3;
                E.rem_arc(u, v); E.rem_arc(v, u);
                if (act == 0) E.add_arc(u, v);
                else if (act == 1) E.add_arc(v, u);
                auto [nmx, ncnt] = eval(E);
                int cur_score = cur_mx * 1000 + cur_cnt;
                int new_score = nmx * 1000 + ncnt;
                double T = 10.0 * (1.0 - (double)step / 600.0) + 0.1;
                if (new_score <= cur_score || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_score - new_score) / T)) {
                    D = E; cur_mx = nmx; cur_cnt = ncnt;
                }
                if (cur_mx <= 1) {
                    cout << "!!! FOUND REFUTATION OF F1M(D) WLQK & QLQK ON n=" << n << " !!! max_cov=" << cur_mx << "/3\n";
                    for (int i = 0; i < n; i++) {
                        cout << "  " << i << ":";
                        for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                        cout << "\n";
                    }
                    return 0;
                }
                best_cov = min(best_cov, cur_mx);
            }
        }
        cout << "  n=" << n << " best max_cov=" << best_cov << "/3\n";
    }

    cout << "\n=== Attack 2: T_8 + 6 gadget verts (n=14), SA on gadget arcs to beat RHS ===\n";
    Digraph T8(8);
    vector<double> f8;
    double best_gap = 0;
    for (int trial = 0; trial < 15000; trial++) {
        Digraph T(8);
        for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) {
            if (rng() % 2) T.add_arc(i, j); else T.add_arc(j, i);
        }
        if (!T.is_qk_sub(1u << 0, 255)) continue;
        vector<uint32_t> covs;
        for (int v = 1; v < 8; v++) if (T.is_qk_sub(1u << v, 255)) covs.push_back(T.nplus_closed(1u << v));
        for (int w = 0; w < 50; w++) {
            vector<double> f(8);
            double s = 0;
            for (int i = 0; i < 8; i++) { f[i] = (rng() % 4); s += f[i]; }
            if (s == 0) continue;
            for (int i = 0; i < 8; i++) f[i] /= s;
            double l2 = 0; for (double x : f) l2 += x * x;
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
    cout << "Best T_8 gap: RHS=" << rhs_8 << " max_without_0=" << (rhs_8 - best_gap) << " gap=" << best_gap << "\n";
    cout << "f8:"; for (double x : f8) cout << " " << x; cout << "\n";
    cout << "N^+(0) in T_8:"; for (int i = 1; i < 8; i++) if (T8.out[0] & (1u << i)) cout << " " << i << "(f=" << f8[i] << ")"; cout << "\n";

    double global_best = 1e9;
    for (int rep = 0; rep < 30; rep++) {
        Digraph D(14);
        for (int i = 0; i < 8; i++) for (int j = 0; j < 8; j++) if (T8.out[i] & (1u << j)) D.add_arc(i, j);
        D.add_arc(11, 12); D.add_arc(12, 13); D.add_arc(13, 11);
        for (int i = 0; i < 3; i++) { D.add_arc(8+i, 0); D.add_arc(11+i, 8+i); }
        for (int i = 0; i < 14; i++) for (int j = max(i + 1, 8); j < 14; j++) {
            if (i == 0 && j >= 8) continue;
            if (i >= 8 && i < 11 && j >= 11) continue;
            if (i >= 11 && j >= 11) continue;
            int r = rng() % 3;
            if (r == 0) D.add_arc(i, j);
            else if (r == 1) D.add_arc(j, i);
        }
        auto eval = [&](const Digraph& G) -> double {
            for (int v = 0; v < 14; v++) if (__builtin_popcount(G.nonadj(v)) > 8) return 2.0;
            auto f1m = G.compute_f1m();
            if (f1m.empty()) return 0.0;
            double mx = 0;
            int cnt_bad = 0;
            for (uint32_t q : f1m) {
                uint32_t c = G.nplus_closed(q);
                double s = 0;
                for (int i = 0; i < 8; i++) if (c & (1u << i)) s += f8[i];
                mx = max(mx, s);
                if (s >= rhs_8 - 1e-9) cnt_bad++;
            }
            return mx + 0.002 * cnt_bad;
        };
        double cur = eval(D);
        for (int step = 0; step < 500; step++) {
            Digraph E = D;
            int u = rng() % 14, v = 8 + rng() % 6;
            if (u == v) continue;
            E.rem_arc(u, v); E.rem_arc(v, u);
            int act = rng() % 4;
            if (act == 0) E.add_arc(u, v);
            else if (act == 1) E.add_arc(v, u);
            else if (act == 3) { E.add_arc(u, v); E.add_arc(v, u); }
            double nv = eval(E);
            double T = 0.05 * (1.0 - (double)step / 500.0) + 1e-4;
            if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / T)) {
                D = E; cur = nv;
            }
            if (cur < rhs_8 - 1e-4) {
                cout << "!!! REFUTED F1M(D) QUADRATIC LQK ON n=14 !!! max=" << cur << " < RHS=" << rhs_8 << "\n";
                for (int i = 0; i < 14; i++) {
                    cout << "  " << i << ":";
                    for (int j = 0; j < 14; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                    cout << "\n";
                }
                return 0;
            }
            global_best = min(global_best, cur);
        }
    }
    cout << "Attack 2 global_best=" << global_best << " (RHS=" << rhs_8 << ")\n";
    return 0;
}
