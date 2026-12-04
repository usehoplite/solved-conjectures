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
    bool has_source() const {
        for (int v = 0; v < n; v++) if (in[v] == 0) return true;
        return false;
    }
    bool has_indom() const {
        for (int w = 0; w < n; w++)
            for (int v = 0; v < n; v++) if (out[w] & (1u << v))
                if ((in[w] & ~in[v]) == 0) return true;
        return false;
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

bool has_handshaking_assignment(int n, const vector<uint32_t>& covs) {
    vector<vector<uint32_t>> cand(n);
    for (uint32_t c : covs)
        for (int v = 0; v < n; v++) if (c & (1u << v)) cand[v].push_back(c);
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
            for (int u = 0; u < v; u++) {
                if (!(c & (1u << u)) && !(chosen[u] & (1u << v))) { ok = false; break; }
            }
            if (ok) {
                chosen[v] = c;
                if (dfs(v + 1)) return true;
            }
        }
        return false;
    };
    return dfs(0);
}

// Part 1: Test the exact Bipartite Case 2 trap: b -> T_b (= C_3) -> t_0 -> u in A_src!
void test_bipartite_trap() {
    cout << "=== Part 1: Testing Bipartite Case 2 Trap (b -> C_3 -> t_0 -> u in A_src) ===\n";
    // Vertices: A = {0(u), 1, 2}, B = {3(b), 4, 5}, T = {6,7,8 (C_3), 9(t_0)} -> n=10
    mt19937 rng(101);
    int tested = 0, hs_all_fail = 0, hs_spec_fail = 0;
    for (int trial = 0; trial < 50000; trial++) {
        int n = 10;
        Digraph D(n);
        // u=0 in A_src -> 3
        D.add_arc(0, 3);
        // 1,2 in A, 3,4,5 in B: ensure 1,2 have in-neighbors in B so only 0 is in A_src
        D.add_arc(4, 1); D.add_arc(5, 2);
        for (int a = 1; a < 3; a++) for (int b = 3; b < 6; b++) {
            int r = rng() % 3;
            if (r == 0) D.add_arc(a, b);
            else if (r == 1) D.add_arc(b, a);
        }
        // T = {6,7,8,9}: 6->7->8->6, and {6,7,8} -> 9
        D.add_arc(6, 7); D.add_arc(7, 8); D.add_arc(8, 6);
        D.add_arc(6, 9); D.add_arc(7, 9); D.add_arc(8, 9);
        // 3(b) -> 6,7,8; 9(t_0) -> 0(u)
        D.add_arc(3, 6); D.add_arc(3, 7); D.add_arc(3, 8);
        D.add_arc(9, 0);
        // Random other arcs between S and T, keeping 0 not in N^{++}[B] (so no {6,7,8}->0, no B->9)
        for (int s = 0; s < 6; s++) for (int t = 6; t < 10; t++) {
            if (s == 3 && t < 9) continue;
            if (s == 0 && t == 9) continue;
            if (s >= 3 && t == 9) { if (rng() % 2) D.add_arc(t, s); continue; } // no B -> 9
            if (s == 0 && t < 9) { if (rng() % 2) D.add_arc(s, t); continue; } // no {6,7,8} -> 0
            int r = rng() % 3;
            if (r == 0) D.add_arc(s, t);
            else if (r == 1) D.add_arc(t, s);
        }
        if (D.has_source() || D.has_indom()) continue;
        uint32_t B = (1u<<3)|(1u<<4)|(1u<<5);
        uint32_t nppB = D.nplus_closed(D.nplus_closed(B));
        if ((nppB & 1u) != 0) continue; // ensure 0 not in N^{++}[B]
        uint32_t T = (1u<<6)|(1u<<7)|(1u<<8)|(1u<<9);
        if ((nppB & T) != T) continue; // Case 2

        tested++;
        vector<uint32_t> all_covs, spec_covs;
        for (uint32_t m = 1; m < (1u << n); m++) {
            if (!D.is_qk_sub(m, (1u<<n)-1)) continue;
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
                cout << "TRAP BROKE SPEC HANDSHAKING (ok_all=" << ok_all << ")!\n";
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << " ->";
                    for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                    cout << "\n";
                }
            }
        }
    }
    cout << "Bipartite Trap tested=" << tested << " hs_all_fail=" << hs_all_fail << " hs_spec_fail=" << hs_spec_fail << "\n";
}

// Part 2: Larger test of alpha(D)<=2 in-domination-free handshaking!
void test_alpha2_hs() {
    cout << "\n=== Part 2: Testing alpha(D)<=2 in-domination-free handshaking ===\n";
    mt19937 rng(202);
    int tested = 0, hs_fail = 0, hs_f1m_fail = 0;
    for (int n : {7, 8, 9, 10, 11}) {
        int cnt = 0;
        for (int trial = 0; trial < 15000 && cnt < 200; trial++) {
            Digraph D(n);
            vector<vector<int>> nonedge(n, vector<int>(n, 0));
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
            shuffle(pairs.begin(), pairs.end(), rng);
            double p_non = uniform_real_distribution<double>(0.4, 0.95)(rng);
            for (auto [u, v] : pairs) {
                bool tri = false;
                for (int w = 0; w < n; w++) if (nonedge[u][w] && nonedge[v][w]) { tri = true; break; }
                if (!tri && uniform_real_distribution<double>(0, 1)(rng) < p_non) nonedge[u][v] = nonedge[v][u] = 1;
            }
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (!nonedge[i][j]) {
                if (rng() % 2) D.add_arc(i, j); else D.add_arc(j, i);
            }
            if (D.has_indom()) continue;
            cnt++; tested++;
            uint32_t all = (1u << n) - 1;
            vector<uint32_t> qcovs, fcovs;
            for (int v = 0; v < n; v++) if (D.is_qk_sub(1u << v, all)) qcovs.push_back(D.nplus_closed(1u << v));
            for (int u = 0; u < n; u++) {
                uint32_t mu = D.nonadj(u);
                for (int v = u + 1; v < n; v++) if (mu & (1u << v)) {
                    uint32_t m = (1u << u) | (1u << v);
                    if (D.is_qk_sub(m, all)) qcovs.push_back(D.nplus_closed(m));
                }
            }
            auto f1m = D.compute_f1m();
            for (uint32_t q : f1m) fcovs.push_back(D.nplus_closed(q));
            if (!has_handshaking_assignment(n, qcovs)) {
                hs_fail++;
                if (hs_fail <= 2) {
                    cout << "ALPHA2 Q(D) HANDSHAKING FAILED n=" << n << "!\n";
                    for (int i = 0; i < n; i++) {
                        cout << "  " << i << " ->";
                        for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                        cout << "\n";
                    }
                }
            }
            if (!has_handshaking_assignment(n, fcovs)) {
                hs_f1m_fail++;
                if (hs_f1m_fail <= 2) {
                    cout << "ALPHA2 F1M(D) HANDSHAKING FAILED n=" << n << "!\n";
                }
            }
        }
    }
    cout << "alpha(D)<=2 indom_free tested=" << tested << " Q_hs_fail=" << hs_fail << " F1M_hs_fail=" << hs_f1m_fail << "\n";
}

// Part 3: Corrected T_8 + (W, C_3) attack on F1M(D) QLQK (with all-king T_8 and ||f||_2^2 < 0.5)!
void test_t8_corrected() {
    cout << "\n=== Part 3: Corrected T_8 (all-king) + C_3 gadget attack on F1M(D) QLQK ===\n";
    mt19937 rng(303);
    Digraph T8(8);
    vector<double> f8;
    double best_gap = 0;
    for (int trial = 0; trial < 30000; trial++) {
        Digraph T(8);
        for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) {
            if (rng() % 2) T.add_arc(i, j); else T.add_arc(j, i);
        }
        // Require ALL 8 vertices are kings (so removing 0 is a genuine non-trivial QLQK failure!)
        bool all_kings = true;
        for (int v = 0; v < 8; v++) if (!T.is_qk_sub(1u << v, 255)) { all_kings = false; break; }
        if (!all_kings) continue;
        vector<uint32_t> covs;
        for (int v = 1; v < 8; v++) covs.push_back(T.nplus_closed(1u << v));
        for (int w = 0; w < 60; w++) {
            vector<double> f(8);
            double s = 0;
            for (int i = 0; i < 8; i++) { f[i] = (rng() % 4); s += f[i]; }
            if (s == 0) continue;
            for (int i = 0; i < 8; i++) f[i] /= s;
            double l2 = 0; for (double x : f) l2 += x * x;
            if (l2 > 0.4) continue;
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
    cout << "All-king T_8: RHS=" << rhs_8 << " max_without_0=" << (rhs_8 - best_gap) << " gap=" << best_gap << "\n";
    cout << "f8:"; for (double x : f8) cout << " " << x; cout << "\n";

    // Now SA on D(14) = T_8 + 6 gadget vertices, minimizing max_{Q in F1M} f8(N^+[Q])!
    double global_best = 1e9;
    Digraph bestD(14);
    for (int rep = 0; rep < 40; rep++) {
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
            for (int v = 0; v < 14; v++) if (__builtin_popcount(G.nonadj(v)) > 7) return 2.0;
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
        for (int step = 0; step < 600; step++) {
            Digraph E = D;
            int u = rng() % 14, v = 8 + rng() % 6;
            if (u == v) continue;
            E.rem_arc(u, v); E.rem_arc(v, u);
            int act = rng() % 4;
            if (act == 0) E.add_arc(u, v);
            else if (act == 1) E.add_arc(v, u);
            else if (act == 3) { E.add_arc(u, v); E.add_arc(v, u); }
            double nv = eval(E);
            double T = 0.04 * (1.0 - (double)step / 600.0) + 1e-4;
            if (nv <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nv) / T)) {
                D = E; cur = nv;
            }
            if (cur < global_best) { global_best = cur; bestD = D; }
            if (cur < rhs_8 - 1e-4) {
                cout << "!!! REFUTED F1M(D) QUADRATIC LQK ON n=14 !!! max=" << cur << " < RHS=" << rhs_8 << "\n";
                for (int i = 0; i < 14; i++) {
                    cout << "  " << i << ":";
                    for (int j = 0; j < 14; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                    cout << "\n";
                }
                return;
            }
        }
    }
    cout << "Corrected T_8 global_best=" << global_best << " (RHS=" << rhs_8 << ")\n";
    auto f1m = bestD.compute_f1m();
    cout << "Best D |F1M|=" << f1m.size() << "; QKs in F1M with cov >= RHS:\n";
    for (uint32_t q : f1m) {
        uint32_t c = bestD.nplus_closed(q);
        double s = 0;
        for (int i = 0; i < 8; i++) if (c & (1u << i)) s += f8[i];
        if (s >= rhs_8 - 1e-9) {
            cout << "  Q={";
            for (int i = 0; i < 14; i++) if (q & (1u << i)) cout << i << ",";
            cout << "} cov=" << s << "\n";
        }
    }
}

int main() {
    test_bipartite_trap();
    test_alpha2_hs();
    test_t8_corrected();
    return 0;
}
