#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32], in[32];
    int col[32];
    u32 all_mask;
    void init(int n_) {
        n = n_;
        all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = 0; }
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
    }
    void toggle_arc(int u, int v) {
        if (u == v) return;
        out[u] ^= (1u << v); in[v] ^= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 Nplus(u32 S) const {
        u32 res = 0;
        for (u32 m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    u32 Nplus_closed(u32 S) const { return S | Nplus(S); }
};

void enum_qks(const Digraph& D, vector<u32>& qks, bool all_not_just_min, int limit = 8192) {
    qks.clear();
    function<void(u32, u32)> ext = [&](u32 Q, u32 avail) {
        if ((int)qks.size() >= limit) return;
        qks.push_back(Q);
        if (!all_not_just_min) return;
        u32 cur = avail;
        while (cur) {
            int u = __builtin_ctz(cur);
            cur &= ~(1u << u);
            ext(Q | (1u << u), cur & ~((1u << u) | D.out[u] | D.in[u]));
        }
    };
    function<void(u32, u32, u32)> dfs = [&](u32 Q, u32 dom1, u32 avail) {
        if ((int)qks.size() >= limit) return;
        u32 dom2 = dom1 | D.Nplus(dom1);
        if (dom2 == D.all_mask) { ext(Q, avail); return; }
        u32 uncov = D.all_mask & ~dom2;
        u32 best_cands = 0; int best_cnt = 1e9;
        for (u32 m = uncov; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            u32 reach = (1u << v) | D.in[v];
            for (u32 w = D.in[v]; w; w &= w - 1) reach |= D.in[__builtin_ctz(w)];
            u32 cands = reach & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
        }
        u32 cur_avail = avail;
        for (u32 c = best_cands; c; c &= c - 1) {
            int u = __builtin_ctz(c);
            dfs(Q | (1u << u), dom1 | (1u << u) | D.out[u],
                cur_avail & ~((1u << u) | D.out[u] | D.in[u]));
            cur_avail &= ~(1u << u);
        }
    };
    dfs(0, 0, D.all_mask);
}

bool has_disjoint(const Digraph& D, const vector<u32>& qks, bool for_H_plus) {
    int m = (int)qks.size();
    vector<u32> dom(m);
    if (for_H_plus) for (int i = 0; i < m; ++i) dom[i] = D.Nplus_closed(qks[i]);
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0 && (!for_H_plus || (dom[i] | dom[j]) == D.all_mask))
                return true;
    return false;
}

double solve_H_plus_mwu(const Digraph& H, const vector<u32>& qks, int iters = 300) {
    int n = H.n, m = (int)qks.size();
    if (m == 0) return 1.0;
    vector<u32> nd(m);
    for (int j = 0; j < m; ++j) nd[j] = H.all_mask & ~H.Nplus_closed(qks[j]);
    int R = 2 * n;
    vector<double> w(R, 1.0 / R);
    double best_lb = 0.0, eta = sqrt(2.0 * log((double)R) / iters);
    for (int t = 0; t < iters; ++t) {
        int best_j = 0; double best_c = 1e18;
        for (int j = 0; j < m; ++j) {
            double c = 0.0;
            for (u32 x = qks[j]; x; x &= x - 1) c += w[__builtin_ctz(x)];
            for (u32 x = nd[j]; x; x &= x - 1) c += w[n + __builtin_ctz(x)];
            if (c < best_c) { best_c = c; best_j = j; }
        }
        best_lb = max(best_lb, best_c);
        double sw = 0.0;
        for (int r = 0; r < R; ++r) {
            int bit = (r < n) ? ((qks[best_j] >> r) & 1u) : ((nd[best_j] >> (r - n)) & 1u);
            if (bit) w[r] *= exp(eta);
            sw += w[r];
        }
        for (int r = 0; r < R; ++r) w[r] /= sw;
    }
    return best_lb;
}

void test_3col_circulants() {
    cout << "=== 1. Exhaustive 3-colorable Circulants C_{3m}(J) and C_{3m}(J)+ ===\n";
    for (int n : {6, 9, 12, 15}) {
        vector<int> jumps;
        for (int d = 1; d < n; ++d) if (d % 3 != 0) jumps.push_back(d);
        int J = (int)jumps.size();
        // Oriented circulants: pick at most one of {d, n-d}
        vector<pair<int,int>> pairs;
        for (int d : jumps) if (d < n - d) pairs.push_back({d, n - d});
        int P = (int)pairs.size();
        int total = 0, no_disj_D = 0, no_disj_Hp = 0, skipped = 0;
        // Iterate all 3^P oriented jump sets
        int lim = 1;
        for (int i = 0; i < P; ++i) lim *= 3;
        for (int mask = 1; mask < lim; ++mask) {
            Digraph H; H.init(n);
            int tmp = mask;
            for (int i = 0; i < P; ++i) {
                int choice = tmp % 3; tmp /= 3;
                if (choice == 1) for (int v = 0; v < n; ++v) H.add_arc(v, (v + pairs[i].first) % n);
                else if (choice == 2) for (int v = 0; v < n; ++v) H.add_arc(v, (v + pairs[i].second) % n);
            }
            if (!H.is_source_free()) continue;
            vector<u32> qks;
            enum_qks(H, qks, true, 2048);
            if ((int)qks.size() >= 2048) { skipped++; continue; }
            total++;
            if (!has_disjoint(H, qks, false)) no_disj_D++;
            if (!has_disjoint(H, qks, true)) {
                no_disj_Hp++;
                double lb = solve_H_plus_mwu(H, qks, 500);
                cout << "  !!! NO-DISJOINT 3-col circulant H+ n=" << n << " mask=" << mask << " lb=" << lb << "\n";
            }
        }
        cout << "  C_" << n << " (3-col oriented): tested=" << total << " skipped=" << skipped
             << " no_disj_D=" << no_disj_D << " no_disj_H+=" << no_disj_Hp << "\n";
    }
}

void test_4col_Hplus_sa(mt19937& rng) {
    cout << "\n=== 2. Adversarial SA on 4-colorable H+ maximizing val_FSQK(H+) ===\n";
    for (int n : {8, 10, 12}) {
        double max_lb = 0.0;
        int nodisj = 0, viols = 0;
        int restarts = 25, steps = 500;
        for (int r = 0; r < restarts; ++r) {
            Digraph H; H.init(n);
            for (int i = 0; i < n; ++i) H.col[i] = i % 4;
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    if (H.col[i] == H.col[j]) continue;
                    if (U(rng) < 0.65) { if (U(rng) < 0.5) H.add_arc(i, j); else H.add_arc(j, i); }
                }
            while (!H.is_source_free()) {
                for (int v = 0; v < n; ++v) if (H.in[v] == 0) {
                    int u = rng() % n;
                    while (H.col[u] == H.col[v]) u = rng() % n;
                    if (H.has_arc(v, u)) H.toggle_arc(v, u);
                    H.add_arc(u, v);
                }
            }
            vector<u32> qks;
            enum_qks(H, qks, true, 2048);
            double cur = solve_H_plus_mwu(H, qks, 150);
            for (int s = 0; s < steps; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v || H.col[u] == H.col[v]) continue;
                bool ori = (r % 2 == 0);
                bool rev_was = false;
                if (ori) {
                    if (H.has_arc(u, v)) {
                        H.toggle_arc(u, v);
                        if (!H.is_source_free()) { H.toggle_arc(u, v); continue; }
                    } else if (H.has_arc(v, u)) {
                        H.toggle_arc(v, u); H.add_arc(u, v); rev_was = true;
                        if (!H.is_source_free()) { H.toggle_arc(u, v); H.add_arc(v, u); continue; }
                    } else H.add_arc(u, v);
                } else {
                    H.toggle_arc(u, v);
                    if (!H.is_source_free()) { H.toggle_arc(u, v); continue; }
                }
                enum_qks(H, qks, true, 2048);
                if ((int)qks.size() >= 2048) {
                    if (ori) { if (rev_was) { H.toggle_arc(u, v); H.add_arc(v, u); } else H.toggle_arc(u, v); }
                    else H.toggle_arc(u, v);
                    continue;
                }
                double nxt = solve_H_plus_mwu(H, qks, 150);
                double temp = 0.03 * (1.0 - (double)s / steps) + 0.002;
                if (nxt >= cur || U(rng) < exp((nxt - cur) / temp)) {
                    cur = nxt;
                    if (cur > max_lb) max_lb = cur;
                    if (!has_disjoint(H, qks, true)) nodisj++;
                    if (cur > 0.505) {
                        double rlb = solve_H_plus_mwu(H, qks, 1000);
                        if (rlb > 0.502) viols++;
                    }
                } else {
                    if (ori) { if (rev_was) { H.toggle_arc(u, v); H.add_arc(v, u); } else H.toggle_arc(u, v); }
                    else H.toggle_arc(u, v);
                }
            }
        }
        cout << "  4-col H+ n=" << n << ": max_lb=" << fixed << setprecision(4) << max_lb
             << " nodisj_hits=" << nodisj << " viols(>0.502)=" << viols << "\n";
    }
}

// Test Generalized Break Digraph where T = Paley_7 and S has 1..3 vertices with ONLY in-arcs from T or bidirectional!
void test_paley7_break_mutations(mt19937& rng) {
    cout << "\n=== 3. Generalized Break H+ mutating from Paley_7 + sinks (where H+ has 0 disjoint QKs) ===\n";
    int ns = 3, nt = 7, n = ns + nt;
    double max_lb_nodisj = 0.0;
    int nodisj_cnt = 0, viols = 0;
    for (int r = 0; r < 20; ++r) {
        Digraph H; H.init(n);
        // T = Paley_7 on 3..9
        for (int i = 0; i < 7; ++i)
            for (int d : {1, 2, 4}) H.add_arc(ns + i, ns + (i + d) % 7);
        // S = 0..2: start as sinks receiving arcs from T (so H+ starts with 0 disjoint QKs!)
        for (int i = 0; i < ns; ++i)
            for (int j = 0; j < 7; ++j)
                if ((j + i) % 2 == 0) H.add_arc(ns + j, i);
        vector<u32> qks;
        enum_qks(H, qks, true, 4096);
        double cur = solve_H_plus_mwu(H, qks, 200);
        bool cur_disj = has_disjoint(H, qks, true);
        double cur_obj = cur + (cur_disj ? 0.0 : 0.15);
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int s = 0; s < 600; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (u >= ns && v >= ns) continue; // keep T = Paley_7!
            if (u < ns && v < ns && u > v && (r % 2 == 0)) swap(u, v); // acyclic S when r even, allow 2-cycles in S when r odd (if |S|=3, only allow 0<->1)
            if (u < ns && v < ns && (r % 2 == 1) && !(u <= 1 && v <= 1)) continue;
            H.toggle_arc(u, v);
            if (!H.is_source_free()) { H.toggle_arc(u, v); continue; }
            enum_qks(H, qks, true, 4096);
            if ((int)qks.size() >= 4096) { H.toggle_arc(u, v); continue; }
            double nxt = solve_H_plus_mwu(H, qks, 200);
            bool ndisj = has_disjoint(H, qks, true);
            double nxt_obj = nxt + (ndisj ? 0.0 : 0.15);
            double temp = 0.03 * (1.0 - (double)s / 600) + 0.002;
            if (nxt_obj >= cur_obj || U(rng) < exp((nxt_obj - cur_obj) / temp)) {
                cur_obj = nxt_obj; cur = nxt; cur_disj = ndisj;
                if (!cur_disj) {
                    nodisj_cnt++;
                    if (cur > max_lb_nodisj) {
                        double rlb = solve_H_plus_mwu(H, qks, 1000);
                        max_lb_nodisj = max(max_lb_nodisj, rlb);
                        if (rlb > 0.502) viols++;
                    }
                }
            } else {
                H.toggle_arc(u, v);
            }
        }
    }
    cout << "  Paley_7 + S(3) GenBreak H+: nodisj_hits=" << nodisj_cnt
         << " max_lb(nodisj)=" << fixed << setprecision(4) << max_lb_nodisj
         << " viols(>0.502)=" << viols << "\n";
}

int main() {
    mt19937 rng(2026);
    test_3col_circulants();
    test_4col_Hplus_sa(rng);
    test_paley7_break_mutations(rng);
    return 0;
}
