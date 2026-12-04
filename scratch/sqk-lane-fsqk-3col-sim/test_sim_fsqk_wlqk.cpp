#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32], in[32];
    u32 all_mask;
    void init(int n_) {
        n = n_;
        all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        for (int i = 0; i < n; ++i) out[i] = in[i] = 0;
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

// Enumerate ALL quasi-kernels of H (needed for H+, since non-minimal S in Q(H) can give minimal Q_S in H+)
void enum_all_qks(const Digraph& H, vector<u32>& qks, int limit = 8192) {
    qks.clear();
    function<void(u32, u32)> extend_indep = [&](u32 Q, u32 avail) {
        if ((int)qks.size() >= limit) return;
        qks.push_back(Q);
        u32 cur = avail;
        while (cur) {
            int u = __builtin_ctz(cur);
            cur &= ~(1u << u);
            extend_indep(Q | (1u << u), cur & ~((1u << u) | H.out[u] | H.in[u]));
        }
    };
    function<void(u32, u32, u32)> dfs = [&](u32 Q, u32 dom1, u32 avail) {
        if ((int)qks.size() >= limit) return;
        u32 dom2 = dom1 | H.Nplus(dom1);
        if (dom2 == H.all_mask) {
            extend_indep(Q, avail);
            return;
        }
        u32 uncov = H.all_mask & ~dom2;
        u32 best_cands = 0;
        int best_cnt = 1e9;
        for (u32 m = uncov; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            u32 reach = (1u << v) | H.in[v];
            for (u32 w = H.in[v]; w; w &= w - 1) reach |= H.in[__builtin_ctz(w)];
            u32 cands = reach & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_cands = cands;
                if (cnt == 1) break;
            }
        }
        u32 cur_avail = avail;
        for (u32 c = best_cands; c; c &= c - 1) {
            int u = __builtin_ctz(c);
            dfs(Q | (1u << u), dom1 | (1u << u) | H.out[u],
                cur_avail & ~((1u << u) | H.out[u] | H.in[u]));
            cur_avail &= ~(1u << u);
        }
    };
    dfs(0, 0, H.all_mask);
}

// Compute approximate (tight!) val_FSQK(H+) via Multiplicative Weights Update (MWU) / Frank-Wolfe
// Rows of game matrix M: 2n rows (v in S for v=0..n-1, and v not in N+[S] for v=0..n-1).
// Cols: S in Q(H).
// Returns {lower_bound_val (from dual f,g), upper_bound_val (from primal mu)}
pair<double, double> solve_fsqk_H_plus_mwu(const Digraph& H, const vector<u32>& qks, int iters = 400) {
    int n = H.n;
    int m = (int)qks.size();
    if (m == 0) return {1.0, 1.0};
    vector<u32> not_dom(m);
    for (int j = 0; j < m; ++j) not_dom[j] = H.all_mask & ~H.Nplus_closed(qks[j]);

    // Quick check: if two Q_S are disjoint, val <= 0.5 immediately!
    // Still compute actual value if we want max val, so run MWU!
    int R = 2 * n;
    vector<double> w(R, 1.0 / R);
    vector<double> col_avg(R, 0.0);
    double best_lb = 0.0;
    double eta = sqrt(2.0 * log((double)R) / iters);

    for (int t = 0; t < iters; ++t) {
        // Find best column j minimizing sum_r w[r] * M[r][j]
        int best_j = 0;
        double best_cost = 1e18;
        for (int j = 0; j < m; ++j) {
            double cost = 0.0;
            u32 s = qks[j], nd = not_dom[j];
            for (u32 x = s; x; x &= x - 1) cost += w[__builtin_ctz(x)];
            for (u32 x = nd; x; x &= x - 1) cost += w[n + __builtin_ctz(x)];
            if (cost < best_cost) { best_cost = cost; best_j = j; }
        }
        if (best_cost > best_lb) best_lb = best_cost;
        u32 s = qks[best_j], nd = not_dom[best_j];
        for (u32 x = s; x; x &= x - 1) col_avg[__builtin_ctz(x)] += 1.0;
        for (u32 x = nd; x; x &= x - 1) col_avg[n + __builtin_ctz(x)] += 1.0;

        double sum_w = 0.0;
        for (int r = 0; r < R; ++r) {
            int bit = (r < n) ? ((s >> r) & 1u) : ((nd >> (r - n)) & 1u);
            if (bit) w[r] *= exp(eta);
            sum_w += w[r];
        }
        for (int r = 0; r < R; ++r) w[r] /= sum_w;
    }
    double ub = 0.0;
    for (int r = 0; r < R; ++r) ub = max(ub, col_avg[r] / iters);
    return {best_lb, ub};
}

bool has_disjoint_pair_H_plus(const Digraph& H, const vector<u32>& qks) {
    int m = (int)qks.size();
    vector<u32> dom(m);
    for (int i = 0; i < m; ++i) dom[i] = H.Nplus_closed(qks[i]);
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0 && (dom[i] | dom[j]) == H.all_mask)
                return true;
    return false;
}

// Named circulant digraph C_n(jumps)
Digraph make_circulant(int n, const vector<int>& jumps) {
    Digraph H; H.init(n);
    for (int i = 0; i < n; ++i)
        for (int d : jumps) H.add_arc(i, (i + d) % n);
    return H;
}

// Random Generalized Break Digraph: V = S u T, |S|=ns, |T|=nt, D[S] acyclic (or no cycle >=3), D[T] semicomplete
Digraph random_gen_break(int ns, int nt, bool allow_2cycles_S, bool allow_2cycles_T, mt19937& rng) {
    int n = ns + nt;
    Digraph H; H.init(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    // D[S]: DAG on 0..ns-1 (i->j for i<j), plus optional disjoint 2-cycles if allow_2cycles_S
    for (int i = 0; i < ns; ++i)
        for (int j = i + 1; j < ns; ++j)
            if (U(rng) < 0.4) H.add_arc(i, j);
    if (allow_2cycles_S) {
        for (int i = 0; i + 1 < ns; i += 2) {
            if (U(rng) < 0.5) { H.add_arc(i, i + 1); H.add_arc(i + 1, i); }
        }
    }
    // D[T]: semicomplete on ns..n-1
    for (int i = ns; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            if (allow_2cycles_T && U(rng) < 0.2) { H.add_arc(i, j); H.add_arc(j, i); }
            else if (U(rng) < 0.5) H.add_arc(i, j);
            else H.add_arc(j, i);
        }
    // Cross arcs between S and T
    for (int i = 0; i < ns; ++i)
        for (int j = ns; j < n; ++j) {
            if (U(rng) < 0.35) H.add_arc(i, j);
            if (U(rng) < 0.35) H.add_arc(j, i);
        }
    // Ensure source-free (add in-arc from T if needed, or from earlier S)
    for (int v = 0; v < n; ++v) {
        if (H.in[v] == 0) {
            if (v < ns) {
                int u = ns + (rng() % nt);
                H.add_arc(u, v);
            } else {
                int u = rng() % n;
                while (u == v) u = rng() % n;
                H.add_arc(u, v);
            }
        }
    }
    return H;
}

// Random 4-colorable source-free digraph
Digraph random_kcol_sf(int n, int k, double p, bool oriented, mt19937& rng) {
    Digraph H; H.init(n);
    vector<int> c(n);
    for (int i = 0; i < n; ++i) c[i] = i % k;
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            if (c[i] == c[j]) continue;
            if (oriented) {
                if (U(rng) < p) { if (U(rng) < 0.5) H.add_arc(i, j); else H.add_arc(j, i); }
            } else {
                if (U(rng) < p) H.add_arc(i, j);
                if (U(rng) < p) H.add_arc(j, i);
            }
        }
    for (int v = 0; v < n; ++v) if (H.in[v] == 0) {
        vector<int> cands;
        for (int u = 0; u < n; ++u) if (c[u] != c[v] && (!oriented || !H.has_arc(v, u))) cands.push_back(u);
        if (cands.empty()) {
            for (int u = 0; u < n; ++u) if (c[u] != c[v]) cands.push_back(u);
            int u = cands[rng() % cands.size()];
            if (oriented && H.has_arc(v, u)) H.toggle_arc(v, u);
            H.add_arc(u, v);
        } else H.add_arc(cands[rng() % cands.size()], v);
    }
    return H;
}

int main() {
    mt19937 rng(2026);
    cout << "=== 1. Named Digraphs H+ ===\n";
    vector<pair<string, Digraph>> named = {
        {"C7(1,2)", make_circulant(7, {1, 2})},
        {"Paley_7", make_circulant(7, {1, 2, 4})},
        {"C9(1,4)", make_circulant(9, {1, 4})},
        {"C11(1,3,4,5)", make_circulant(11, {1, 3, 4, 5})},
        {"Paley_11", make_circulant(11, {1, 3, 4, 5, 9})},
    };
    for (auto& [name, H] : named) {
        vector<u32> qks;
        enum_all_qks(H, qks);
        bool disj = has_disjoint_pair_H_plus(H, qks);
        auto [lb, ub] = solve_fsqk_H_plus_mwu(H, qks, 1000);
        cout << "  " << setw(14) << name << " n=" << H.n << " |Q(H)|=" << setw(4) << qks.size()
             << " disj(H+)=" << disj << " val(H+) in [" << fixed << setprecision(4) << lb << ", " << ub << "]\n";
    }

    cout << "\n=== 2. Generalized Break Digraphs H+ ===\n";
    double max_lb_gb = 0.0;
    int no_disj_gb = 0, total_gb = 0, viol_gb = 0;
    for (auto [ns, nt] : vector<pair<int,int>>{{3,4},{4,5},{5,5},{4,7},{5,7}}) {
        for (int t = 0; t < 200; ++t) {
            Digraph H = random_gen_break(ns, nt, t % 2, (t / 2) % 2, rng);
            vector<u32> qks;
            enum_all_qks(H, qks);
            if ((int)qks.size() >= 8192) continue;
            total_gb++;
            bool disj = has_disjoint_pair_H_plus(H, qks);
            if (!disj) {
                no_disj_gb++;
                auto [lb, ub] = solve_fsqk_H_plus_mwu(H, qks, 800);
                if (lb > max_lb_gb) max_lb_gb = lb;
                if (lb > 0.501) {
                    viol_gb++;
                    cout << "  !!! VIOLATION GB ns=" << ns << " nt=" << nt << " lb=" << lb << " ub=" << ub << "\n";
                }
            }
        }
    }
    cout << "  Tested " << total_gb << " Generalized Break H+: no_disj=" << no_disj_gb
         << " max_lb(no_disj)=" << max_lb_gb << " violations(>0.501)=" << viol_gb << "\n";

    cout << "\n=== 3. 4-Colorable H+ (Random + SA) ===\n";
    for (int n : {8, 10, 12}) {
        int no_disj = 0, viol = 0;
        double max_lb = 0.0;
        int trials = 300;
        for (int t = 0; t < trials; ++t) {
            Digraph H = random_kcol_sf(n, 4, 0.4 + 0.4 * (t % 3) / 2.0, t % 2, rng);
            vector<u32> qks;
            enum_all_qks(H, qks);
            if ((int)qks.size() >= 8192) continue;
            bool disj = has_disjoint_pair_H_plus(H, qks);
            if (!disj) {
                no_disj++;
                auto [lb, ub] = solve_fsqk_H_plus_mwu(H, qks, 800);
                if (lb > max_lb) max_lb = lb;
                if (lb > 0.501) {
                    viol++;
                    cout << "  !!! VIOLATION 4col H+ n=" << n << " lb=" << lb << " ub=" << ub << "\n";
                }
            }
        }
        cout << "  4-col H+ n=" << n << " (" << trials << " trials): no_disj=" << no_disj
             << " max_lb=" << max_lb << " viol=" << viol << "\n";
    }
    return 0;
}
