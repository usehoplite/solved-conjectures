#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n, k;
    u32 out[32], in[32];
    int col[32];
    u32 all_mask;
    void init(int n_, int k_ = 0) {
        n = n_; k = k_;
        all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = (k > 0 ? i % k : 0); }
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

void enum_qks(const Digraph& D, vector<u32>& qks, bool all_not_just_min, int limit = 4096) {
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

int count_disjoint(const Digraph& D, const vector<u32>& qks, bool for_H_plus) {
    int m = (int)qks.size(), cnt = 0;
    vector<u32> dom(m);
    if (for_H_plus) for (int i = 0; i < m; ++i) dom[i] = D.Nplus_closed(qks[i]);
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0 && (!for_H_plus || (dom[i] | dom[j]) == D.all_mask))
                cnt++;
    return cnt;
}

double solve_fsqk_mwu(int n, const vector<u32>& qks, int iters = 300) {
    int m = (int)qks.size();
    if (m == 0) return 1.0;
    vector<double> w(n, 1.0 / n);
    double best_lb = 0.0, eta = sqrt(2.0 * log((double)n) / iters);
    for (int t = 0; t < iters; ++t) {
        int best_j = 0; double best_c = 1e18;
        for (int j = 0; j < m; ++j) {
            double c = 0.0;
            for (u32 x = qks[j]; x; x &= x - 1) c += w[__builtin_ctz(x)];
            if (c < best_c) { best_c = c; best_j = j; }
        }
        best_lb = max(best_lb, best_c);
        double sw = 0.0;
        for (int r = 0; r < n; ++r) {
            if ((qks[best_j] >> r) & 1u) w[r] *= exp(eta);
            sw += w[r];
        }
        for (int r = 0; r < n; ++r) w[r] /= sw;
    }
    return best_lb;
}

Digraph random_kcol_sf(int n, int k, double p, bool oriented, mt19937& rng, bool unbalanced) {
    Digraph D; D.init(n, k);
    if (unbalanced) {
        for (int i = 0; i < k; ++i) D.col[i] = i;
        for (int i = k; i < n; ++i) D.col[i] = rng() % k;
    }
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            if (D.col[i] == D.col[j]) continue;
            if (oriented) {
                if (U(rng) < p) { if (U(rng) < 0.5) D.add_arc(i, j); else D.add_arc(j, i); }
            } else {
                if (U(rng) < p) D.add_arc(i, j);
                if (U(rng) < p) D.add_arc(j, i);
            }
        }
    while (!D.is_source_free()) {
        for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
            vector<int> cands;
            for (int u = 0; u < n; ++u) if (D.col[u] != D.col[v] && (!oriented || !D.has_arc(v, u))) cands.push_back(u);
            if (cands.empty()) {
                for (int u = 0; u < n; ++u) if (D.col[u] != D.col[v]) cands.push_back(u);
                int u = cands[rng() % cands.size()];
                if (oriented && D.has_arc(v, u)) D.toggle_arc(v, u);
                D.add_arc(u, v);
            } else D.add_arc(cands[rng() % cands.size()], v);
        }
    }
    return D;
}

void sa_kcol_nodisj(int k, int n, bool ori, bool for_H_plus, int restarts, int steps, mt19937& rng) {
    int found = 0, best_cnt = 1e9;
    Digraph best_D;
    for (int r = 0; r < restarts; ++r) {
        Digraph D = random_kcol_sf(n, k, 0.4 + 0.5 * (r % 4) / 3.0, ori, rng, r % 2 == 1);
        vector<u32> qks;
        enum_qks(D, qks, for_H_plus);
        int cur = count_disjoint(D, qks, for_H_plus);
        for (int s = 0; s < steps && cur > 0; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.col[u] == D.col[v]) continue;
            bool rev_was = false;
            if (ori) {
                if (D.has_arc(u, v)) {
                    D.toggle_arc(u, v);
                    if (!D.is_source_free()) { D.toggle_arc(u, v); continue; }
                } else if (D.has_arc(v, u)) {
                    D.toggle_arc(v, u); D.add_arc(u, v); rev_was = true;
                    if (!D.is_source_free()) { D.toggle_arc(u, v); D.add_arc(v, u); continue; }
                } else D.add_arc(u, v);
            } else {
                D.toggle_arc(u, v);
                if (!D.is_source_free()) { D.toggle_arc(u, v); continue; }
            }
            enum_qks(D, qks, for_H_plus);
            if ((int)qks.size() >= 4096) {
                if (ori) { if (rev_was) { D.toggle_arc(u, v); D.add_arc(v, u); } else D.toggle_arc(u, v); }
                else D.toggle_arc(u, v);
                continue;
            }
            int nxt = count_disjoint(D, qks, for_H_plus);
            double temp = 1.5 * (1.0 - (double)s / steps) + 0.05;
            uniform_real_distribution<double> U(0.0, 1.0);
            if (nxt <= cur || U(rng) < exp((cur - nxt) / temp)) {
                cur = nxt;
                if (cur < best_cnt) { best_cnt = cur; best_D = D; }
            } else {
                if (ori) { if (rev_was) { D.toggle_arc(u, v); D.add_arc(v, u); } else D.toggle_arc(u, v); }
                else D.toggle_arc(u, v);
            }
        }
        if (cur == 0) { found++; best_cnt = 0; best_D = D; }
    }
    cout << "[" << k << "-col " << (for_H_plus ? "H+" : "D ") << " n=" << setw(2) << n
         << " ori=" << ori << "] found_no_disj=" << found << "/" << restarts
         << " best_cnt=" << best_cnt << "\n";
    if (found > 0) {
        vector<u32> qks;
        enum_qks(best_D, qks, for_H_plus);
        double lb = solve_fsqk_mwu(best_D.n, qks, 500);
        cout << "  FOUND NO-DISJOINT! |Q|=" << qks.size() << " val_FSQK(D)_lb=" << lb << "\n";
        for (int i = 0; i < best_D.n; ++i) {
            cout << "    " << i << "(c" << best_D.col[i] << "):";
            for (int j = 0; j < best_D.n; ++j) if (best_D.has_arc(i, j)) cout << " " << j;
            cout << "\n";
        }
    }
}

// Test source-free digraphs WITH A KERNEL K (size ksz) and Paley_7 or random on V\K
void test_has_kernel_fsqk(mt19937& rng) {
    cout << "\n=== Source-free digraphs WITH A KERNEL K: checking val_FSQK ===\n";
    double max_lb = 0.0;
    int nodisj = 0, viols = 0, total = 0;
    for (int ksz : {2, 3, 4}) {
        int n = 7 + ksz; // 0..6 is Paley_7 (or mutated), 7..n-1 is kernel K
        for (int r = 0; r < 60; ++r) {
            Digraph D; D.init(n);
            // Paley_7 on 0..6
            for (int i = 0; i < 7; ++i)
                for (int d : {1, 2, 4}) D.add_arc(i, (i + d) % 7);
            uniform_real_distribution<double> U(0.0, 1.0);
            // K = {7..n-1} independent, 1-dominates 0..6 (each v in 0..6 has an in-arc from K)
            for (int v = 0; v < 7; ++v) {
                int u = 7 + (rng() % ksz);
                D.add_arc(u, v);
                for (int k = 7; k < n; ++k) {
                    if (U(rng) < 0.3) D.add_arc(k, v);
                    if (U(rng) < 0.4) D.add_arc(v, k);
                }
            }
            for (int k = 7; k < n; ++k) if (D.in[k] == 0) D.add_arc(rng() % 7, k);
            vector<u32> qks;
            enum_qks(D, qks, false);
            total++;
            if (count_disjoint(D, qks, false) == 0) {
                nodisj++;
                double lb = solve_fsqk_mwu(n, qks, 600);
                max_lb = max(max_lb, lb);
                if (lb > 0.502) viols++;
            }
        }
    }
    cout << "  Tested " << total << " Paley_7+Kernel digraphs: nodisj=" << nodisj
         << " max_lb(nodisj)=" << fixed << setprecision(4) << max_lb << " viols=" << viols << "\n";
}

int main() {
    mt19937 rng(20261203);
    cout << "=== 4-colorable WITH 2-cycles (ori=0) ===\n";
    for (int n : {7, 8, 9, 10}) {
        sa_kcol_nodisj(4, n, false, true,  30, 2500, rng);
        sa_kcol_nodisj(4, n, false, false, 30, 2500, rng);
    }
    cout << "\n=== 3-colorable up to n=14 (ori=0 & ori=1) ===\n";
    for (int n : {11, 12, 13, 14}) {
        sa_kcol_nodisj(3, n, true,  false, 25, 2500, rng);
        sa_kcol_nodisj(3, n, false, false, 25, 2500, rng);
    }
    test_has_kernel_fsqk(rng);
    return 0;
}
