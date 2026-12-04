#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n, k;
    u32 out[32], in[32];
    int col[32];
    u32 all_mask;
    void init(int n_, int k_, const vector<int>& c) {
        n = n_; k = k_;
        all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = c[i]; }
    }
    void add_arc(int u, int v) {
        if (u == v || col[u] == col[v]) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
    }
    void toggle_arc(int u, int v) {
        if (u == v || col[u] == col[v]) return;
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
    function<void(u32, u32)> extend_indep = [&](u32 Q, u32 avail) {
        if ((int)qks.size() >= limit) return;
        qks.push_back(Q);
        if (!all_not_just_min) return;
        u32 cur = avail;
        while (cur) {
            int u = __builtin_ctz(cur);
            cur &= ~(1u << u);
            extend_indep(Q | (1u << u), cur & ~((1u << u) | D.out[u] | D.in[u]));
        }
    };
    function<void(u32, u32, u32)> dfs = [&](u32 Q, u32 dom1, u32 avail) {
        if ((int)qks.size() >= limit) return;
        u32 dom2 = dom1 | D.Nplus(dom1);
        if (dom2 == D.all_mask) {
            extend_indep(Q, avail);
            return;
        }
        u32 uncov = D.all_mask & ~dom2;
        u32 best_cands = 0;
        int best_cnt = 1e9;
        for (u32 m = uncov; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            u32 reach = (1u << v) | D.in[v];
            for (u32 w = D.in[v]; w; w &= w - 1) reach |= D.in[__builtin_ctz(w)];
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
            dfs(Q | (1u << u), dom1 | (1u << u) | D.out[u],
                cur_avail & ~((1u << u) | D.out[u] | D.in[u]));
            cur_avail &= ~(1u << u);
        }
    };
    dfs(0, 0, D.all_mask);
}

Digraph random_kcol_sf(int n, int k, double p, bool oriented, mt19937& rng, bool unbalanced) {
    vector<int> c(n);
    if (!unbalanced) {
        for (int i = 0; i < n; ++i) c[i] = i % k;
    } else {
        for (int i = 0; i < k; ++i) c[i] = i;
        for (int i = k; i < n; ++i) c[i] = rng() % k;
    }
    Digraph D; D.init(n, k, c);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            if (c[i] == c[j]) continue;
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
            for (int u = 0; u < n; ++u) if (c[u] != c[v] && (!oriented || !D.has_arc(v, u))) cands.push_back(u);
            if (cands.empty()) {
                for (int u = 0; u < n; ++u) if (c[u] != c[v]) cands.push_back(u);
                int u = cands[rng() % cands.size()];
                if (oriented && D.has_arc(v, u)) D.toggle_arc(v, u);
                D.add_arc(u, v);
            } else D.add_arc(cands[rng() % cands.size()], v);
        }
    }
    assert(D.is_source_free());
    return D;
}

int count_disjoint_pairs(const Digraph& D, const vector<u32>& qks, bool for_H_plus) {
    int m = (int)qks.size();
    vector<u32> dom(m);
    if (for_H_plus) for (int i = 0; i < m; ++i) dom[i] = D.Nplus_closed(qks[i]);
    int cnt = 0;
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0 && (!for_H_plus || (dom[i] | dom[j]) == D.all_mask))
                cnt++;
    return cnt;
}

void run_sa(int k, int n, bool oriented, bool for_H_plus, int restarts, int steps, mt19937& rng, bool print_tight = false) {
    int found = 0;
    int best_cnt = 1e9;
    Digraph best_D;
    for (int r = 0; r < restarts; ++r) {
        Digraph D = random_kcol_sf(n, k, 0.4 + 0.5 * (r % 4) / 3.0, oriented, rng, r % 2 == 1);
        vector<u32> qks;
        enum_qks(D, qks, for_H_plus);
        int cur = count_disjoint_pairs(D, qks, for_H_plus);
        for (int s = 0; s < steps && cur > 0; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.col[u] == D.col[v]) continue;
            bool rev_was = false;
            if (oriented) {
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
                if (oriented) { if (rev_was) { D.toggle_arc(u, v); D.add_arc(v, u); } else D.toggle_arc(u, v); }
                else D.toggle_arc(u, v);
                continue;
            }
            int nxt = count_disjoint_pairs(D, qks, for_H_plus);
            double temp = 1.5 * (1.0 - (double)s / steps) + 0.05;
            uniform_real_distribution<double> U(0.0, 1.0);
            if (nxt <= cur || U(rng) < exp((cur - nxt) / temp)) {
                cur = nxt;
                if (cur < best_cnt) { best_cnt = cur; best_D = D; }
            } else {
                if (oriented) { if (rev_was) { D.toggle_arc(u, v); D.add_arc(v, u); } else D.toggle_arc(u, v); }
                else D.toggle_arc(u, v);
            }
        }
        if (cur == 0) { found++; best_cnt = 0; best_D = D; }
    }
    cout << "[" << k << "-col " << (for_H_plus ? "H+" : "D ") << " n=" << setw(2) << n
         << " ori=" << oriented << "] found_no_disj=" << found << "/" << restarts
         << " best_cnt=" << best_cnt << "\n";
    if (found > 0 || (print_tight && best_cnt <= 1)) {
        vector<u32> qks;
        enum_qks(best_D, qks, for_H_plus);
        cout << "  Graph (|Q|=" << qks.size() << ", disj=" << best_cnt << "):\n";
        for (int i = 0; i < best_D.n; ++i) {
            cout << "    " << i << "(c" << best_D.col[i] << "):";
            for (int j = 0; j < best_D.n; ++j) if (best_D.has_arc(i, j)) cout << " " << j;
            cout << "\n";
        }
        if (best_cnt == 1) {
            for (int i = 0; i < (int)qks.size(); ++i)
                for (int j = i + 1; j < (int)qks.size(); ++j)
                    if ((qks[i] & qks[j]) == 0 && (!for_H_plus || (best_D.Nplus_closed(qks[i]) | best_D.Nplus_closed(qks[j])) == best_D.all_mask)) {
                        cout << "  Unique disjoint pair: Q1={";
                        for (int v = 0; v < best_D.n; ++v) if ((qks[i] >> v) & 1) cout << v << "(c" << best_D.col[v] << ") ";
                        cout << "} Q2={";
                        for (int v = 0; v < best_D.n; ++v) if ((qks[j] >> v) & 1) cout << v << "(c" << best_D.col[v] << ") ";
                        cout << "}\n";
                    }
        }
    }
}

int main() {
    mt19937 rng(999);
    cout << "=== 4-colorable H+ and D ===\n";
    for (int n : {7, 8, 9, 10}) {
        run_sa(4, n, true, true, 40, 3000, rng);
        run_sa(4, n, true, false, 40, 3000, rng);
    }
    cout << "\n=== 3-colorable H+ and D (unbalanced + longer SA) ===\n";
    run_sa(3, 7, true, true, 80, 5000, rng, true);
    run_sa(3, 8, true, true, 80, 5000, rng, true);
    run_sa(3, 9, true, true, 80, 5000, rng, false);
    run_sa(3, 10, true, false, 80, 5000, rng, true);
    return 0;
}
