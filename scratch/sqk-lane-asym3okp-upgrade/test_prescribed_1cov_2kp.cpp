#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    u64 out[64]{}, in[64]{};
    u64 all_mask() const { return n == 64 ? ~0ULL : ((1ULL << n) - 1ULL); }
    void clear(int n_) { n = n_; memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1ULL << v); in[v] |= (1ULL << u); }
    void rem_arc(int u, int v) { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool source_free() const { for (int i = 0; i < n; i++) if (!in[i]) return false; return true; }
    u64 Nplus(u64 S) const { u64 r = 0; for (u64 m = S; m; m &= m - 1) r |= out[__builtin_ctzll(m)]; return r; }
    u64 NplusClosed(u64 S) const { return S | Nplus(S); }
    bool is_indep(u64 S) const { return (Nplus(S) & S) == 0; }
    bool is_qk(u64 S) const {
        if (!is_indep(S)) return false;
        u64 c1 = NplusClosed(S);
        return (c1 | Nplus(c1)) == all_mask();
    }
    void enum_qks_rec(u64 avail, u64 cur, vector<u64>& res, int limit = 50000) const {
        if ((int)res.size() >= limit) return;
        if (is_qk(cur)) res.push_back(cur);
        u64 mc1 = NplusClosed(cur | avail);
        if ((mc1 | Nplus(mc1)) != all_mask()) return;
        if (avail == 0) return;
        int v = __builtin_ctzll(avail);
        u64 rem = avail & ~(1ULL << v);
        enum_qks_rec(rem & ~(out[v] | in[v]), cur | (1ULL << v), res, limit);
        enum_qks_rec(rem, cur, res, limit);
    }
    vector<u64> all_qks(int limit = 50000) const {
        vector<u64> res; enum_qks_rec(all_mask(), 0, res, limit); return res;
    }
};

// Return min over all u in V of (# disjoint QK pairs both 1-dominating u)
int min_disj_1cov_pairs(const Digraph& D, int* worst_u = nullptr) {
    if (!D.source_free()) return 100000;
    auto qks = D.all_qks(5000);
    int best = 1e9;
    for (int u = 0; u < D.n; u++) {
        u64 cov_mask = (1ULL << u) | D.in[u];
        vector<u64> good;
        for (u64 q : qks) if (q & cov_mask) good.push_back(q);
        int cnt = 0;
        for (size_t i = 0; i < good.size(); i++)
            for (size_t j = i + 1; j < good.size(); j++)
                if ((good[i] & good[j]) == 0) { cnt++; if (cnt >= 10) goto done_u; }
        done_u:
        if (cnt < best) { best = cnt; if (worst_u) *worst_u = u; }
        if (best == 0) return 0;
    }
    return best;
}

int main() {
    mt19937_64 rng(777888999ULL);
    cout << "=== SA testing Property P1 (2 disjoint QKs both 1-covering u) on 4-colorable & 2-acyclic ===\n";
    for (int mode = 0; mode < 2; mode++) { // 0 = 4-colorable, 1 = 2-acyclic
        for (int n : {6, 7, 8, 9, 10, 11, 12}) {
            int col[64]{};
            for (int i = 0; i < n; i++) col[i] = (mode == 0) ? (i % 4) : (i < n / 2 ? 0 : 1);
            vector<pair<int,int>> pairs_allowed;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if (mode == 0 && col[i] == col[j]) continue;
                    pairs_allowed.push_back({i, j});
                }
            int global_best = 1e9; Digraph bestD; int best_u = -1;
            for (int rep = 0; rep < 60; rep++) {
                Digraph D; D.clear(n);
                for (auto [u, v] : pairs_allowed) {
                    if (mode == 1 && col[u] == col[v]) {
                        if (rng() % 2) D.add_arc(u, v); // DAG u < v
                    } else {
                        int x = rng() % 3;
                        if (x == 0) D.add_arc(u, v);
                        else if (x == 1) D.add_arc(v, u);
                    }
                }
                for (int i = 0; i < n; i++) if (!D.in[i]) {
                    for (int j = 0; j < n; j++) if (j != i && !(mode == 0 && col[i] == col[j]) && !(mode == 1 && col[i] == col[j] && j > i)) {
                        D.add_arc(j, i); break;
                    }
                }
                int wu = -1;
                int cur = min_disj_1cov_pairs(D, &wu);
                if (cur < global_best) { global_best = cur; bestD = D; best_u = wu; }
                if (global_best == 0) break;
                double T = 1.5;
                for (int st = 0; st < 1500; st++) {
                    auto [u, v] = pairs_allowed[rng() % pairs_allowed.size()];
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (mode == 1 && col[u] == col[v]) {
                        if (rng() % 2) D.add_arc(u, v);
                    } else {
                        int ch = rng() % 3;
                        if (ch == 0) D.add_arc(u, v);
                        else if (ch == 1) D.add_arc(v, u);
                    }
                    int nwu = -1;
                    int ns = min_disj_1cov_pairs(D, &nwu);
                    if (ns <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp(-(ns - cur) / T)) {
                        cur = ns;
                        if (cur < global_best) { global_best = cur; bestD = D; best_u = nwu; if (global_best == 0) break; }
                    } else {
                        D.rem_arc(u, v); D.rem_arc(v, u);
                        if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                    }
                    T *= 0.998;
                }
                if (global_best == 0) break;
            }
            cout << (mode == 0 ? "4-col" : "2-acyc") << " n=" << n << ": min_disj_1cov_pairs=" << global_best
                 << " (worst_u=" << best_u << ")\n";
            if (global_best == 0) {
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << ":";
                    for (int j = 0; j < n; j++) if (bestD.has_arc(i, j)) cout << " " << j;
                    cout << "\n";
                }
                break;
            }
        }
    }
    return 0;
}
