#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    int color[32];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(color, 0, sizeof(color));
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t closed_out1(uint32_t S) const {
        uint32_t d1 = S, t = S;
        while (t) { int v = __builtin_ctz(t); t &= t - 1; d1 |= out[v]; }
        return d1;
    }
    void enum_max_qks(vector<uint32_t> &qks, int cap = 50000) const {
        qks.clear();
        uint32_t all = (1u << n) - 1u;
        uint32_t adj[32], out2[32];
        for (int u = 0; u < n; ++u) {
            adj[u] = out[u] | in[u];
            uint32_t o1 = out[u] | (1u << u), o2 = o1, t = o1;
            while (t) { int w = __builtin_ctz(t); t &= t - 1; o2 |= out[w]; }
            out2[u] = o2;
        }
        function<void(uint32_t, uint32_t, uint32_t, uint32_t)> bk = [&](uint32_t R, uint32_t P, uint32_t X, uint32_t dom) {
            if ((int)qks.size() >= cap) return;
            if (P == 0 && X == 0) {
                if (dom == all) qks.push_back(R);
                return;
            }
            uint32_t ux = P | X;
            int pivot = __builtin_ctz(ux);
            uint32_t cand = P & (adj[pivot] | (1u << pivot));
            while (cand) {
                int v = __builtin_ctz(cand); cand &= cand - 1;
                uint32_t non_nbr = all & ~adj[v] & ~(1u << v);
                bk(R | (1u << v), P & non_nbr, X & non_nbr, dom | out2[v]);
                P &= ~(1u << v);
                X |= (1u << v);
                if ((int)qks.size() >= cap) return;
            }
        };
        bk(0, all, 0, 0);
    }
    tuple<int,int,int> check_pairsplit() const {
        vector<uint32_t> qks;
        enum_max_qks(qks, 30000);
        uint32_t all = (1u << n) - 1u;
        vector<uint32_t> cov;
        for (uint32_t S : qks) cov.push_back(closed_out1(S));
        sort(cov.begin(), cov.end());
        cov.erase(unique(cov.begin(), cov.end()), cov.end());
        vector<uint32_t> max_cov;
        for (int i = 0; i < (int)cov.size(); ++i) {
            bool sub = false;
            for (int j = 0; j < (int)cov.size(); ++j)
                if (i != j && (cov[i] & cov[j]) == cov[i]) { sub = true; break; }
            if (!sub) max_cov.push_back(cov[i]);
        }
        int best = 0, full = 0;
        for (int i = 0; i < (int)max_cov.size(); ++i)
            for (int j = i; j < (int)max_cov.size(); ++j) {
                uint32_t u = max_cov[i] | max_cov[j];
                best = max(best, __builtin_popcount(u));
                if (u == all) full++;
            }
        return {best, full, (int)qks.size()};
    }
};

int main() {
    mt19937 rng(2026);

    // 1. Test 6-colorable Pair-Split!
    cout << "=== Testing 6-Colorable Pair-Split (2-QK Out-Cover) ===\n";
    for (int n : {6, 7, 8, 9, 10, 12}) {
        int fail_cnt = 0;
        int min_full = 1e9;
        bool printed = false;
        for (int rep = 0; rep < 30; ++rep) {
            Digraph G(n);
            for (int i = 0; i < n; ++i) G.color[i] = i % 6;
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (G.color[i] != G.color[j]) pairs.push_back({i, j});
            for (auto [u, v] : pairs) {
                if (rng() & 1) G.add_arc(u, v); else G.add_arc(v, u);
            }
            auto [bsz, fp, nq] = G.check_pairsplit();
            int cur_score = -(n - bsz) * 10000 + fp;
            for (int st = 0; st < 400; ++st) {
                auto [u, v] = pairs[rng() % pairs.size()];
                bool uv = G.has_arc(u, v);
                if (uv) { G.del_arc(u, v); G.add_arc(v, u); }
                else { G.del_arc(v, u); G.add_arc(u, v); }
                auto [nsz, nfp, nnq] = G.check_pairsplit();
                int nscore = -(n - nsz) * 10000 + nfp;
                if (nsz < n) {
                    fail_cnt++;
                    if (!printed) {
                        printed = true;
                        cout << "  FOUND 6-COLORABLE PAIR-SPLIT FAILURE at n=" << n
                             << ": max_union=" << nsz << "/" << n << ", max_qks=" << nnq << "\n";
                    }
                    break;
                }
                min_full = min(min_full, nfp);
                double temp = 3.0 * (1.0 - (double)st / 400) + 0.1;
                if (nscore <= cur_score || uniform_real_distribution<double>(0,1)(rng) < exp((cur_score - nscore)/temp))
                    cur_score = nscore;
                else {
                    if (uv) { G.del_arc(v, u); G.add_arc(u, v); }
                    else { G.del_arc(u, v); G.add_arc(v, u); }
                }
            }
        }
        cout << "6-col n=" << n << ": failures=" << fail_cnt << ", min_full=" << min_full << "\n";
    }

    // 2. Test 5-colorable Pair-Split with MUCH harder SA on n=10,12,15 and unbalanced colorings!
    // Also test: does EVERY 5-colorable H have a pair (S1, S2) where S1 is a Lemma-B lift of SOME 2 colors?
    cout << "\n=== Testing 5-Colorable: Can S1 always 1-dominate SOME 2 color classes? ===\n";
    for (int n : {10, 12, 15}) {
        int fail_any = 0, fail_2col = 0;
        for (int rep = 0; rep < 200; ++rep) {
            Digraph G(n);
            for (int i = 0; i < n; ++i) G.color[i] = i % 5;
            uint32_t cmask[5] = {0};
            for (int i = 0; i < n; ++i) cmask[G.color[i]] |= (1u << i);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (G.color[i] != G.color[j]) {
                        if (rng() & 1) G.add_arc(i, j); else G.add_arc(j, i);
                    }
            vector<uint32_t> qks;
            G.enum_max_qks(qks, 30000);
            uint32_t all = (1u << n) - 1u;
            vector<uint32_t> cov;
            for (uint32_t S : qks) cov.push_back(G.closed_out1(S));
            bool ok_any = false, ok_2col = false;
            for (int i = 0; i < (int)cov.size() && !ok_2col; ++i) {
                bool has2 = false;
                for (int c1 = 0; c1 < 5 && !has2; ++c1)
                    for (int c2 = c1 + 1; c2 < 5; ++c2)
                        if (((cmask[c1] | cmask[c2]) & cov[i]) == (cmask[c1] | cmask[c2])) has2 = true;
                for (int j = i; j < (int)cov.size(); ++j) {
                    if ((cov[i] | cov[j]) == all) {
                        ok_any = true;
                        if (has2) { ok_2col = true; break; }
                    }
                }
            }
            if (!ok_any) fail_any++;
            if (!ok_2col) fail_2col++;
        }
        cout << "5-col complete n=" << n << " (200 trials): fail_any=" << fail_any << ", fail_with_2col_S1=" << fail_2col << "\n";
    }

    // 3. Test 5-colorable Pair-Split on unbalanced partitions (e.g. K_{3,3,3,3,1}, K_{3,3,3,2,2}, K_{2,2,2,2,1} + SA)
    cout << "\n=== Testing 5-Colorable Pair-Split with SA on larger n=16,18,20 (complete 5-partite) ===\n";
    for (int n : {16, 18, 20}) {
        int fail = 0, min_fp = 1e9;
        for (int rep = 0; rep < 10; ++rep) {
            Digraph G(n);
            for (int i = 0; i < n; ++i) G.color[i] = i % 5;
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (G.color[i] != G.color[j]) pairs.push_back({i, j});
            for (auto [u, v] : pairs) {
                if (rng() & 1) G.add_arc(u, v); else G.add_arc(v, u);
            }
            auto [bsz, fp, nq] = G.check_pairsplit();
            int cur_score = -(n - bsz) * 10000 + fp;
            if (bsz < n) fail++;
            min_fp = min(min_fp, fp);
            for (int st = 0; st < 150; ++st) {
                auto [u, v] = pairs[rng() % pairs.size()];
                bool uv = G.has_arc(u, v);
                if (uv) { G.del_arc(u, v); G.add_arc(v, u); }
                else { G.del_arc(v, u); G.add_arc(u, v); }
                auto [nsz, nfp, nnq] = G.check_pairsplit();
                int nscore = -(n - nsz) * 10000 + nfp;
                if (nsz < n) {
                    fail++;
                    cout << "  *** FOUND 5-COL PAIR-SPLIT FAILURE AT n=" << n << ": " << nsz << "/" << n << "\n";
                    break;
                }
                min_fp = min(min_fp, nfp);
                double temp = 3.0 * (1.0 - (double)st / 150) + 0.1;
                if (nscore <= cur_score || uniform_real_distribution<double>(0,1)(rng) < exp((cur_score - nscore)/temp))
                    cur_score = nscore;
                else {
                    if (uv) { G.del_arc(v, u); G.add_arc(u, v); }
                    else { G.del_arc(u, v); G.add_arc(v, u); }
                }
            }
        }
        cout << "5-col complete n=" << n << ": fail=" << fail << ", min_full_pairs=" << min_fp << "\n";
    }
    return 0;
}
