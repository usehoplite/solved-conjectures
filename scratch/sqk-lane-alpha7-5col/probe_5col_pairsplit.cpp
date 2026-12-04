#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in[32];
    int color[32];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(color, 0, sizeof(color));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t closed_out1(uint32_t S) const {
        uint32_t d1 = S, t = S;
        while (t) {
            int v = __builtin_ctz(t);
            t &= t - 1;
            d1 |= out[v];
        }
        return d1;
    }
    void enum_qks(vector<uint32_t> &qks, int cap = 50000) const {
        qks.clear();
        uint32_t all = (1u << n) - 1u;
        uint32_t adj[32], in2[32], out2[32];
        for (int u = 0; u < n; ++u) {
            adj[u] = out[u] | in[u];
            uint32_t r1 = in[u] | (1u << u), r2 = r1, t = r1;
            while (t) { int w = __builtin_ctz(t); t &= t - 1; r2 |= in[w]; }
            in2[u] = r2;
            uint32_t o1 = out[u] | (1u << u), o2 = o1; t = o1;
            while (t) { int w = __builtin_ctz(t); t &= t - 1; o2 |= out[w]; }
            out2[u] = o2;
        }
        function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t cand, uint32_t dom) {
            if ((int)qks.size() >= cap) return;
            uint32_t uncov = all & ~dom;
            if (uncov == 0) { qks.push_back(S); return; }
            int best_u = -1, best_cnt = 100;
            uint32_t t = uncov;
            while (t) {
                int u = __builtin_ctz(t); t &= t - 1;
                int c = __builtin_popcount(cand & in2[u]);
                if (c == 0) return;
                if (c < best_cnt) { best_cnt = c; best_u = u; if (c == 1) break; }
            }
            uint32_t opts = cand & in2[best_u];
            while (opts) {
                int v = __builtin_ctz(opts); opts &= opts - 1;
                dfs(S | (1u << v), cand & ~adj[v] & ~(1u << v), dom | out2[v]);
                cand &= ~(1u << v);
                if ((int)qks.size() >= cap) return;
            }
        };
        dfs(0, all, 0);
    }
    tuple<int,int,int> check_pairsplit() const {
        vector<uint32_t> qks;
        enum_qks(qks, 30000);
        uint32_t all = (1u << n) - 1u;
        vector<uint32_t> cov;
        cov.reserve(qks.size());
        for (uint32_t S : qks) cov.push_back(closed_out1(S));
        sort(cov.begin(), cov.end());
        cov.erase(unique(cov.begin(), cov.end()), cov.end());
        vector<uint32_t> max_cov;
        for (int i = 0; i < (int)cov.size(); ++i) {
            bool sub = false;
            for (int j = 0; j < (int)cov.size(); ++j) {
                if (i != j && (cov[i] & cov[j]) == cov[i]) { sub = true; break; }
            }
            if (!sub) max_cov.push_back(cov[i]);
        }
        int best = 0, full = 0;
        for (int i = 0; i < (int)max_cov.size(); ++i) {
            for (int j = i; j < (int)max_cov.size(); ++j) {
                uint32_t u = max_cov[i] | max_cov[j];
                int sz = __builtin_popcount(u);
                if (sz > best) best = sz;
                if (u == all) full++;
            }
        }
        return {best, full, (int)qks.size()};
    }
};

int main() {
    mt19937 rng(12345);
    cout << "=== Stress-Testing 5-Colorable 2-QK Out-Cover (Pair-Split on H+) ===\n";
    for (int allow_digon : {0, 1}) {
        for (int complete_mode : {1, 0}) {
            cout << "\n--- allow_digon=" << allow_digon << ", complete=" << complete_mode << " ---\n";
            for (int n : {10, 11, 12, 13, 14, 15}) {
                int min_full_pairs = 1e9;
                int restarts = (n <= 12) ? 40 : 15;
                int steps = (n <= 12) ? 500 : 250;
                for (int rep = 0; rep < restarts; ++rep) {
                    Digraph G(n);
                    for (int i = 0; i < n; ++i) G.color[i] = i % 5;
                    vector<pair<int,int>> pairs;
                    for (int i = 0; i < n; ++i)
                        for (int j = i + 1; j < n; ++j)
                            if (G.color[i] != G.color[j]) pairs.push_back({i, j});
                    for (auto [u, v] : pairs) {
                        if (complete_mode) {
                            if (allow_digon && (rng() % 5 == 0)) { G.add_arc(u, v); G.add_arc(v, u); }
                            else if (rng() & 1) G.add_arc(u, v);
                            else G.add_arc(v, u);
                        } else {
                            int r = rng() % 10;
                            if (r < 3) G.add_arc(u, v);
                            else if (r < 6) G.add_arc(v, u);
                            else if (allow_digon && r == 6) { G.add_arc(u, v); G.add_arc(v, u); }
                        }
                    }
                    auto [best_sz, full_p, nq] = G.check_pairsplit();
                    int cur_def = n - best_sz;
                    int cur_score = -cur_def * 10000 + full_p;
                    if (full_p < min_full_pairs) min_full_pairs = full_p;
                    if (cur_def > 0) {
                        cout << "  *** FOUND COUNTEREXAMPLE! n=" << n << " max_union=" << best_sz << "/" << n << "\n";
                        return 0;
                    }
                    for (int st = 0; st < steps; ++st) {
                        auto [u, v] = pairs[rng() % pairs.size()];
                        bool uv = G.has_arc(u, v), vu = G.has_arc(v, u);
                        if (complete_mode && !allow_digon) {
                            G.del_arc(u, v); G.del_arc(v, u);
                            if (uv) G.add_arc(v, u); else G.add_arc(u, v);
                        } else {
                            int mode = rng() % (allow_digon ? 4 : 3);
                            if (complete_mode && mode == 0) mode = 1;
                            G.del_arc(u, v); G.del_arc(v, u);
                            if (mode == 1) G.add_arc(u, v);
                            else if (mode == 2) G.add_arc(v, u);
                            else if (mode == 3) { G.add_arc(u, v); G.add_arc(v, u); }
                        }
                        auto [nsz, nfp, nnq] = G.check_pairsplit();
                        int ndef = n - nsz;
                        int nscore = -ndef * 10000 + nfp;
                        if (ndef > 0) {
                            cout << "  *** FOUND 5-COLORABLE PAIR-SPLIT COUNTEREXAMPLE! n=" << n
                                 << " max_union=" << nsz << "/" << n << " qks=" << nnq << "\n";
                            for (int i = 0; i < n; ++i) cout << "c(" << i << ")=" << G.color[i] << " ";
                            cout << "\n";
                            for (int i = 0; i < n; ++i)
                                for (int j = 0; j < n; ++j)
                                    if (G.has_arc(i, j)) cout << "(" << i << "->" << j << ") ";
                            cout << "\n";
                            return 0;
                        }
                        if (nfp < min_full_pairs) min_full_pairs = nfp;
                        double temp = 5.0 * (1.0 - (double)st / steps) + 0.2;
                        if (nscore <= cur_score || uniform_real_distribution<double>(0,1)(rng) < exp((cur_score - nscore)/temp)) {
                            cur_score = nscore;
                        } else {
                            G.del_arc(u, v); G.del_arc(v, u);
                            if (uv) G.add_arc(u, v);
                            if (vu) G.add_arc(v, u);
                        }
                    }
                }
                cout << "n=" << n << ": 0 failures, min_full_maximal_pairs=" << min_full_pairs << "\n";
            }
        }
    }
    cout << "\n--- Testing Kneser KG(7,2) (21v, chi=5) ---\n";
    vector<pair<int,int>> v21;
    for (int i = 0; i < 7; ++i)
        for (int j = i + 1; j < 7; ++j) v21.push_back({i, j});
    int kg_fail = 0, kg_min_full = 1e9;
    for (int tr = 0; tr < 30; ++tr) {
        Digraph G(21);
        for (int i = 0; i < 21; ++i)
            for (int j = i + 1; j < 21; ++j) {
                auto [a, b] = v21[i];
                auto [c, d] = v21[j];
                if (a != c && a != d && b != c && b != d) {
                    if (rng() & 1) G.add_arc(i, j); else G.add_arc(j, i);
                }
            }
        auto [bsz, fp, nq] = G.check_pairsplit();
        if (bsz < 21) kg_fail++;
        kg_min_full = min(kg_min_full, fp);
    }
    cout << "KG(7,2) 30 trials: failures=" << kg_fail << ", min_full_pairs=" << kg_min_full << "\n";
    return 0;
}
