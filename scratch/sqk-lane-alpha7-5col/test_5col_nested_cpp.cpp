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
    uint32_t bipartite_out_kernel(uint32_t mask) const {
        if (mask == 0) return 0;
        uint32_t adj[32], inm[32], undir[32];
        uint32_t t = mask;
        while (t) {
            int v = __builtin_ctz(t); t &= t - 1;
            adj[v] = out[v] & mask;
            inm[v] = in[v] & mask;
            undir[v] = adj[v] | inm[v];
        }
        uint32_t res = 0;
        function<bool(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t K, uint32_t cand, uint32_t dom) -> bool {
            uint32_t uncov = mask & ~dom;
            if (uncov == 0) { res = K; return true; }
            int bu = -1, bc = 100;
            uint32_t tt = uncov;
            while (tt) {
                int u = __builtin_ctz(tt); tt &= tt - 1;
                int c = __builtin_popcount(cand & (inm[u] | (1u << u)));
                if (c == 0) return false;
                if (c < bc) { bc = c; bu = u; if (c == 1) break; }
            }
            uint32_t opts = cand & (inm[bu] | (1u << bu));
            while (opts) {
                int v = __builtin_ctz(opts); opts &= opts - 1;
                if (dfs(K | (1u << v), cand & ~undir[v] & ~(1u << v), dom | (1u << v) | adj[v])) return true;
                cand &= ~(1u << v);
            }
            return false;
        };
        bool ok = dfs(0, mask, 0);
        assert(ok);
        return res;
    }
    int nested_pairsplit_count(const uint32_t cmask[5]) const {
        uint32_t all = (1u << n) - 1u;
        vector<uint32_t> covs;
        covs.reserve(30);
        for (int a = 0; a < 5; ++a)
            for (int b = a + 1; b < 5; ++b) {
                uint32_t A = cmask[a] | cmask[b];
                uint32_t R1 = all & ~closed_out1(A);
                int rem[3], ri = 0;
                for (int x = 0; x < 5; ++x) if (x != a && x != b) rem[ri++] = x;
                for (int ci = 0; ci < 3; ++ci)
                    for (int di = ci + 1; di < 3; ++di) {
                        int c = rem[ci], d = rem[di];
                        uint32_t B = R1 & (cmask[c] | cmask[d]);
                        uint32_t R2 = R1 & ~closed_out1(B);
                        uint32_t T2 = R2;
                        uint32_t Bp = B & ~closed_out1(T2);
                        uint32_t KB = bipartite_out_kernel(Bp);
                        uint32_t T1 = T2 | KB;
                        uint32_t Ap = A & ~closed_out1(T1);
                        uint32_t KA = bipartite_out_kernel(Ap);
                        uint32_t S = T1 | KA;
                        covs.push_back(closed_out1(S));
                    }
            }
        sort(covs.begin(), covs.end());
        covs.erase(unique(covs.begin(), covs.end()), covs.end());
        int cnt = 0;
        for (int i = 0; i < (int)covs.size(); ++i)
            for (int j = i; j < (int)covs.size(); ++j)
                if ((covs[i] | covs[j]) == all) cnt++;
        return cnt;
    }
};

int main() {
    mt19937 rng(202604);
    cout << "=== Heavy SA on 5-Colorable 30-QK Nested Lemma-B Pair-Split ===\n";
    for (int complete_mode : {1, 0}) {
        for (int allow_digon : {0, 1}) {
            for (int n : {10, 12, 15}) {
                int fails = 0, min_p = 1e9;
                bool printed = false;
                for (int rep = 0; rep < 30; ++rep) {
                    Digraph G(n);
                    uint32_t cmask[5] = {0};
                    for (int i = 0; i < n; ++i) { G.color[i] = i % 5; cmask[i % 5] |= (1u << i); }
                    vector<pair<int,int>> pairs;
                    for (int i = 0; i < n; ++i)
                        for (int j = i + 1; j < n; ++j)
                            if (G.color[i] != G.color[j]) pairs.push_back({i, j});
                    for (auto [u, v] : pairs) {
                        if (complete_mode) {
                            if (allow_digon && rng() % 5 == 0) { G.add_arc(u, v); G.add_arc(v, u); }
                            else if (rng() & 1) G.add_arc(u, v); else G.add_arc(v, u);
                        } else {
                            int r = rng() % 10;
                            if (r < 3) G.add_arc(u, v);
                            else if (r < 6) G.add_arc(v, u);
                            else if (allow_digon && r == 6) { G.add_arc(u, v); G.add_arc(v, u); }
                        }
                    }
                    int cur = G.nested_pairsplit_count(cmask);
                    min_p = min(min_p, cur);
                    if (cur == 0) { fails++; continue; }
                    int steps = 1000;
                    for (int st = 0; st < steps; ++st) {
                        auto [u, v] = pairs[rng() % pairs.size()];
                        bool uv = G.has_arc(u, v), vu = G.has_arc(v, u);
                        if (complete_mode && !allow_digon) {
                            G.del_arc(u, v); G.del_arc(v, u);
                            if (uv) G.add_arc(v, u); else G.add_arc(u, v);
                        } else {
                            int m = rng() % (allow_digon ? 4 : 3);
                            if (complete_mode && m == 0) m = 1;
                            G.del_arc(u, v); G.del_arc(v, u);
                            if (m == 1) G.add_arc(u, v);
                            else if (m == 2) G.add_arc(v, u);
                            else if (m == 3) { G.add_arc(u, v); G.add_arc(v, u); }
                        }
                        int nxt = G.nested_pairsplit_count(cmask);
                        min_p = min(min_p, nxt);
                        if (nxt == 0) {
                            fails++;
                            if (!printed) {
                                printed = true;
                                cout << "  FOUND nested-Lemma-B FAILURE (comp=" << complete_mode << ", dig=" << allow_digon << ", n=" << n << ")!\n";
                            }
                            break;
                        }
                        double temp = 2.0 * (1.0 - (double)st / steps) + 0.05;
                        if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt)/temp))
                            cur = nxt;
                        else {
                            G.del_arc(u, v); G.del_arc(v, u);
                            if (uv) G.add_arc(u, v);
                            if (vu) G.add_arc(v, u);
                        }
                    }
                }
                cout << "comp=" << complete_mode << " dig=" << allow_digon << " n=" << n
                     << ": fails=" << fails << "/30, min_pairs=" << min_p << "\n";
            }
        }
    }
    return 0;
}
