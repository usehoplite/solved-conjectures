#include <bits/stdc++.h>
using namespace std;

static inline bool is_qr(int d) { d = (d % 7 + 7) % 7; return d == 1 || d == 2 || d == 4; }

struct Digraph {
    int n;
    uint32_t out[32], in[32], adj[32];
    int color[32];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(adj, 0, sizeof(adj));
        memset(color, 0, sizeof(color));
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    void build_undir() { for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i]; }
    int count_qks_avoiding(uint32_t forbid_mask, uint32_t &sample_F, int cap = 15) {
        build_undir();
        uint32_t all = (1u << n) - 1u;
        uint32_t allowed = all & ~forbid_mask;
        uint32_t in2[32], out2[32];
        for (int u = 0; u < n; ++u) {
            uint32_t r1 = in[u] | (1u << u), r2 = r1, t = r1;
            while (t) { int w = __builtin_ctz(t); t &= t - 1; r2 |= in[w]; }
            in2[u] = r2;
            uint32_t o1 = out[u] | (1u << u), o2 = o1; t = o1;
            while (t) { int w = __builtin_ctz(t); t &= t - 1; o2 |= out[w]; }
            out2[u] = o2;
        }
        int cnt = 0;
        sample_F = 0;
        function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t cand, uint32_t dom) {
            if (cnt >= cap) return;
            uint32_t uncov = all & ~dom;
            if (uncov == 0) { if (cnt == 0) sample_F = S; cnt++; return; }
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
                if (cnt >= cap) return;
            }
        };
        dfs(0, allowed, 0);
        return cnt;
    }
    uint32_t closed_out1(uint32_t S) const {
        uint32_t d1 = S, t = S;
        while (t) { int v = __builtin_ctz(t); t &= t - 1; d1 |= out[v]; }
        return d1;
    }
    bool has_directed_3cycle(uint32_t mask) const {
        // Fast check for induced digon-free directed 3-cycle in mask
        vector<int> v;
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1) v.push_back(i);
        int m = v.size();
        for (int i = 0; i < m; ++i)
            for (int j = i + 1; j < m; ++j)
                for (int k = j + 1; k < m; ++k) {
                    int a = v[i], b = v[j], c = v[k];
                    bool ab = has_arc(a,b), ba = has_arc(b,a);
                    bool bc = has_arc(b,c), cb = has_arc(c,b);
                    bool ca = has_arc(c,a), ac = has_arc(a,c);
                    if (ab && !ba && bc && !cb && ca && !ac) return true;
                    if (ba && !ab && cb && !bc && ac && !ca) return true;
                }
        return false;
    }
    void enum_max_qks(vector<uint32_t> &qks, int cap = 50000) const {
        qks.clear();
        uint32_t all = (1u << n) - 1u;
        uint32_t ladj[32], out2[32];
        for (int u = 0; u < n; ++u) {
            ladj[u] = out[u] | in[u];
            uint32_t o1 = out[u] | (1u << u), o2 = o1, t = o1;
            while (t) { int w = __builtin_ctz(t); t &= t - 1; o2 |= out[w]; }
            out2[u] = o2;
        }
        function<void(uint32_t, uint32_t, uint32_t, uint32_t)> bk = [&](uint32_t R, uint32_t P, uint32_t X, uint32_t dom) {
            if ((int)qks.size() >= cap) return;
            if (P == 0 && X == 0) { if (dom == all) qks.push_back(R); return; }
            uint32_t ux = P | X;
            int pivot = __builtin_ctz(ux);
            uint32_t cand = P & (ladj[pivot] | (1u << pivot));
            while (cand) {
                int v = __builtin_ctz(cand); cand &= cand - 1;
                uint32_t non_nbr = all & ~ladj[v] & ~(1u << v);
                bk(R | (1u << v), P & non_nbr, X & non_nbr, dom | out2[v]);
                P &= ~(1u << v); X |= (1u << v);
                if ((int)qks.size() >= cap) return;
            }
        };
        bk(0, all, 0, 0);
    }
};

uint32_t get_Ei(int i) {
    uint32_t m = 0;
    int idx[4] = {i, (i+1)%7, (i+2)%7, (i+4)%7};
    for (int k : idx) m |= (1u << (7 + k));
    return m;
}

int main() {
    mt19937 rng(202612);

    // 1. Inspect extremal 3/7 Paley_7+Q+R_in witness
    cout << "=== 1. Inspecting extremal Paley_7 + Q + R_in (r=7) witness ===\n";
    int best_k = 7;
    Digraph best_D;
    for (int rep = 0; rep < 30; ++rep) {
        Digraph D(21);
        for (int i = 0; i < 7; ++i) {
            for (int j = 0; j < 7; ++j) if (is_qr(j - i)) D.add_arc(i, j);
            D.add_arc(i, 7 + i);
            D.add_arc(14 + i, i);
            for (int off : {1, 2, 4}) D.add_arc(7 + (i + off) % 7, 14 + i);
            if (rng() % 2) D.add_arc((i + 3) % 7, 14 + i);
            if (rng() % 2) D.add_arc((i + 5) % 7, 14 + i);
        }
        vector<pair<int,int>> arcs;
        for (int i = 0; i < 7; ++i) {
            for (int off : {0, 1, 2, 4}) arcs.push_back({7 + (i + off) % 7, 14 + i});
            for (int off : {3, 5, 6}) { arcs.push_back({(i + off) % 7, 14 + i}); arcs.push_back({14 + i, (i + off) % 7}); }
            for (int j = 0; j < 7; ++j) if (i != j) arcs.push_back({14 + i, 14 + j});
            for (int q = 0; q < 7; ++q) arcs.push_back({7 + q, i});
        }
        auto eval = [&](Digraph &G) -> pair<int, int> {
            int k = 0, tot = 0;
            uint32_t dummy;
            for (int i = 0; i < 7; ++i) {
                int c = G.count_qks_avoiding(get_Ei(i), dummy, 10);
                if (c > 0) k++;
                tot += c;
            }
            return {k, tot};
        };
        auto [ck, ct] = eval(D);
        int cur_score = ck * 200 + ct;
        if (ck < best_k) { best_k = ck; best_D = D; }
        for (int st = 0; st < 600; ++st) {
            auto [u, v] = arcs[rng() % arcs.size()];
            bool had = D.has_arc(u, v);
            if (had) D.del_arc(u, v); else D.add_arc(u, v);
            if (!D.source_free()) { if (had) D.add_arc(u, v); else D.del_arc(u, v); continue; }
            auto [nk, nt] = eval(D);
            int nscore = nk * 200 + nt;
            if (nk < best_k) { best_k = nk; best_D = D; }
            double temp = 25.0 * (1.0 - (double)st / 600) + 0.5;
            if (nscore <= cur_score || uniform_real_distribution<double>(0,1)(rng) < exp((cur_score - nscore)/temp))
                cur_score = nscore;
            else { if (had) D.add_arc(u, v); else D.del_arc(u, v); }
        }
    }
    cout << "Best k = " << best_k << "/7\n";
    for (int i = 0; i < 7; ++i) {
        uint32_t F = 0;
        int c = best_D.count_qks_avoiding(get_Ei(i), F, 10);
        cout << "  King u" << i << ": count=" << c;
        if (c > 0) {
            cout << ", sample F={";
            for (int v = 0; v < 21; ++v) if ((F >> v) & 1) {
                if (v < 7) cout << "u" << v << " ";
                else if (v < 14) cout << "q" << v-7 << " ";
                else cout << "r" << v-14 << " ";
            }
            cout << "}";
        }
        cout << "\n";
    }

    // 2. Test 5-colorable n=15: does EVERY 5-colorable H have S1 with V(H)\N+[S1] C3-free?
    cout << "\n=== 2. Testing 5-Colorable n=15: exists S1 with V(H)\\N+[S1] C3-free? ===\n";
    for (int complete_mode : {1, 0}) {
        int fail_c3free = 0, fail_ps = 0;
        for (int rep = 0; rep < 25; ++rep) {
            int n = 15;
            Digraph G(n);
            for (int i = 0; i < n; ++i) G.color[i] = i % 5;
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (G.color[i] != G.color[j]) pairs.push_back({i, j});
            for (auto [u, v] : pairs) {
                if (complete_mode) { if (rng() & 1) G.add_arc(u, v); else G.add_arc(v, u); }
                else { int r = rng() % 3; if (r == 1) G.add_arc(u, v); else if (r == 2) G.add_arc(v, u); }
            }
            auto count_c3free = [&](const Digraph &H) -> int {
                vector<uint32_t> qks;
                H.enum_max_qks(qks, 30000);
                uint32_t all = (1u << H.n) - 1u;
                int cnt = 0;
                for (uint32_t S : qks) {
                    uint32_t rem = all & ~H.closed_out1(S);
                    if (!H.has_directed_3cycle(rem)) cnt++;
                }
                return cnt;
            };
            int cur = count_c3free(G);
            for (int st = 0; st < 200; ++st) {
                auto [u, v] = pairs[rng() % pairs.size()];
                bool uv = G.has_arc(u, v), vu = G.has_arc(v, u);
                if (complete_mode) {
                    if (uv) { G.del_arc(u, v); G.add_arc(v, u); }
                    else { G.del_arc(v, u); G.add_arc(u, v); }
                } else {
                    int m = rng() % 3;
                    G.del_arc(u, v); G.del_arc(v, u);
                    if (m == 1) G.add_arc(u, v); else if (m == 2) G.add_arc(v, u);
                }
                int nxt = count_c3free(G);
                if (nxt == 0) {
                    fail_c3free++;
                    vector<uint32_t> qks;
                    G.enum_max_qks(qks, 30000);
                    uint32_t all = (1u << n) - 1u;
                    bool ps = false;
                    for (int i = 0; i < (int)qks.size() && !ps; ++i)
                        for (int j = i; j < (int)qks.size(); ++j)
                            if ((G.closed_out1(qks[i]) | G.closed_out1(qks[j])) == all) { ps = true; break; }
                    if (!ps) fail_ps++;
                    break;
                }
                double temp = 3.0 * (1.0 - (double)st / 200) + 0.1;
                if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt)/temp))
                    cur = nxt;
                else {
                    G.del_arc(u, v); G.del_arc(v, u);
                    if (uv) G.add_arc(u, v);
                    if (vu) G.add_arc(v, u);
                }
            }
        }
        cout << "5-col n=15 (complete=" << complete_mode << "): fail_C3free_rem=" << fail_c3free << "/25, fail_PairSplit=" << fail_ps << "/25\n";
    }
    return 0;
}
