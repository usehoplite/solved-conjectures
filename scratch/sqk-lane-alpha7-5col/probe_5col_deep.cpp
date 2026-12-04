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
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    uint32_t closed_out1(uint32_t S) const {
        uint32_t d1 = S, t = S;
        while (t) { int v = __builtin_ctz(t); t &= t - 1; d1 |= out[v]; }
        return d1;
    }
    bool has_directed_3cycle(uint32_t mask) const {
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

int main() {
    mt19937 rng(424242);

    // 1. Test 6-colorable C3-free remainder (Conjecture 2A for chi=6)
    cout << "=== 1. Testing 6-Colorable: exists S1 with V(H)\\N+[S1] C3-free? ===\n";
    for (int n : {8, 9, 10, 12}) {
        int fail_c3 = 0, fail_ps = 0;
        for (int rep = 0; rep < 30; ++rep) {
            Digraph G(n);
            for (int i = 0; i < n; ++i) G.color[i] = i % 6;
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (G.color[i] != G.color[j]) pairs.push_back({i, j});
            for (auto [u, v] : pairs) { if (rng() & 1) G.add_arc(u, v); else G.add_arc(v, u); }
            auto eval = [&](const Digraph &H) -> int {
                vector<uint32_t> qks;
                H.enum_max_qks(qks, 30000);
                uint32_t all = (1u << H.n) - 1u;
                int cnt = 0;
                for (uint32_t S : qks) if (!H.has_directed_3cycle(all & ~H.closed_out1(S))) cnt++;
                return cnt;
            };
            int cur = eval(G);
            for (int st = 0; st < 250; ++st) {
                auto [u, v] = pairs[rng() % pairs.size()];
                bool uv = G.has_arc(u, v);
                if (uv) { G.del_arc(u, v); G.add_arc(v, u); } else { G.del_arc(v, u); G.add_arc(u, v); }
                int nxt = eval(G);
                if (nxt == 0) {
                    fail_c3++;
                    vector<uint32_t> qks; G.enum_max_qks(qks, 30000);
                    uint32_t all = (1u << n) - 1u;
                    bool ps = false;
                    for (int i = 0; i < (int)qks.size() && !ps; ++i)
                        for (int j = i; j < (int)qks.size(); ++j)
                            if ((G.closed_out1(qks[i]) | G.closed_out1(qks[j])) == all) { ps = true; break; }
                    if (!ps) fail_ps++;
                    break;
                }
                double temp = 3.0 * (1.0 - (double)st / 250) + 0.1;
                if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt)/temp)) cur = nxt;
                else { if (uv) { G.del_arc(v, u); G.add_arc(u, v); } else { G.del_arc(u, v); G.add_arc(v, u); } }
            }
        }
        cout << "6-col n=" << n << ": fail_C3free_rem=" << fail_c3 << "/30, fail_PairSplit=" << fail_ps << "/30\n";
    }

    // 2. Test 5-colorable C3-free remainder on LARGER n = 16, 18, 20 with SA
    cout << "\n=== 2. Testing 5-Colorable n=16,18,20: exists S1 with V(H)\\N+[S1] C3-free? ===\n";
    for (int n : {16, 18, 20}) {
        int fail_c3 = 0, fail_ps = 0, min_c3 = 1e9;
        for (int rep = 0; rep < 15; ++rep) {
            Digraph G(n);
            for (int i = 0; i < n; ++i) G.color[i] = i % 5;
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (G.color[i] != G.color[j]) pairs.push_back({i, j});
            for (auto [u, v] : pairs) { if (rng() & 1) G.add_arc(u, v); else G.add_arc(v, u); }
            auto eval = [&](const Digraph &H) -> int {
                vector<uint32_t> qks;
                H.enum_max_qks(qks, 30000);
                uint32_t all = (1u << H.n) - 1u;
                int cnt = 0;
                for (uint32_t S : qks) if (!H.has_directed_3cycle(all & ~H.closed_out1(S))) cnt++;
                return cnt;
            };
            int cur = eval(G);
            min_c3 = min(min_c3, cur);
            for (int st = 0; st < 200; ++st) {
                auto [u, v] = pairs[rng() % pairs.size()];
                bool uv = G.has_arc(u, v);
                if (uv) { G.del_arc(u, v); G.add_arc(v, u); } else { G.del_arc(v, u); G.add_arc(u, v); }
                int nxt = eval(G);
                min_c3 = min(min_c3, nxt);
                if (nxt == 0) {
                    fail_c3++;
                    vector<uint32_t> qks; G.enum_max_qks(qks, 30000);
                    uint32_t all = (1u << n) - 1u;
                    bool ps = false;
                    for (int i = 0; i < (int)qks.size() && !ps; ++i)
                        for (int j = i; j < (int)qks.size(); ++j)
                            if ((G.closed_out1(qks[i]) | G.closed_out1(qks[j])) == all) { ps = true; break; }
                    if (!ps) fail_ps++;
                    break;
                }
                double temp = 3.0 * (1.0 - (double)st / 200) + 0.1;
                if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt)/temp)) cur = nxt;
                else { if (uv) { G.del_arc(v, u); G.add_arc(u, v); } else { G.del_arc(u, v); G.add_arc(v, u); } }
            }
        }
        cout << "5-col n=" << n << ": fail_C3free_rem=" << fail_c3 << "/15, fail_PairSplit=" << fail_ps << "/15, min_c3free_qks=" << min_c3 << "\n";
    }

    // 3. SA on 5-colorable Full FSQK Pair-Split on Q (general source-free 5-colorable D, n=12)
    cout << "\n=== 3. SA on 5-Colorable Full FSQK Pair-Split on Q (n=12) ===\n";
    int fail_fsqk_ps = 0;
    for (int rep = 0; rep < 30; ++rep) {
        int n = 12;
        Digraph G(n);
        for (int i = 0; i < n; ++i) G.color[i] = i % 5;
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (G.color[i] != G.color[j]) pairs.push_back({i, j});
        for (auto [u, v] : pairs) {
            int r = rng() % 10;
            if (r < 4) G.add_arc(u, v); else if (r < 8) G.add_arc(v, u);
        }
        if (!G.source_free()) continue;
        auto min_ps_pairs = [&](const Digraph &H) -> int {
            uint32_t all = (1u << H.n) - 1u;
            uint32_t ladj[32], in2[32], out2[32];
            for (int u = 0; u < H.n; ++u) {
                ladj[u] = H.out[u] | H.in[u];
                uint32_t r1 = H.in[u] | (1u << u), r2 = r1, t = r1;
                while (t) { int w = __builtin_ctz(t); t &= t - 1; r2 |= H.in[w]; }
                in2[u] = r2;
                uint32_t o1 = H.out[u] | (1u << u), o2 = o1; t = o1;
                while (t) { int w = __builtin_ctz(t); t &= t - 1; o2 |= H.out[w]; }
                out2[u] = o2;
            }
            vector<uint32_t> qks;
            function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t cand, uint32_t dom) {
                if (qks.size() >= 5000) return;
                uint32_t uncov = all & ~dom;
                if (uncov == 0) { qks.push_back(S); return; }
                int bu = -1, bc = 100;
                uint32_t t = uncov;
                while (t) {
                    int u = __builtin_ctz(t); t &= t - 1;
                    int c = __builtin_popcount(cand & in2[u]);
                    if (c == 0) return;
                    if (c < bc) { bc = c; bu = u; if (c == 1) break; }
                }
                uint32_t opts = cand & in2[bu];
                while (opts) {
                    int v = __builtin_ctz(opts); opts &= opts - 1;
                    dfs(S | (1u << v), cand & ~ladj[v] & ~(1u << v), dom | out2[v]);
                    cand &= ~(1u << v);
                }
            };
            dfs(0, all, 0);
            vector<uint32_t> mis;
            function<void(uint32_t, uint32_t, uint32_t)> bk = [&](uint32_t R, uint32_t P, uint32_t X) {
                if (mis.size() >= 100) return;
                if (P == 0 && X == 0) { mis.push_back(R); return; }
                int p = __builtin_ctz(P | X);
                uint32_t cand = P & (ladj[p] | (1u << p));
                while (cand) {
                    int v = __builtin_ctz(cand); cand &= cand - 1;
                    uint32_t nn = all & ~ladj[v] & ~(1u << v);
                    bk(R | (1u << v), P & nn, X & nn);
                    P &= ~(1u << v); X |= (1u << v);
                }
            };
            bk(0, all, 0);
            int worst = 1e9;
            for (uint32_t Q : mis) {
                int cnt = 0;
                for (int i = 0; i < (int)qks.size(); ++i) {
                    uint32_t a = qks[i] & Q;
                    if (a == 0) { cnt += 10; break; }
                    for (int j = i + 1; j < (int)qks.size(); ++j)
                        if ((a & qks[j]) == 0) { cnt++; if (cnt >= 10) break; }
                    if (cnt >= 10) break;
                }
                worst = min(worst, cnt);
                if (worst == 0) return 0;
            }
            return worst;
        };
        int cur = min_ps_pairs(G);
        for (int st = 0; st < 150; ++st) {
            auto [u, v] = pairs[rng() % pairs.size()];
            bool uv = G.has_arc(u, v), vu = G.has_arc(v, u);
            int m = rng() % 3;
            G.del_arc(u, v); G.del_arc(v, u);
            if (m == 1) G.add_arc(u, v); else if (m == 2) G.add_arc(v, u);
            if (!G.source_free()) { G.del_arc(u, v); G.del_arc(v, u); if (uv) G.add_arc(u, v); if (vu) G.add_arc(v, u); continue; }
            int nxt = min_ps_pairs(G);
            if (nxt == 0) { fail_fsqk_ps++; break; }
            if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt)/1.5)) cur = nxt;
            else { G.del_arc(u, v); G.del_arc(v, u); if (uv) G.add_arc(u, v); if (vu) G.add_arc(v, u); }
        }
    }
    cout << "5-col Full FSQK Pair-Split SA (n=12, 30 restarts): failures = " << fail_fsqk_ps << "\n";
    return 0;
}
