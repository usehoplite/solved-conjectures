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
    // Check if induced subdigraph on `mask` is out-KP (for small |mask| <= 12)
    bool is_out_kp(uint32_t mask) const {
        // Check if every nonempty subset sub of mask has an out-1-kernel
        // Fast check: if mask has no odd directed cycle (symmetric-free), it's out-KP.
        // Exact check for |mask| <= 12:
        vector<int> verts;
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1) verts.push_back(i);
        int m = verts.size();
        if (m <= 2) return true;
        uint32_t lout[16] = {0};
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < m; ++j)
                if (has_arc(verts[i], verts[j])) lout[i] |= (1u << j);
        // Check every induced subdigraph
        for (uint32_t sub = 1; sub < (1u << m); ++sub) {
            if (__builtin_popcount(sub) <= 2) continue;
            bool has_k = false;
            for (uint32_t K = sub; K; K = (K - 1) & sub) {
                bool indep = true;
                uint32_t dom = K, t = K;
                while (t) {
                    int v = __builtin_ctz(t); t &= t - 1;
                    if (lout[v] & K) { indep = false; break; }
                    dom |= (lout[v] & sub);
                }
                if (indep && dom == sub) { has_k = true; break; }
            }
            if (!has_k) return false;
        }
        return true;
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
    mt19937 rng(5555);

    // Test 1: Does EVERY 5-colorable H have a QK S1 such that V(H) \ N+[S1] is out-KP?!
    cout << "=== TEST 1: Does EVERY 5-colorable H have a QK S1 with V(H)\\N+[S1] out-KP? ===\n";
    for (int n : {10, 12}) {
        int fail_kp = 0, fail_ps = 0;
        for (int rep = 0; rep < 30; ++rep) {
            Digraph G(n);
            for (int i = 0; i < n; ++i) G.color[i] = i % 5;
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (G.color[i] != G.color[j]) pairs.push_back({i, j});
            for (auto [u, v] : pairs) {
                if (rng() & 1) G.add_arc(u, v); else G.add_arc(v, u);
            }
            auto count_kp_qks = [&](const Digraph &H) -> int {
                vector<uint32_t> qks;
                H.enum_max_qks(qks, 30000);
                uint32_t all = (1u << H.n) - 1u;
                int cnt = 0;
                for (uint32_t S : qks) {
                    uint32_t rem = all & ~H.closed_out1(S);
                    if (H.is_out_kp(rem)) cnt++;
                }
                return cnt;
            };
            int cur = count_kp_qks(G);
            for (int st = 0; st < 200; ++st) {
                auto [u, v] = pairs[rng() % pairs.size()];
                bool uv = G.has_arc(u, v);
                if (uv) { G.del_arc(u, v); G.add_arc(v, u); }
                else { G.del_arc(v, u); G.add_arc(u, v); }
                int nxt = count_kp_qks(G);
                if (nxt == 0) {
                    fail_kp++;
                    // Check if Pair-Split still holds on this G!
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
                    if (uv) { G.del_arc(v, u); G.add_arc(u, v); }
                    else { G.del_arc(u, v); G.add_arc(v, u); }
                }
            }
        }
        cout << "5-col n=" << n << ": fail_outKP_rem=" << fail_kp << "/30, fail_PairSplit=" << fail_ps << "/30\n";
    }

    // Test 2: 5-Colorable Full FSQK (Pair-Split on arbitrary Q in general 5-colorable source-free D!)
    cout << "\n=== TEST 2: 5-Colorable Full FSQK (Pair-Split on Q: exists F1, F2 in Q(D) with F1 cap F2 cap Q = empty) ===\n";
    for (int n : {10, 12, 14}) {
        int trials = 0, fail_ps_Q = 0;
        for (int rep = 0; rep < 300; ++rep) {
            Digraph G(n);
            for (int i = 0; i < n; ++i) G.color[i] = i % 5;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (G.color[i] != G.color[j]) {
                        int r = rng() % 10;
                        if (r < 4) G.add_arc(i, j);
                        else if (r < 8) G.add_arc(j, i);
                    }
            if (!G.source_free()) continue;
            trials++;
            // Find ALL QKs (minimal QKs suffice for avoiding Q!)
            vector<uint32_t> qks;
            // Wait: for F1 cap F2 cap Q = empty, smaller F is better! So enumerate minimal QKs (or all QKs)
            uint32_t all = (1u << n) - 1u;
            uint32_t ladj[32], in2[32], out2[32];
            for (int u = 0; u < n; ++u) {
                ladj[u] = G.out[u] | G.in[u];
                uint32_t r1 = G.in[u] | (1u << u), r2 = r1, t = r1;
                while (t) { int w = __builtin_ctz(t); t &= t - 1; r2 |= G.in[w]; }
                in2[u] = r2;
                uint32_t o1 = G.out[u] | (1u << u), o2 = o1; t = o1;
                while (t) { int w = __builtin_ctz(t); t &= t - 1; o2 |= G.out[w]; }
                out2[u] = o2;
            }
            function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t cand, uint32_t dom) {
                if (qks.size() >= 10000) return;
                uint32_t uncov = all & ~dom;
                if (uncov == 0) { qks.push_back(S); return; }
                int best_u = -1, best_c = 100;
                uint32_t t = uncov;
                while (t) {
                    int u = __builtin_ctz(t); t &= t - 1;
                    int c = __builtin_popcount(cand & in2[u]);
                    if (c == 0) return;
                    if (c < best_c) { best_c = c; best_u = u; if (c == 1) break; }
                }
                uint32_t opts = cand & in2[best_u];
                while (opts) {
                    int v = __builtin_ctz(opts); opts &= opts - 1;
                    dfs(S | (1u << v), cand & ~ladj[v] & ~(1u << v), dom | out2[v]);
                    cand &= ~(1u << v);
                }
            };
            dfs(0, all, 0);
            // Check ALL maximal independent sets Q of G!
            vector<uint32_t> mis;
            function<void(uint32_t, uint32_t, uint32_t)> bk = [&](uint32_t R, uint32_t P, uint32_t X) {
                if (mis.size() >= 200) return;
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
            bool bad = false;
            for (uint32_t Q : mis) {
                bool ok = false;
                for (int i = 0; i < (int)qks.size() && !ok; ++i) {
                    uint32_t a = qks[i] & Q;
                    if (a == 0) { ok = true; break; }
                    for (int j = i + 1; j < (int)qks.size(); ++j)
                        if ((a & qks[j]) == 0) { ok = true; break; }
                }
                if (!ok) { bad = true; break; }
            }
            if (bad) fail_ps_Q++;
        }
        cout << "5-col general sf n=" << n << " (" << trials << " trials): fail_PairSplit_on_some_Q = " << fail_ps_Q << "\n";
    }
    return 0;
}
