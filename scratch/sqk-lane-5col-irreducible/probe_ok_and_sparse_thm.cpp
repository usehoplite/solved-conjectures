#include <bits/stdc++.h>
using namespace std;

struct FastD {
    int n;
    uint32_t out[24], in[24];
    FastD(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    inline void add(int u, int v) { if (u!=v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    inline void del(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const { for (int i = 0; i < n; ++i) if (!in[i]) return false; return true; }
    inline uint32_t nplus_closed(uint32_t S) const {
        uint32_t r = S; for (uint32_t t = S; t; t &= t - 1) r |= out[__builtin_ctz(t)]; return r;
    }
    inline uint32_t nplus_open(uint32_t S) const {
        uint32_t r = 0; for (uint32_t t = S; t; t &= t - 1) r |= out[__builtin_ctz(t)]; return r;
    }
    bool is_qk(uint32_t Q) const {
        for (uint32_t t = Q; t; t &= t - 1) if (out[__builtin_ctz(t)] & Q) return false;
        return nplus_closed(nplus_closed(Q)) == ((1u << n) - 1);
    }
    pair<int,int> eval_disj_pc(int cap = 30) const {
        uint32_t full = (1u << n) - 1;
        vector<pair<uint32_t,uint32_t>> qks;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t S, uint32_t ban) {
            if (qks.size() > 3000) return;
            if (idx == n) {
                uint32_t d1 = nplus_closed(S);
                if (nplus_closed(d1) == full) qks.push_back({S, d1});
                return;
            }
            dfs(idx + 1, S, ban);
            if (!((ban >> idx) & 1u)) dfs(idx + 1, S | (1u << idx), ban | out[idx] | in[idx]);
        };
        dfs(0, 0, 0);
        int best = 0, pairs = 0;
        for (size_t i = 0; i < qks.size(); ++i)
            for (size_t j = i + 1; j < qks.size(); ++j) {
                if (qks[i].first & qks[j].first) continue;
                int c = __builtin_popcount(qks[i].second | qks[j].second);
                if (c > best) best = c;
                if (c == n) { pairs++; if (pairs >= cap) return {n, pairs}; }
            }
        return {best, pairs};
    }
};

int main() {
    mt19937_64 rng(999);

    cout << "=== Test 1: SA on Source-Free Digraphs WITH an Out-Kernel K (General V\\K, n=5..12) ===\n";
    for (int n = 5; n <= 12; ++n) {
        int ce = 0, restarts = 30, steps = 500, min_pairs = 1e9, best_cov = n + 1;
        FastD ce_D(n);
        for (int r = 0; r < restarts; ++r) {
            int ksz = 1 + (rng() % min(4, n - 2));
            uint32_t K = (1u << ksz) - 1;
            FastD D(n);
            // K is independent and out-dominates V\K
            for (int v = ksz; v < n; ++v) {
                int u = rng() % ksz;
                D.add(u, v);
                for (int u2 = 0; u2 < ksz; ++u2) {
                    if ((rng() % 100) < 35) D.add(u2, v);
                    if ((rng() % 100) < 35) D.add(v, u2);
                }
            }
            for (int u = 0; u < ksz; ++u) if (D.in[u] == 0) D.add(ksz + (rng() % (n - ksz)), u);
            for (int u = ksz; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    int ch = rng() % 3;
                    if (ch == 1) D.add(u, v);
                    else if (ch == 2) D.add(v, u);
                }
            if (!D.source_free()) continue;
            auto valid = [&](const FastD& G) {
                if (!G.source_free()) return false;
                return G.nplus_closed(K) == ((1u << n) - 1);
            };
            auto cur = D.eval_disj_pc(30);
            if (cur.first < best_cov || (cur.first == best_cov && cur.second < min_pairs)) { best_cov = cur.first; min_pairs = cur.second; }
            if (cur.first < n) { ce++; ce_D = D; continue; }
            for (int st = 0; st < steps; ++st) {
                int u = rng() % n, v = rng() % n;
                if (u == v || (u < ksz && v < ksz)) continue;
                bool o1 = D.has(u, v), o2 = D.has(v, u);
                int ch = rng() % 3;
                D.del(u, v); D.del(v, u);
                if (ch == 1) D.add(u, v); else if (ch == 2) D.add(v, u);
                if (!valid(D)) { D.del(u,v); D.del(v,u); if(o1)D.add(u,v); if(o2)D.add(v,u); continue; }
                auto nxt = D.eval_disj_pc(30);
                if (nxt.first < best_cov || (nxt.first == best_cov && nxt.second < min_pairs)) { best_cov = nxt.first; min_pairs = nxt.second; }
                if (nxt.first < n) { ce++; ce_D = D; break; }
                if (nxt.second <= cur.second || (rng() % 100 < 5)) cur = nxt;
                else { D.del(u,v); D.del(v,u); if(o1)D.add(u,v); if(o2)D.add(v,u); }
            }
        }
        cout << "n=" << n << " (has out-kernel K): CEs=" << ce << "/" << restarts
             << " best_cov=" << best_cov << "/" << n << " min_pairs=" << min_pairs << "\n";
    }

    cout << "\n=== Test 2: Sparse k-Colorable (k=5,6) with Semicomplete Class-Domination T (source s) ===\n";
    // Specifically test whether Branch 2 & 3 of Lane 71 fail or hold for SPARSE k-colorable with semicomplete T!
    for (int k : {5, 6}) {
        int tested = 0, disj_ok = 0, branch2_ok = 0, has_disj_from_Cs = 0;
        for (int t = 0; t < 20000; ++t) {
            int n = k + 2 + (rng() % 4);
            vector<int> col(n);
            for (int i = 0; i < k; ++i) col[i] = i;
            for (int i = k; i < n; ++i) col[i] = rng() % k;
            uint32_t C[6] = {};
            for (int i = 0; i < n; ++i) C[col[i]] |= (1u << i);
            FastD D(n);
            // Build a tournament on {0..k-1} with 0 as source (0 => j for all j>0)
            int T[6][6] = {};
            for (int j = 1; j < k; ++j) T[0][j] = 1;
            for (int i = 1; i < k; ++i)
                for (int j = i + 1; j < k; ++j)
                    if (rng() & 1) T[i][j] = 1; else T[j][i] = 1;
            // Populate SPARSE arcs respecting T: if T[i][j], every v in C[j] gets >=1 in-neighbor in C[i]
            for (int i = 0; i < k; ++i)
                for (int j = 0; j < k; ++j) if (T[i][j]) {
                    vector<int> ci, cj;
                    for (int u = 0; u < n; ++u) if (col[u] == i) ci.push_back(u);
                    for (int v = 0; v < n; ++v) if (col[v] == j) cj.push_back(v);
                    for (int v : cj) {
                        int u = ci[rng() % ci.size()];
                        D.add(u, v);
                    }
                    // Add a few random extra arcs in either direction
                    for (int u : ci) for (int v : cj) {
                        if (!D.has(u, v) && (rng() % 100) < 25) D.add(u, v);
                        if (!D.has(u, v) && (rng() % 100) < 25) D.add(v, u);
                    }
                }
            // Ensure C[0] has in-neighbors so D is source-free
            for (int u = 0; u < n; ++u) if (col[u] == 0 && D.in[u] == 0) {
                int v = 1 + (rng() % (n - 1));
                while (col[v] == 0) v = rng() % n;
                D.add(v, u);
            }
            if (!D.source_free()) continue;
            // Verify T[0][j] really holds (N^+[C[0]] == V)
            if (D.nplus_closed(C[0]) != ((1u << n) - 1)) continue;
            tested++;
            // Check if there is a QK disjoint from C[0]
            auto [cov, pairs] = D.eval_disj_pc(5);
            if (cov == n) disj_ok++;
            // Check if some C[m] (m>0) is a QK
            bool b2 = false;
            for (int m = 1; m < k; ++m) if (D.is_qk(C[m])) { b2 = true; break; }
            if (b2) branch2_ok++;
            // Check if ANY QK is disjoint from C[0]
            bool has_d = false;
            uint32_t full = (1u << n) - 1;
            function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t S, uint32_t ban) {
                if (has_d) return;
                if (idx == n) { if (D.nplus_closed(D.nplus_closed(S)) == full) has_d = true; return; }
                dfs(idx + 1, S, ban);
                if (col[idx] != 0 && !((ban >> idx) & 1u)) dfs(idx + 1, S | (1u << idx), ban | D.out[idx] | D.in[idx]);
            };
            dfs(0, 0, 0);
            if (has_d) has_disj_from_Cs++;
        }
        cout << "k=" << k << " (sparse semicomplete T w/ source): tested=" << tested
             << " disj_pc=" << disj_ok << " has_QK_disj_from_Cs=" << has_disj_from_Cs
             << " some_Cm_is_QK=" << branch2_ok << "\n";
    }
    return 0;
}
