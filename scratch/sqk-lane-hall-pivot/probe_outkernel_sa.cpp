#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[18], in[18];
    Digraph(int n_ = 0) : n(n_) { for (int i = 0; i < 18; ++i) out[i] = in[i] = 0; }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void remove_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const { for (int i = 0; i < n; ++i) if (!in[i]) return false; return true; }
};

int min_qk_size(const Digraph& D, int cutoff) {
    uint32_t reach2[18], adj[18];
    uint32_t all_m = (1u << D.n) - 1;
    for (int i = 0; i < D.n; ++i) {
        uint32_t r = (1u << i) | D.out[i];
        uint32_t o = D.out[i];
        while (o) { int j = __builtin_ctz(o); o &= o - 1; r |= D.out[j]; }
        reach2[i] = r;
        adj[i] = (1u << i) | D.out[i] | D.in[i];
    }
    int best = cutoff + 1;
    auto dfs = [&](auto&& self, int v, int sz, uint32_t cov, uint32_t avail) -> void {
        if (sz >= best) return;
        if (cov == all_m) { best = sz; return; }
        if (v >= D.n) return;
        uint32_t rem = avail & (~((1u << v) - 1));
        uint32_t mc = cov, t = rem;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; mc |= reach2[u]; }
        if (mc != all_m) return;
        int u = __builtin_ctz(rem);
        self(self, u + 1, sz + 1, cov | reach2[u], avail & ~adj[u]);
        self(self, u + 1, sz, cov, avail & ~(1u << u));
    };
    dfs(dfs, 0, 0, 0, all_m);
    return best;
}

int main() {
    mt19937_64 rng(2026);
    uniform_real_distribution<double> U(0.0, 1.0);

    // Fix Q = {0..k-1} as an independent set, V\Q = {k..n-1}.
    // Constraint 1: Q is an out-kernel (every v in V\Q has in-neighbor in Q).
    // Constraint 2: N^-(0) = N^-(1) = {k} (so Q violates H1!).
    // Constraint 3: D is source-free.
    // Goal: maximize min_qk_size(D) up to k!
    for (int ori = 1; ori >= 0; --ori) {
        for (auto [k, n] : vector<pair<int,int>>{{3, 7}, {3, 8}, {4, 8}, {4, 9}, {4, 10}, {5, 10}, {5, 11}, {5, 12}}) {
            bool hit = false;
            int best_seen = 0;
            for (int restart = 0; restart < 120 && !hit; ++restart) {
                Digraph D(n);
                D.add_arc(k, 0);
                D.add_arc(k, 1);
                for (int v = k; v < n; ++v) {
                    int q = (v == k) ? 2 : (rng() % k);
                    D.add_arc(q, v);
                }
                for (int q = 2; q < k; ++q) {
                    int v = k + (rng() % (n - k));
                    if (ori && D.has_arc(q, v)) v = k + ((v - k + 1) % (n - k));
                    D.add_arc(v, q);
                }
                int cur = min_qk_size(D, k);
                best_seen = max(best_seen, cur);
                if (cur >= k) { hit = true; cout << "HIT! ori=" << ori << " k=" << k << " n=" << n << " out=["; for(int i=0;i<n;++i) cout<<(i?",":"")<<D.out[i]; cout<<"]\n"; break; }

                for (int step = 0; step < 300; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (u < k && v < k) continue; // keep Q independent
                    if (v == 0 || v == 1) continue; // keep N^-(0)=N^-(1)={k}
                    Digraph nxt = D;
                    if (nxt.has_arc(u, v)) nxt.remove_arc(u, v);
                    else {
                        if (ori && nxt.has_arc(v, u)) continue;
                        nxt.add_arc(u, v);
                    }
                    // Check constraints: source-free and Q is out-kernel
                    if (!nxt.is_source_free()) continue;
                    uint32_t q_mask = (1u << k) - 1;
                    bool ok = true;
                    for (int w = k; w < n; ++w) if ((nxt.in[w] & q_mask) == 0) { ok = false; break; }
                    if (!ok) continue;

                    int nm = min_qk_size(nxt, k);
                    best_seen = max(best_seen, nm);
                    if (nm >= k) {
                        hit = true;
                        cout << "HIT! ori=" << ori << " k=" << k << " n=" << n << " out=[";
                        for (int i = 0; i < n; ++i) cout << (i ? "," : "") << nxt.out[i];
                        cout << "]\n";
                        break;
                    }
                    if (nm >= cur || U(rng) < 0.15) { D = nxt; cur = nm; }
                }
            }
            if (!hit) cout << "NO HIT: ori=" << ori << " k=" << k << " n=" << n << " (max min_qk seen=" << best_seen << "/" << k << ")\n";
        }
    }
    return 0;
}
