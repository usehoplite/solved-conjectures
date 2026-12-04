#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, inn, undir;
    vector<int> col;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0), undir(n_, 0), col(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v || col[u] == col[v]) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
        undir[u] |= (1ULL << v);
        undir[v] |= (1ULL << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (inn[i] == 0) return false;
        return true;
    }
};

// Check if a digraph (on subset mask) has an out-kernel
bool has_out_kernel(const Digraph &D, u64 sub) {
    if (sub == 0) return true;
    int n = D.n;
    bool found = false;
    auto dfs = [&](auto &&self, u64 cov, u64 avail) -> void {
        if (found) return;
        if (cov == sub) { found = true; return; }
        if (!avail) return;
        u64 mc = cov, t = avail;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= ((1ULL << u) | D.out[u]) & sub; }
        if (mc != sub) return;
        int u = __builtin_ctzll(avail);
        self(self, cov | (((1ULL << u) | D.out[u]) & sub), avail & ~((1ULL << u) | D.undir[u]));
        if (!found) self(self, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, sub);
    return found;
}

// Test 2-disjoint-QKs on 5-col and 6-col digraphs (with digons and oriented, up to n=18)
pair<int, int> count_disjoint_qk_pairs(const Digraph &D, int cap = 4000) {
    int n = D.n;
    u64 all_m = (1ULL << n) - 1;
    vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i];
        u64 o = D.out[i];
        while (o) { int j = __builtin_ctzll(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r;
        adj[i] = (1ULL << i) | D.undir[i];
    }
    vector<u64> qks;
    bool capped = false;
    auto dfs = [&](auto &&self, int v, u64 cur, u64 cov, u64 avail) -> void {
        if ((int)qks.size() >= cap) { capped = true; return; }
        if (cov == all_m) { qks.push_back(cur); return; }
        if (v >= n) return;
        u64 rem = avail & (~((1ULL << v) - 1));
        u64 mc = cov, t = rem;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; mc |= r2[u]; }
        if (mc != all_m) return;
        int u = __builtin_ctzll(rem);
        self(self, u + 1, cur | (1ULL << u), cov | r2[u], avail & ~adj[u]);
        self(self, u + 1, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, all_m);
    if (capped) return {cap, (int)qks.size()};
    int good = 0;
    for (size_t i = 0; i < qks.size(); ++i) {
        bool ok = false;
        for (size_t j = 0; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0) { ok = true; break; }
        }
        if (ok) good++;
    }
    return {good, (int)qks.size()};
}

void sa_two_disjoint(int k_col, int n, bool allow_digons, int restarts, int steps, int seed) {
    mt19937_64 rng(seed);
    int best_good = 1e9;
    Digraph bestD;
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.col[i] = i % k_col;
        // Start denser to get fewer QKs
        for (int i = 0; i < n; ++i) {
            int p = (i + 1) % n;
            while (D.col[p] == D.col[i]) p = (p + 1) % n;
            D.add_arc(p, i);
        }
        double p_arc = 0.4 + 0.15 * (r % 3);
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                if (D.col[i] == D.col[j]) continue;
                if (!allow_digons && ((D.out[j] >> i) & 1)) continue;
                if (uniform_real_distribution<double>(0, 1)(rng) < p_arc) D.add_arc(i, j);
            }
        }
        if (!D.is_source_free()) continue;
        auto cur = count_disjoint_qk_pairs(D);
        double temp = 3.0;
        for (int st = 0; st < steps; ++st) {
            int u = rng() % n, v = rng() % n;
            if (D.col[u] == D.col[v]) continue;
            Digraph G = D;
            bool has = (G.out[u] >> v) & 1;
            if (has) {
                G.out[u] &= ~(1ULL << v);
                G.inn[v] &= ~(1ULL << u);
                if (!((G.out[v] >> u) & 1)) {
                    G.undir[u] &= ~(1ULL << v);
                    G.undir[v] &= ~(1ULL << u);
                }
            } else {
                if (!allow_digons && ((G.out[v] >> u) & 1)) {
                    G.out[v] &= ~(1ULL << u);
                    G.inn[u] &= ~(1ULL << v);
                }
                G.add_arc(u, v);
            }
            if (!G.is_source_free()) continue;
            auto nxt = count_disjoint_qk_pairs(G);
            double diff = nxt.first - cur.first;
            if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / temp)) {
                D = G;
                cur = nxt;
                if (cur.first < best_good) {
                    best_good = cur.first;
                    bestD = D;
                    if (best_good == 0) {
                        cout << "!!! NO TWO DISJOINT QKs in " << k_col << "-col at n=" << n
                             << " digons=" << allow_digons << " (#minQKs=" << cur.second << ") !!!\n";
                        cout << "col: ";
                        for (int i = 0; i < n; ++i) cout << bestD.col[i] << (i + 1 == n ? "\n" : ",");
                        cout << "out: ";
                        for (int i = 0; i < n; ++i) cout << bestD.out[i] << (i + 1 == n ? "\n" : ",");
                        return;
                    }
                }
            }
            temp *= 0.997;
        }
    }
    cout << "SA 2-disjoint " << k_col << "-col n=" << n << " digons=" << allow_digons
         << ": best_good=" << best_good << "\n";
}

int main() {
    for (int k : {5, 6}) {
        for (int n : {12, 14, 16, 18}) {
            sa_two_disjoint(k, n, false, 20, 2500, 3000 * k + n);
            sa_two_disjoint(k, n, true, 12, 2000, 4000 * k + n);
        }
    }
    return 0;
}
