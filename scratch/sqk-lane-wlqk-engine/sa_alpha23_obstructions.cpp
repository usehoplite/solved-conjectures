#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> adj, in_adj, undir, out2;
    Digraph(int n_ = 0) : n(n_), adj(n_, 0), in_adj(n_, 0), undir(n_, 0), out2(n_, 0) {}
    void compute_aux() {
        in_adj.assign(n, 0);
        undir.assign(n, 0);
        out2.assign(n, 0);
        for (int u = 0; u < n; ++u) {
            uint32_t a = adj[u];
            while (a) {
                int v = __builtin_ctz(a);
                in_adj[v] |= (1u << u);
                undir[u] |= (1u << v);
                undir[v] |= (1u << u);
                a &= a - 1;
            }
        }
        for (int u = 0; u < n; ++u) {
            uint32_t m = (1u << u) | adj[u];
            uint32_t a = adj[u];
            while (a) {
                int v = __builtin_ctz(a);
                m |= adj[v];
                a &= a - 1;
            }
            out2[u] = m;
        }
    }
    bool is_source_free() const {
        for (int u = 0; u < n; ++u) if (in_adj[u] == 0) return false;
        return true;
    }
    bool is_indom_free() const {
        for (int u = 0; u < n; ++u) {
            uint32_t a = adj[u];
            while (a) {
                int v = __builtin_ctz(a);
                if ((in_adj[u] & ~in_adj[v]) == 0) return false;
                a &= a - 1;
            }
        }
        return true;
    }
    int alpha() const {
        int best = 0;
        auto dfs = [&](auto&& self, int v, int sz, uint32_t forbid) -> void {
            if (sz > best) best = sz;
            if (sz + (n - v) <= best) return;
            if (v == n) return;
            if (!((forbid >> v) & 1u)) self(self, v + 1, sz + 1, forbid | undir[v] | (1u << v));
            self(self, v + 1, sz, forbid);
        };
        dfs(dfs, 0, 0, 0);
        return best;
    }
    vector<uint32_t> find_qks(int limit = 500) const {
        uint32_t full = (1u << n) - 1u;
        vector<uint32_t> qks;
        auto dfs = [&](auto&& self, int v, uint32_t mask, uint32_t forbid, uint32_t cov2) -> void {
            if ((int)qks.size() >= limit) return;
            if (v == n) {
                if (cov2 == full) qks.push_back(mask);
                return;
            }
            if (!((forbid >> v) & 1u))
                self(self, v + 1, mask | (1u << v), forbid | undir[v] | (1u << v), cov2 | out2[v]);
            self(self, v + 1, mask, forbid, cov2);
        };
        dfs(dfs, 0, 0, 0, 0);
        return qks;
    }
    uint32_t closed_out(uint32_t q) const {
        uint32_t res = q, m = q;
        while (m) {
            int u = __builtin_ctz(m);
            res |= adj[u];
            m &= m - 1;
        }
        return res;
    }
    Digraph induced(uint32_t mask, vector<int>& orig_of) const {
        orig_of.clear();
        for (int u = 0; u < n; ++u) if ((mask >> u) & 1u) orig_of.push_back(u);
        Digraph H((int)orig_of.size());
        for (int i = 0; i < H.n; ++i) {
            int u = orig_of[i];
            for (int j = 0; j < H.n; ++j) {
                if ((adj[u] >> orig_of[j]) & 1u) H.adj[i] |= (1u << j);
            }
        }
        H.compute_aux();
        return H;
    }
};

// Count how many vertices x fail "all-lift" (i.e. B(x) != 0 and exists Q' in Q(M(x)) s.t. {x} u Q' not in Q(G))
int count_non_alllift(const Digraph& G) {
    uint32_t full = (1u << G.n) - 1u;
    int bad = 0;
    for (int x = 0; x < G.n; ++x) {
        uint32_t B = G.in_adj[x] & ~G.out2[x];
        if (B == 0) continue;
        uint32_t Mmask = full & ~((1u << x) | G.adj[x] | G.in_adj[x]);
        if (Mmask == 0) { bad++; continue; }
        vector<int> orig;
        Digraph HM = G.induced(Mmask, orig);
        auto sqs = HM.find_qks(120);
        bool fails = false;
        for (uint32_t sq : sqs) {
            uint32_t cov2 = G.out2[x];
            uint32_t tmp = sq;
            while (tmp) {
                int b = __builtin_ctz(tmp);
                cov2 |= G.out2[orig[b]];
                tmp &= tmp - 1;
            }
            if (cov2 != full) { fails = true; break; }
        }
        if (fails) bad++;
    }
    return bad;
}

// Count how many vertices x have NO Q in Q(G) containing x (outside union Q(G))
int count_outside_union_q(const Digraph& G) {
    auto qks = G.find_qks(400);
    uint32_t u = 0;
    for (uint32_t q : qks) u |= q;
    return G.n - __builtin_popcount(u);
}

void hunt_non_alllift() {
    cout << "=== 1. SA maximizing non-all-lift vertices in sf+indom-free alpha<=2 and alpha<=3 ===\n";
    mt19937 rng(4242);
    for (int max_a : {2, 3}) {
        for (int n : {8, 9, 10, 11}) {
            int best_bad = 0;
            Digraph bestG(n);
            int sf_indom_hits = 0;
            for (int r = 0; r < 30; ++r) {
                Digraph G(n);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (rng() % 100 < (max_a == 2 ? 78 : 72)) {
                            if (rng() & 1) G.adj[u] |= (1u << v);
                            else G.adj[v] |= (1u << u);
                        }
                G.compute_aux();
                while (G.alpha() > max_a) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v && !((G.undir[u] >> v) & 1u)) {
                        G.adj[u] |= (1u << v);
                        G.compute_aux();
                    }
                }
                int cur = count_non_alllift(G);
                for (int s = 0; s < 250; ++s) {
                    Digraph cand = G;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int op = rng() % 3;
                    if (op == 0) { cand.adj[u] ^= (1u << v); if ((cand.adj[u] >> v) & 1u) cand.adj[v] &= ~(1u << u); }
                    else if (op == 1) {
                        bool uv = (cand.adj[u] >> v) & 1u, vu = (cand.adj[v] >> u) & 1u;
                        cand.adj[u] = (cand.adj[u] & ~(1u << v)) | (vu ? (1u << v) : 0u);
                        cand.adj[v] = (cand.adj[v] & ~(1u << u)) | (uv ? (1u << u) : 0u);
                    } else { cand.adj[u] &= ~(1u << v); cand.adj[v] &= ~(1u << u); }
                    cand.compute_aux();
                    if (cand.alpha() > max_a) continue;
                    int cb = count_non_alllift(cand);
                    if (cb >= cur || (rng() % 15 == 0)) { G = cand; cur = cb; }
                    if (cand.is_source_free() && cand.is_indom_free()) {
                        sf_indom_hits++;
                        if (cb > best_bad) { best_bad = cb; bestG = cand; }
                    }
                }
            }
            cout << "  alpha<=" << max_a << " n=" << n << ": sf+indom hits=" << sf_indom_hits
                 << " max_non_alllift=" << best_bad << "/" << n;
            if (best_bad > 0) {
                cout << " (outside_UQ=" << count_outside_union_q(bestG) << ") adj=[";
                for (int u = 0; u < n; ++u) cout << bestG.adj[u] << (u + 1 < n ? "," : "");
                cout << "]";
            }
            cout << "\n";
        }
    }
}

int main() {
    hunt_non_alllift();
    return 0;
}
