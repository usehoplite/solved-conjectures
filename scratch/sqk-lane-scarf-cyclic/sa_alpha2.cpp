#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out_adj, in_adj;
    Digraph(int n_ = 0) : n(n_), out_adj(n_, 0), in_adj(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out_adj[u] |= (1ULL << v);
        in_adj[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out_adj[u] &= ~(1ULL << v);
        in_adj[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out_adj[u] >> v) & 1ULL; }
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in_adj[v] == 0) return false;
        return true;
    }
    uint64_t Nplus_closed(uint64_t S) const {
        uint64_t res = S, tmp = S;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; res |= out_adj[u]; }
        return res;
    }
    uint64_t Npp_closed(uint64_t S) const { return Nplus_closed(Nplus_closed(S)); }
    bool has_indep_3() const {
        vector<uint64_t> undir(n, 0);
        for (int u = 0; u < n; ++u) undir[u] = out_adj[u] | in_adj[u] | (1ULL << u);
        uint64_t full = (1ULL << n) - 1;
        for (int a = 0; a < n; ++a) {
            uint64_t cand_b = full & ~undir[a];
            cand_b &= ~((1ULL << (a + 1)) - 1);
            while (cand_b) {
                int b = __builtin_ctzll(cand_b); cand_b &= cand_b - 1;
                if (cand_b & ~undir[b]) return true;
            }
        }
        return false;
    }
    vector<uint64_t> all_qks() const {
        uint64_t full = (1ULL << n) - 1;
        vector<uint64_t> qks;
        for (int u = 0; u < n; ++u) {
            if (Npp_closed(1ULL << u) == full) qks.push_back(1ULL << u);
        }
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (has_arc(u, v) || has_arc(v, u)) continue;
                uint64_t m = (1ULL << u) | (1ULL << v);
                if (Npp_closed(m) == full) qks.push_back(m);
            }
        }
        return qks;
    }
};

// Objective: minimum over Q in Q(D) of (# of Q' in Q(D) disjoint from Q).
// We want to minimize this to 0!
int min_disjoint_partners(const Digraph& D) {
    auto qks = D.all_qks();
    if (qks.empty()) return 999;
    int best = 999;
    for (uint64_t q : qks) {
        int cnt = 0;
        for (uint64_t q2 : qks) if ((q & q2) == 0) cnt++;
        best = min(best, cnt);
    }
    return best;
}

int main() {
    mt19937 rng(20261204);
    for (int allow_digons : {0, 1}) {
        for (int n : {5, 6, 7, 8, 9, 10, 11, 12}) {
            int global_best = 999;
            Digraph best_D(n);
            int restarts = 80;
            int steps = 1500;
            for (int r = 0; r < restarts; ++r) {
                Digraph cur(n);
                // Start from random source-free tournament (always alpha=1)
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (rng() & 1) cur.add_arc(u, v); else cur.add_arc(v, u);
                while (!cur.is_source_free()) {
                    for (int v = 0; v < n; ++v) if (cur.in_adj[v] == 0) {
                        int u = rng() % n;
                        if (u == v) u = (v + 1) % n;
                        cur.del_arc(v, u); cur.add_arc(u, v);
                    }
                }
                int cur_val = min_disjoint_partners(cur);
                if (cur_val < global_best) { global_best = cur_val; best_D = cur; }

                for (int s = 0; s < steps; ++s) {
                    Digraph nxt = cur;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (!allow_digons) {
                        int st = (nxt.has_arc(u, v) ? 1 : 0) + (nxt.has_arc(v, u) ? 2 : 0);
                        int nst = (st + 1 + rng() % 2) % 3;
                        nxt.del_arc(u, v); nxt.del_arc(v, u);
                        if (nst == 1) nxt.add_arc(u, v);
                        else if (nst == 2) nxt.add_arc(v, u);
                    } else {
                        if (nxt.has_arc(u, v)) nxt.del_arc(u, v);
                        else nxt.add_arc(u, v);
                    }
                    if (!nxt.is_source_free() || nxt.has_indep_3()) continue;
                    int nv = min_disjoint_partners(nxt);
                    double temp = 1.5 * (1.0 - (double)s / steps) + 0.05;
                    if (nv <= cur_val || ((double)(rng() % 10000) / 10000.0) < exp((cur_val - nv) / temp)) {
                        cur = nxt; cur_val = nv;
                        if (cur_val < global_best) { global_best = cur_val; best_D = cur; }
                    }
                    if (global_best == 0) break;
                }
                if (global_best == 0) break;
            }
            cout << "SA alpha<=2 (digons=" << allow_digons << ", n=" << n << "): min_disjoint_partners=" << global_best << "\n";
            if (global_best == 0) {
                auto qks = best_D.all_qks();
                cout << "  FOUND COUNTEREXAMPLE! |QKs|=" << qks.size() << "\n  Arcs: ";
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v)
                        if (best_D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
                cout << "\n  QKs: ";
                for (uint64_t q : qks) {
                    cout << "{";
                    for (int u = 0; u < n; ++u) if (q & (1ULL << u)) cout << u << ",";
                    cout << "} ";
                }
                cout << "\n";
            }
        }
    }
    return 0;
}
