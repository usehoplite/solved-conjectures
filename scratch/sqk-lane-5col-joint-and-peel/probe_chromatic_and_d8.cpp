#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;
using u64 = uint64_t;

struct Digraph {
    int n;
    u32 out[32]{};
    u32 in[32]{};
    int col[32]{};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = 0; }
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
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 Np_closed(u32 S) const {
        u32 res = S;
        u32 x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; res |= out[v]; }
        return res;
    }
    u32 Npp_closed(u32 S) const {
        return Np_closed(Np_closed(S));
    }
    bool is_indep(u32 S) const {
        u32 x = S;
        while (x) {
            int v = __builtin_ctz(x); x &= x - 1;
            if (out[v] & S) return false;
        }
        return true;
    }
    bool is_qk(u32 S) const {
        u32 all = (1u << n) - 1u;
        return is_indep(S) && (Npp_closed(S) == all);
    }
};

// Enumerate all QKs of D (for n <= 16)
void enum_qks(const Digraph& D, vector<u32>& qks) {
    qks.clear();
    u32 all = (1u << D.n) - 1u;
    // Branch on independent sets, pruning if remaining vertices cannot 2-dominate?
    // For n <= 14, simple Bron-Kerbosch / DFS on independent sets is very fast.
    u32 adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = D.out[i] | D.in[i];
    function<void(int, u32, u32)> dfs = [&](int idx, u32 cur, u32 avail) {
        if (D.Npp_closed(cur) == all) {
            qks.push_back(cur);
            // supersets can also be QKs (if still indep)
        }
        u32 rem = avail & (~((1u << idx) - 1u));
        while (rem) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(v + 1, cur | (1u << v), avail & ~adj[v] & ~(1u << v));
        }
    };
    dfs(0, 0, all);
}

// Returns {num_disj_pairs, num_np_cover_pairs}
pair<int,int> count_pairs(const Digraph& D, const vector<u32>& qks) {
    u32 all = (1u << D.n) - 1u;
    int m = (int)qks.size();
    vector<u32> np(m);
    for (int i = 0; i < m; ++i) np[i] = D.Np_closed(qks[i]);
    int disj = 0, cov = 0;
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0) {
                disj++;
                if ((np[i] | np[j]) == all) cov++;
            }
        }
    }
    return {disj, cov};
}

// Compute best (max |N+[Q1] u N+[Q2]|) over all disjoint QK pairs
int best_np_cover_size(const Digraph& D, const vector<u32>& qks) {
    int m = (int)qks.size();
    vector<u32> np(m);
    for (int i = 0; i < m; ++i) np[i] = D.Np_closed(qks[i]);
    int best = -1;
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0) {
                int c = __builtin_popcount(np[i] | np[j]);
                if (c > best) best = c;
            }
        }
    }
    return best;
}

Digraph random_kcol(mt19937_64& rng, int n, int k, double p, bool allow_digons) {
    Digraph D;
    while (true) {
        D.clear(n);
        for (int i = 0; i < n; ++i) D.col[i] = (i < k) ? i : (int)(rng() % k);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (D.col[u] == D.col[v]) continue;
                if (allow_digons) {
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(u, v);
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(v, u);
                } else {
                    double r = uniform_real_distribution<double>(0,1)(rng);
                    if (r < p) {
                        if (rng() & 1) D.add_arc(u, v);
                        else D.add_arc(v, u);
                    }
                }
            }
        }
        if (D.source_free()) return D;
    }
}

void sa_search_kcol(int k, int n, bool allow_digons, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    vector<u32> qks;
    int best_gap = 0; // n - best_np_cover_size
    int min_cov_pairs = 1e9;
    int min_disj_pairs = 1e9;
    Digraph bestD;
    bool found_ce = false;
    int total_evals = 0;

    for (int r = 0; r < restarts && !found_ce; ++r) {
        double p = allow_digons ? (0.3 + 0.4 * (r % 3) / 2.0) : (0.6 + 0.35 * (r % 3) / 2.0);
        Digraph D = random_kcol(rng, n, k, p, allow_digons);
        enum_qks(D, qks);
        auto [disj, cov] = count_pairs(D, qks);
        int bsz = best_np_cover_size(D, qks);
        // Energy: minimize cov (or if cov==0, maximize n - bsz)
        auto energy = [&](int d, int c, int b) -> double {
            if (c == 0) return -1000.0 - 100.0 * (n - b);
            return (double)c + 0.001 * d;
        };
        double curE = energy(disj, cov, bsz);
        total_evals++;
        if (cov < min_cov_pairs) { min_cov_pairs = cov; bestD = D; }
        if (disj < min_disj_pairs) min_disj_pairs = disj;
        if (cov == 0) { found_ce = true; best_gap = n - bsz; bestD = D; break; }

        for (int s = 0; s < steps; ++s) {
            // Mutate one pair (u, v) with col[u] != col[v]
            int u = rng() % n, v = rng() % n;
            if (u == v || D.col[u] == D.col[v]) continue;
            Digraph N = D;
            if (allow_digons) {
                if (N.has_arc(u, v)) N.del_arc(u, v); else N.add_arc(u, v);
            } else {
                int mode = rng() % 3;
                if (mode == 0) {
                    if (N.has_arc(u, v)) { N.del_arc(u, v); N.add_arc(v, u); }
                    else if (N.has_arc(v, u)) { N.del_arc(v, u); N.add_arc(u, v); }
                    else { N.add_arc(u, v); }
                } else if (mode == 1) {
                    if (N.has_arc(u, v)) N.del_arc(u, v);
                    else if (!N.has_arc(v, u)) N.add_arc(u, v);
                } else {
                    N.del_arc(u, v); N.del_arc(v, u);
                    if (rng() & 1) N.add_arc(u, v); else N.add_arc(v, u);
                }
            }
            if (!N.source_free()) continue;
            enum_qks(N, qks);
            auto [nd, nc] = count_pairs(N, qks);
            int nb = best_np_cover_size(N, qks);
            total_evals++;
            double nE = energy(nd, nc, nb);
            double T = max(0.05, 5.0 * (1.0 - (double)s / steps));
            if (nE <= curE || uniform_real_distribution<double>(0,1)(rng) < exp((curE - nE) / T)) {
                D = N; curE = nE; disj = nd; cov = nc; bsz = nb;
                if (cov < min_cov_pairs) { min_cov_pairs = cov; bestD = D; }
                if (disj < min_disj_pairs) min_disj_pairs = disj;
                if (cov == 0) { found_ce = true; best_gap = n - bsz; bestD = D; break; }
            }
        }
    }
    cout << "k=" << k << " n=" << n << " dig=" << allow_digons
         << " evals=" << total_evals
         << " min_cov=" << min_cov_pairs
         << " min_disj=" << min_disj_pairs
         << " found_CE=" << found_ce << "\n";
    if (found_ce) {
        enum_qks(bestD, qks);
        cout << "  FOUND COUNTEREXAMPLE! n=" << bestD.n << " |QKs|=" << qks.size()
             << " best_cover=" << best_np_cover_size(bestD, qks) << "/" << bestD.n << "\n";
        cout << "  colors: ";
        for (int i = 0; i < bestD.n; ++i) cout << bestD.col[i] << " ";
        cout << "\n  arcs: ";
        for (int u = 0; u < bestD.n; ++u)
            for (int v = 0; v < bestD.n; ++v)
                if (bestD.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
        cout << "\n";
    }
}

int main() {
    cout << "=== Testing 6-colorable 2-Disjoint-QK N+-Cover ===\n";
    for (int n : {6, 7, 8, 9, 10}) {
        sa_search_kcol(6, n, false, 40, 2000, 1000 + n);
        sa_search_kcol(6, n, true, 40, 2000, 2000 + n);
    }
    cout << "=== Testing 5-colorable 2-Disjoint-QK N+-Cover ===\n";
    for (int n : {5, 6, 7, 8, 9, 10}) {
        sa_search_kcol(5, n, false, 40, 2000, 3000 + n);
        sa_search_kcol(5, n, true, 40, 2000, 4000 + n);
    }
    return 0;
}
