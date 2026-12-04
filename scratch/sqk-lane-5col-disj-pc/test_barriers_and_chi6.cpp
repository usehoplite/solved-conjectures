#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24];
    uint32_t in[24];
    uint32_t full;
    Digraph(int n_ = 0) : n(n_), full((1u << n_) - 1u) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    inline uint32_t closed_out(uint32_t S) const {
        uint32_t res = S;
        for (uint32_t x = S; x; x &= x - 1) res |= out[__builtin_ctz(x)];
        return res;
    }
};

struct EvalRes {
    int num_qks = 0, num_ok = 0, num_pc = 0, num_disj_pc = 0, max_qk_cov = 0;
    double energy = 0.0;
};

static void dfs_is(const Digraph& D, const uint32_t* adj, uint32_t cur,
                   uint32_t avail, vector<pair<uint32_t, uint32_t>>& qks) {
    if (cur != 0) {
        uint32_t c1 = D.closed_out(cur);
        if (D.closed_out(c1) == D.full) qks.push_back({cur, c1});
    }
    uint32_t rem = avail;
    while (rem) {
        int v = __builtin_ctz(rem);
        rem &= rem - 1;
        dfs_is(D, adj, cur | (1u << v), rem & ~adj[v], qks);
    }
}

EvalRes evaluate(const Digraph& D, vector<pair<uint32_t, uint32_t>>& qks) {
    qks.clear();
    uint32_t adj[24];
    for (int i = 0; i < D.n; ++i) adj[i] = D.out[i] | D.in[i];
    dfs_is(D, adj, 0, D.full, qks);
    EvalRes r;
    r.num_qks = (int)qks.size();
    double e = 0.0;
    for (int i = 0; i < r.num_qks; ++i) {
        int cov1 = __builtin_popcount(qks[i].second);
        if (cov1 > r.max_qk_cov) r.max_qk_cov = cov1;
        if (qks[i].second == D.full) { r.num_ok++; r.num_pc++; e += 200.0; }
        for (int j = i + 1; j < r.num_qks; ++j) {
            uint32_t u = qks[i].second | qks[j].second;
            bool disj = ((qks[i].first & qks[j].first) == 0);
            if (u == D.full) {
                r.num_pc++;
                if (disj) { r.num_disj_pc++; e += 100.0; }
                else e += 15.0;
            } else if (disj) {
                int miss = D.n - __builtin_popcount(u);
                if (miss == 1) e += 3.0;
                else if (miss == 2) e += 0.2;
            }
        }
    }
    e += 2.0 * max(0, r.max_qk_cov - (D.n * 2) / 3);
    r.energy = e;
    return r;
}

void dump_ce(const string& tag, const Digraph& D, const EvalRes& r, const vector<int>& part) {
    #pragma omp critical
    {
        cout << "!!! COUNTEREXAMPLE [" << tag << "] n=" << D.n
             << " qks=" << r.num_qks << " ok=" << r.num_ok
             << " pc=" << r.num_pc << " disj_pc=" << r.num_disj_pc << "\n";
        cout << "PARTS:";
        for (int p : part) cout << " " << p;
        cout << "\nARCS:";
        for (int u = 0; u < D.n; ++u)
            for (int v = 0; v < D.n; ++v)
                if ((D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
        cout << "\n" << flush;
    }
}

// Allowed pairs with mode:
// mode_pair[e] = 0 -> can be {none, u->v, v->u} (or digon)
// mode_pair[e] = 1 -> FIXED u->v (for acyclic block or fixed P7-e)
// mode_pair[e] = 2 -> can be {none, u->v} (acyclic block optional arc!)
void run_structured_sa(const string& tag, int n, const vector<int>& part,
                       const vector<tuple<int,int,int>>& pairs,
                       bool allow_digons, int restarts, int steps, uint64_t base_seed) {
    int m = (int)pairs.size();
    int best_dpc = 1e9, best_pc = 1e9;
    atomic<bool> found(false);

    #pragma omp parallel for schedule(dynamic)
    for (int r = 0; r < restarts; ++r) {
        if (found.load()) continue;
        mt19937_64 rng(base_seed + r * 1000003ULL);
        vector<int> st(m, 0);
        Digraph D(n);
        double p_edge = 0.70 + 0.25 * (r % 3) / 2.0;
        for (int e = 0; e < m; ++e) {
            auto [u, v, pm] = pairs[e];
            if (pm == 1) {
                st[e] = 1; D.add_arc(u, v);
            } else if (pm == 2) {
                if (uniform_real_distribution<double>(0,1)(rng) < p_edge) { st[e] = 1; D.add_arc(u, v); }
                else st[e] = 0;
            } else {
                if (uniform_real_distribution<double>(0,1)(rng) < p_edge) {
                    int s = allow_digons ? (1 + (rng() % 3)) : (1 + (rng() % 2));
                    st[e] = s;
                    if (s == 1 || s == 3) D.add_arc(u, v);
                    if (s == 2 || s == 3) D.add_arc(v, u);
                }
            }
        }
        // repair sources
        for (int g = 0; g < 100 && !D.is_source_free(); ++g) {
            for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
                vector<int> inc;
                for (int e = 0; e < m; ++e) {
                    auto [a, b, pm] = pairs[e];
                    if (pm == 1) continue;
                    if (pm == 2 && b == v) inc.push_back(e);
                    if (pm == 0 && (a == v || b == v)) inc.push_back(e);
                }
                if (inc.empty()) break;
                int e = inc[rng() % inc.size()];
                auto [a, b, pm] = pairs[e];
                D.del_arc(a, b); D.del_arc(b, a);
                if (pm == 2) { st[e] = 1; D.add_arc(a, b); }
                else {
                    st[e] = (a == v) ? 2 : 1;
                    if (st[e] == 1) D.add_arc(a, b); else D.add_arc(b, a);
                }
            }
        }
        if (!D.is_source_free()) continue;
        vector<pair<uint32_t, uint32_t>> qks;
        EvalRes cur = evaluate(D, qks);
        int loc_dpc = cur.num_disj_pc, loc_pc = cur.num_pc;
        if (cur.num_disj_pc == 0 || cur.num_pc == 0) {
            found.store(true);
            dump_ce(tag, D, cur, part);
            continue;
        }
        vector<int> mutable_edges;
        for (int e = 0; e < m; ++e) if (get<2>(pairs[e]) != 1) mutable_edges.push_back(e);
        if (mutable_edges.empty()) continue;

        for (int step = 0; step < steps && !found.load(); ++step) {
            double temp = 15.0 * pow(0.005, (double)step / steps);
            int e = mutable_edges[rng() % mutable_edges.size()];
            auto [u, v, pm] = pairs[e];
            int old_s = st[e];
            int new_s;
            if (pm == 2) new_s = 1 - old_s;
            else {
                int max_s = allow_digons ? 4 : 3;
                new_s = (old_s + 1 + (rng() % (max_s - 1))) % max_s;
            }
            D.del_arc(u, v); D.del_arc(v, u);
            if (new_s == 1 || new_s == 3) D.add_arc(u, v);
            if (new_s == 2 || new_s == 3) D.add_arc(v, u);
            if (!D.is_source_free()) {
                D.del_arc(u, v); D.del_arc(v, u);
                if (old_s == 1 || old_s == 3) D.add_arc(u, v);
                if (old_s == 2 || old_s == 3) D.add_arc(v, u);
                continue;
            }
            EvalRes nxt = evaluate(D, qks);
            double delta = nxt.energy - cur.energy;
            if (delta <= 0 || uniform_real_distribution<double>(0,1)(rng) < exp(-delta / temp)) {
                st[e] = new_s;
                cur = nxt;
                loc_dpc = min(loc_dpc, cur.num_disj_pc);
                loc_pc = min(loc_pc, cur.num_pc);
                if (cur.num_disj_pc == 0 || cur.num_pc == 0) {
                    found.store(true);
                    dump_ce(tag, D, cur, part);
                    break;
                }
            } else {
                D.del_arc(u, v); D.del_arc(v, u);
                if (old_s == 1 || old_s == 3) D.add_arc(u, v);
                if (old_s == 2 || old_s == 3) D.add_arc(v, u);
            }
        }
        #pragma omp critical
        {
            best_dpc = min(best_dpc, loc_dpc);
            best_pc = min(best_pc, loc_pc);
        }
    }
    cout << setw(28) << left << tag << " n=" << setw(2) << n
         << " | min_disj_pc=" << setw(3) << best_dpc << " min_pc=" << setw(3) << best_pc << "\n" << flush;
}

int main() {
    cout << "=== 1. Sanity Check: 7-colorable n=7 (should find P_7 immediately!) ===\n";
    {
        vector<int> part = {0,1,2,3,4,5,6};
        vector<tuple<int,int,int>> pairs;
        for (int i = 0; i < 7; ++i)
            for (int j = i + 1; j < 7; ++j) pairs.push_back({i, j, 0});
        run_structured_sa("SANITY_7col_n7", 7, part, pairs, false, 16, 4000, 12345);
    }

    cout << "\n=== 2. Unbalanced 6-Colorable SA (incl. near-P7 color profiles) ===\n";
    vector<vector<int>> profiles = {
        {0,0,0,1,2,3,4,5},
        {0,0,1,1,2,3,4,5},
        {0,0,0,0,1,2,3,4,5},
        {0,0,0,1,1,2,3,4,5},
        {0,0,1,1,2,2,3,4,5},
        {0,0,0,1,1,2,2,3,4,5},
        {0,0,0,0,1,1,2,3,4,5},
        {0,0,1,1,2,2,3,3,4,5},
        {0,0,0,1,1,1,2,2,3,4,5},
    };
    for (size_t idx = 0; idx < profiles.size(); ++idx) {
        const auto& p = profiles[idx];
        int n = (int)p.size();
        vector<tuple<int,int,int>> pairs;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (p[i] != p[j]) pairs.push_back({i, j, 0});
        run_structured_sa("UNBAL_6col_prof" + to_string(idx), n, p, pairs, false, 24, 6000, 80000 + idx * 97);
    }

    cout << "\n=== 3. Direct P7-(0->1) + k vertices (chi=6) ===\n";
    for (int k : {1, 2, 3, 4, 5}) {
        int n = 7 + k;
        vector<int> p = {0,0,1,2,3,4,5};
        for (int t = 0; t < k; ++t) p.push_back((t + 1) % 6);
        vector<tuple<int,int,int>> pairs;
        // Fixed P7 - (0->1) on 0..6
        for (int i = 0; i < 7; ++i) {
            for (int j = 0; j < 7; ++j) {
                if (i == j) continue;
                if (i == 0 && j == 1) continue;
                int d = (j - i + 7) % 7;
                if (d == 1 || d == 2 || d == 4) pairs.push_back({i, j, 1});
            }
        }
        // Mutable cross-class arcs involving new vertices 7..n-1
        for (int i = 0; i < n; ++i)
            for (int j = max(7, i + 1); j < n; ++j)
                if (p[i] != p[j]) pairs.push_back({i, j, 0});
        run_structured_sa("P7minusE_plus" + to_string(k), n, p, pairs, false, 32, 6000, 90000 + k * 53);
    }

    cout << "\n=== 4. Bipartite + Acyclic + IS (strictly between 5-col and 2-acyc+IS!) ===\n";
    // Bipartite B = C0 U C1, Acyclic A (only forward arcs u->v for u<v inside A), IS R
    vector<tuple<int,int,int,int>> bais_shapes = {
        {1,1,4,1}, // n=7
        {2,1,4,1}, // n=8
        {1,1,5,1}, // n=8
        {2,2,4,1}, // n=9
        {2,1,5,1}, // n=9
        {2,2,5,1}, // n=10
        {2,2,4,2}, // n=10
        {2,2,5,2}, // n=11
        {3,2,5,2}, // n=12
    };
    for (auto [c0, c1, a_sz, r_sz] : bais_shapes) {
        int n = c0 + c1 + a_sz + r_sz;
        vector<int> part;
        for (int i = 0; i < c0; ++i) part.push_back(0);
        for (int i = 0; i < c1; ++i) part.push_back(1);
        for (int i = 0; i < a_sz; ++i) part.push_back(2); // acyclic
        for (int i = 0; i < r_sz; ++i) part.push_back(3); // IS
        vector<tuple<int,int,int>> pairs;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (part[i] == part[j]) {
                    if (part[i] == 2) pairs.push_back({i, j, 2}); // optional forward arc in A
                } else {
                    pairs.push_back({i, j, 0});
                }
            }
        }
        string tag = "Bip(" + to_string(c0) + "," + to_string(c1) + ")+Acyc(" + to_string(a_sz) + ")+IS(" + to_string(r_sz) + ")";
        run_structured_sa(tag, n, part, pairs, false, 32, 6000, 110000 + n * 71 + a_sz * 13);
    }
    return 0;
}
