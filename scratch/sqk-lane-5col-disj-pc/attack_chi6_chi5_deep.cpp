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

    inline void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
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
    int num_qks = 0;
    int num_ok = 0;
    int num_pc = 0;
    int num_disj_pc = 0;
    int max_qk_cov = 0;
    double energy = 0.0;
};

static void dfs_is(const Digraph& D, const uint32_t* adj, uint32_t cur,
                   uint32_t avail, vector<pair<uint32_t, uint32_t>>& qks) {
    if (cur != 0) {
        uint32_t c1 = D.closed_out(cur);
        uint32_t c2 = D.closed_out(c1);
        if (c2 == D.full) qks.push_back({cur, c1});
    }
    uint32_t rem = avail;
    while (rem) {
        int v = __builtin_ctz(rem);
        rem &= rem - 1;
        dfs_is(D, adj, cur | (1u << v), rem & ~adj[v], qks);
    }
}

EvalRes evaluate_antitrap(const Digraph& D, vector<pair<uint32_t, uint32_t>>& qks) {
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
        if (qks[i].second == D.full) {
            r.num_ok++;
            r.num_pc++;
            e += 200.0; // strongly penalize out-kernels!
        }
        for (int j = i + 1; j < r.num_qks; ++j) {
            uint32_t u = qks[i].second | qks[j].second;
            bool disj = ((qks[i].first & qks[j].first) == 0);
            if (u == D.full) {
                r.num_pc++;
                if (disj) {
                    r.num_disj_pc++;
                    e += 100.0;
                } else {
                    e += 15.0;
                }
            } else if (disj) {
                int miss = D.n - __builtin_popcount(u);
                if (miss == 1) e += 3.0;
                else if (miss == 2) e += 0.2;
            }
        }
    }
    // Also penalize high max_qk_cov (want every QK to cover small fraction, like 4/7 in P_7)
    e += 2.0 * max(0, r.max_qk_cov - (D.n * 2) / 3);
    r.energy = e;
    return r;
}

void dump_ce(const string& tag, const Digraph& D, const EvalRes& r, const vector<int>& color) {
    #pragma omp critical
    {
        cout << "!!! COUNTEREXAMPLE [" << tag << "] n=" << D.n
             << " qks=" << r.num_qks << " ok=" << r.num_ok
             << " pc=" << r.num_pc << " disj_pc=" << r.num_disj_pc
             << " max_qk_cov=" << r.max_qk_cov << "\n";
        if (!color.empty()) {
            cout << "COLORS:";
            for (int c : color) cout << " " << c;
            cout << "\n";
        }
        cout << "ARCS:";
        for (int u = 0; u < D.n; ++u)
            for (int v = 0; v < D.n; ++v)
                if ((D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
        cout << "\n" << flush;
    }
}

// Part A: General k-colorable SA (can add/delete/flip/digon cross-class arcs)
void run_general_kcol_sa(int k, int n, bool allow_digons, int restarts, int steps, uint64_t base_seed) {
    vector<int> color(n);
    for (int i = 0; i < n; ++i) color[i] = i % k;
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (color[i] != color[j]) pairs.push_back({i, j});
    int m = (int)pairs.size();

    int best_disj_pc = 1e9, best_pc = 1e9, best_ok = 1e9;
    atomic<bool> found(false);

    #pragma omp parallel for schedule(dynamic)
    for (int r = 0; r < restarts; ++r) {
        if (found.load()) continue;
        mt19937_64 rng(base_seed + r * 1000003ULL);
        vector<int> st(m, 0); // 0: none, 1: u->v, 2: v->u, 3: digon
        Digraph D(n);
        double p_edge = 0.65 + 0.30 * (r % 4) / 3.0;
        for (int e = 0; e < m; ++e) {
            int u = pairs[e].first, v = pairs[e].second;
            if (uniform_real_distribution<double>(0, 1)(rng) < p_edge) {
                int s = allow_digons ? (1 + (rng() % 3)) : (1 + (rng() % 2));
                st[e] = s;
                if (s == 1 || s == 3) D.add_arc(u, v);
                if (s == 2 || s == 3) D.add_arc(v, u);
            }
        }
        // repair sources
        for (int g = 0; g < 100 && !D.is_source_free(); ++g) {
            for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
                vector<int> inc;
                for (int e = 0; e < m; ++e)
                    if (pairs[e].first == v || pairs[e].second == v) inc.push_back(e);
                int e = inc[rng() % inc.size()];
                int a = pairs[e].first, b = pairs[e].second;
                D.del_arc(a, b); D.del_arc(b, a);
                st[e] = (a == v) ? 2 : 1;
                if (st[e] == 1) D.add_arc(a, b); else D.add_arc(b, a);
            }
        }
        if (!D.is_source_free()) continue;

        vector<pair<uint32_t, uint32_t>> qks;
        EvalRes cur = evaluate_antitrap(D, qks);
        int loc_dpc = cur.num_disj_pc, loc_pc = cur.num_pc, loc_ok = cur.num_ok;
        if (cur.num_disj_pc == 0 || cur.num_pc == 0) {
            found.store(true);
            dump_ce("gen_" + to_string(k) + "col_n" + to_string(n) + (allow_digons ? "_dig" : "_ori"), D, cur, color);
            continue;
        }

        for (int step = 0; step < steps && !found.load(); ++step) {
            double temp = 15.0 * pow(0.005, (double)step / steps);
            int e = rng() % m;
            int old_s = st[e];
            int max_s = allow_digons ? 4 : 3;
            int new_s = (old_s + 1 + (rng() % (max_s - 1))) % max_s;
            int u = pairs[e].first, v = pairs[e].second;
            D.del_arc(u, v); D.del_arc(v, u);
            if (new_s == 1 || new_s == 3) D.add_arc(u, v);
            if (new_s == 2 || new_s == 3) D.add_arc(v, u);

            if (!D.is_source_free()) {
                D.del_arc(u, v); D.del_arc(v, u);
                if (old_s == 1 || old_s == 3) D.add_arc(u, v);
                if (old_s == 2 || old_s == 3) D.add_arc(v, u);
                continue;
            }

            EvalRes nxt = evaluate_antitrap(D, qks);
            double delta = nxt.energy - cur.energy;
            if (delta <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-delta / temp)) {
                st[e] = new_s;
                cur = nxt;
                loc_dpc = min(loc_dpc, cur.num_disj_pc);
                loc_pc = min(loc_pc, cur.num_pc);
                loc_ok = min(loc_ok, cur.num_ok);
                if (cur.num_disj_pc == 0 || cur.num_pc == 0) {
                    found.store(true);
                    dump_ce("gen_" + to_string(k) + "col_n" + to_string(n) + (allow_digons ? "_dig" : "_ori"), D, cur, color);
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
            best_disj_pc = min(best_disj_pc, loc_dpc);
            best_pc = min(best_pc, loc_pc);
            best_ok = min(best_ok, loc_ok);
        }
    }
    cout << "[GEN " << k << "-col" << (allow_digons ? "(dig)" : "(ori)") << "] n=" << setw(2) << n
         << " | min_disj_pc=" << setw(3) << best_disj_pc
         << " min_pc=" << setw(3) << best_pc
         << " min_ok=" << best_ok << "\n" << flush;
}

// Part B: Fixed-graph orientation SA with anti-trap objective
struct GraphDef {
    string name;
    int n, chi;
    vector<pair<int,int>> edges;
};

GraphDef make_join(const string& name, const GraphDef& A, const GraphDef& B) {
    GraphDef g{name, A.n + B.n, A.chi + B.chi, A.edges};
    for (auto [u, v] : B.edges) g.edges.push_back({u + A.n, v + A.n});
    for (int i = 0; i < A.n; ++i)
        for (int j = 0; j < B.n; ++j)
            g.edges.push_back({i, A.n + j});
    return g;
}

GraphDef make_cycle(int n) {
    GraphDef g{"C" + to_string(n), n, (n % 2 == 0 ? 2 : 3), {}};
    for (int i = 0; i < n; ++i) g.edges.push_back({i, (i + 1) % n});
    return g;
}

GraphDef make_complete(int n) {
    GraphDef g{"K" + to_string(n), n, n, {}};
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) g.edges.push_back({i, j});
    return g;
}

GraphDef make_complement(const string& name, int n, int chi, const vector<pair<int,int>>& ne) {
    bool b[24][24] = {};
    for (auto [u, v] : ne) b[u][v] = b[v][u] = true;
    GraphDef g{name, n, chi, {}};
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (!b[i][j]) g.edges.push_back({i, j});
    return g;
}

GraphDef make_circulant(const string& name, int n, int chi, const vector<int>& gens) {
    bool b[24][24] = {};
    for (int i = 0; i < n; ++i)
        for (int d : gens) { int j = (i + d) % n; b[i][j] = b[j][i] = true; }
    GraphDef g{name, n, chi, {}};
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (b[i][j]) g.edges.push_back({i, j});
    return g;
}

void run_fixed_sa(const GraphDef& G, bool allow_digons, int restarts, int steps, uint64_t base_seed) {
    int m = (int)G.edges.size();
    int best_disj_pc = 1e9, best_pc = 1e9, best_ok = 1e9;
    atomic<bool> found(false);

    #pragma omp parallel for schedule(dynamic)
    for (int r = 0; r < restarts; ++r) {
        if (found.load()) continue;
        mt19937_64 rng(base_seed + r * 999983ULL);
        vector<int> st(m);
        Digraph D(G.n);
        for (int e = 0; e < m; ++e) {
            int u = G.edges[e].first, v = G.edges[e].second;
            int s = allow_digons ? (rng() % 5 == 0 ? 2 : (rng() & 1)) : (rng() & 1);
            st[e] = s;
            if (s == 0 || s == 2) D.add_arc(u, v);
            if (s == 1 || s == 2) D.add_arc(v, u);
        }
        for (int g = 0; g < 100 && !D.is_source_free(); ++g) {
            for (int v = 0; v < G.n; ++v) if (D.in[v] == 0) {
                vector<int> inc;
                for (int e = 0; e < m; ++e)
                    if (G.edges[e].first == v || G.edges[e].second == v) inc.push_back(e);
                int e = inc[rng() % inc.size()];
                int a = G.edges[e].first, b = G.edges[e].second;
                D.del_arc(a, b); D.del_arc(b, a);
                st[e] = (a == v) ? 1 : 0;
                if (st[e] == 0) D.add_arc(a, b); else D.add_arc(b, a);
            }
        }
        if (!D.is_source_free()) continue;
        vector<pair<uint32_t, uint32_t>> qks;
        EvalRes cur = evaluate_antitrap(D, qks);
        int loc_dpc = cur.num_disj_pc, loc_pc = cur.num_pc, loc_ok = cur.num_ok;
        if (cur.num_disj_pc == 0 || cur.num_pc == 0) {
            found.store(true);
            dump_ce(G.name + (allow_digons ? "_dig" : "_ori"), D, cur, {});
            continue;
        }
        for (int step = 0; step < steps && !found.load(); ++step) {
            double temp = 15.0 * pow(0.005, (double)step / steps);
            int e = rng() % m;
            int old_s = st[e];
            int new_s = !allow_digons ? (1 - old_s) : ((old_s + 1 + (rng() % 2)) % 3);
            int u = G.edges[e].first, v = G.edges[e].second;
            D.del_arc(u, v); D.del_arc(v, u);
            if (new_s == 0 || new_s == 2) D.add_arc(u, v);
            if (new_s == 1 || new_s == 2) D.add_arc(v, u);
            if (!D.is_source_free()) {
                D.del_arc(u, v); D.del_arc(v, u);
                if (old_s == 0 || old_s == 2) D.add_arc(u, v);
                if (old_s == 1 || old_s == 2) D.add_arc(v, u);
                continue;
            }
            EvalRes nxt = evaluate_antitrap(D, qks);
            double delta = nxt.energy - cur.energy;
            if (delta <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-delta / temp)) {
                st[e] = new_s;
                cur = nxt;
                loc_dpc = min(loc_dpc, cur.num_disj_pc);
                loc_pc = min(loc_pc, cur.num_pc);
                loc_ok = min(loc_ok, cur.num_ok);
                if (cur.num_disj_pc == 0 || cur.num_pc == 0) {
                    found.store(true);
                    dump_ce(G.name + (allow_digons ? "_dig" : "_ori"), D, cur, {});
                    break;
                }
            } else {
                D.del_arc(u, v); D.del_arc(v, u);
                if (old_s == 0 || old_s == 2) D.add_arc(u, v);
                if (old_s == 1 || old_s == 2) D.add_arc(v, u);
            }
        }
        #pragma omp critical
        {
            best_disj_pc = min(best_disj_pc, loc_dpc);
            best_pc = min(best_pc, loc_pc);
            best_ok = min(best_ok, loc_ok);
        }
    }
    cout << "[FIX] " << setw(16) << left << (G.name + (allow_digons ? "(dig)" : "(ori)"))
         << " chi=" << G.chi << " n=" << setw(2) << G.n
         << " | min_disj_pc=" << setw(3) << best_disj_pc
         << " min_pc=" << setw(3) << best_pc
         << " min_ok=" << best_ok << "\n" << flush;
}

int main() {
    cout << "=== PART A: Anti-Trap Orientation SA on Dense Structured chi=6 & chi=5 ===\n";
    vector<GraphDef> gs;
    gs.push_back(make_join("C5_v_K3", make_cycle(5), make_complete(3)));       // n=8, chi=6
    gs.push_back(make_join("C5_v_C5", make_cycle(5), make_cycle(5)));          // n=10, chi=6
    // Complement of C6 U C5: n=11, chi=6, alpha=2
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 6; ++i) ne.push_back({i, (i + 1) % 6});
        for (int i = 0; i < 5; ++i) ne.push_back({6 + i, 6 + (i + 1) % 5});
        gs.push_back(make_complement("C6_U_C5_bar", 11, 6, ne));
    }
    gs.push_back(make_circulant("C11_bar", 11, 6, {2, 3, 4, 5}));
    gs.push_back(make_circulant("C12_bar", 12, 6, {2, 3, 4, 5, 6}));
    gs.push_back(make_circulant("QR(17)", 17, 6, {1, 2, 4, 8}));
    gs.push_back(make_join("C5_v_K2", make_cycle(5), make_complete(2)));       // n=7, chi=5
    gs.push_back(make_circulant("C9_bar", 9, 5, {2, 3, 4}));
    gs.push_back(make_circulant("QR(13)", 13, 5, {1, 3, 4}));

    for (const auto& G : gs) {
        int R = (G.n <= 12) ? 32 : 16;
        int S = (G.n <= 12) ? 8000 : 3000;
        run_fixed_sa(G, false, R, S, 30000 + G.n * 97 + G.chi);
        run_fixed_sa(G, true,  R / 2, S, 40000 + G.n * 97 + G.chi);
    }

    cout << "\n=== PART B: General 6-Colorable & 5-Colorable Edge+Orientation Anti-Trap SA ===\n";
    for (int n : {8, 9, 10, 11, 12, 14}) {
        int R = (n <= 12) ? 32 : 16;
        int S = (n <= 12) ? 8000 : 4000;
        run_general_kcol_sa(6, n, false, R, S, 50000 + n * 131);
        run_general_kcol_sa(6, n, true,  R / 2, S, 60000 + n * 131);
    }
    for (int n : {8, 9, 10, 11, 12, 14}) {
        int R = (n <= 12) ? 24 : 16;
        int S = (n <= 12) ? 6000 : 4000;
        run_general_kcol_sa(5, n, false, R, S, 70000 + n * 131);
    }
    return 0;
}
