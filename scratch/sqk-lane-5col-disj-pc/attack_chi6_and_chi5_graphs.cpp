#include <bits/stdc++.h>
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

    inline bool is_source_free() const {
        for (int i = 0; i < n; ++i)
            if (in[i] == 0) return false;
        return true;
    }

    inline uint32_t closed_out(uint32_t S) const {
        uint32_t res = S;
        uint32_t x = S;
        while (x) {
            int u = __builtin_ctz(x);
            res |= out[u];
            x &= x - 1;
        }
        return res;
    }
};

struct QKStats {
    int num_qks = 0;
    int num_pc = 0;
    int num_disj_pc = 0;
    int max_disj_cov = 0;
    int max_pc_cov = 0;
    double smooth_score = 0.0;
};

static void dfs_is(const Digraph& D, const uint32_t* adj_undir, uint32_t cur,
                   uint32_t avail, vector<pair<uint32_t, uint32_t>>& qks) {
    if (cur != 0) {
        uint32_t c1 = D.closed_out(cur);
        uint32_t c2 = D.closed_out(c1);
        if (c2 == D.full) {
            qks.push_back({cur, c1});
        }
    }
    uint32_t rem = avail;
    while (rem) {
        int v = __builtin_ctz(rem);
        rem &= rem - 1;
        uint32_t next_avail = rem & ~adj_undir[v];
        dfs_is(D, adj_undir, cur | (1u << v), next_avail, qks);
    }
}

QKStats evaluate(const Digraph& D, vector<pair<uint32_t, uint32_t>>& qks) {
    qks.clear();
    uint32_t adj_undir[24];
    for (int i = 0; i < D.n; ++i) adj_undir[i] = (D.out[i] | D.in[i]);
    dfs_is(D, adj_undir, 0, D.full, qks);

    QKStats st;
    st.num_qks = (int)qks.size();
    int m = st.num_qks;
    double score = 0.0;
    for (int i = 0; i < m; ++i) {
        uint32_t q1 = qks[i].first, c1 = qks[i].second;
        if (c1 == D.full) {
            st.num_pc++;
            st.max_pc_cov = D.n;
        }
        for (int j = i + 1; j < m; ++j) {
            uint32_t q2 = qks[j].first, c2 = qks[j].second;
            uint32_t u = c1 | c2;
            int cov = __builtin_popcount(u);
            if (cov > st.max_pc_cov) st.max_pc_cov = cov;
            if (u == D.full) {
                st.num_pc++;
                if ((q1 & q2) == 0) {
                    st.num_disj_pc++;
                    st.max_disj_cov = D.n;
                }
            } else if ((q1 & q2) == 0) {
                if (cov > st.max_disj_cov) st.max_disj_cov = cov;
            }
            if ((q1 & q2) == 0) {
                int miss = D.n - cov;
                if (miss == 0) score += 100.0;
                else if (miss == 1) score += 5.0;
                else if (miss == 2) score += 0.25;
            }
        }
    }
    st.smooth_score = score + 0.01 * st.num_pc + 0.0001 * st.num_qks;
    return st;
}

struct GraphDef {
    string name;
    int n;
    int chi;
    vector<pair<int, int>> edges;
};

GraphDef make_complement(const string& name, int n, int chi, const vector<pair<int,int>>& non_edges) {
    bool ne[24][24] = {};
    for (auto [u, v] : non_edges) ne[u][v] = ne[v][u] = true;
    GraphDef g{name, n, chi, {}};
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (!ne[i][j]) g.edges.push_back({i, j});
    return g;
}

GraphDef make_circulant(const string& name, int n, int chi, const vector<int>& gens) {
    bool adj[24][24] = {};
    for (int i = 0; i < n; ++i)
        for (int d : gens) {
            int j = (i + d) % n;
            adj[i][j] = adj[j][i] = true;
        }
    GraphDef g{name, n, chi, {}};
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (adj[i][j]) g.edges.push_back({i, j});
    return g;
}

GraphDef make_petersen_complement() {
    vector<pair<int,int>> ne;
    for (int i = 0; i < 5; ++i) {
        ne.push_back({i, (i + 1) % 5});
        ne.push_back({5 + i, 5 + (i + 2) % 5});
        ne.push_back({i, 5 + i});
    }
    return make_complement("Petersen_bar", 10, 5, ne);
}

GraphDef make_grotzsch_complement() {
    vector<pair<int,int>> ne;
    for (int i = 0; i < 5; ++i) {
        ne.push_back({i, (i + 1) % 5});
        ne.push_back({5 + i, (i + 1) % 5});
        ne.push_back({5 + i, (i + 4) % 5});
        ne.push_back({10, 5 + i});
    }
    return make_complement("Grotzsch_bar", 11, 6, ne);
}

GraphDef make_chvatal_complement() {
    vector<pair<int,int>> ne = {
        {0,1},{0,4},{0,6},{0,9},
        {1,2},{1,5},{1,7},
        {2,3},{2,6},{2,8},
        {3,4},{3,7},{3,9},
        {4,5},{4,8},
        {5,10},{5,11},
        {6,10},{6,11},
        {7,8},{7,11},
        {8,10},
        {9,10},{9,11}
    };
    return make_complement("Chvatal_bar", 12, 6, ne);
}

GraphDef make_k26_minus_c6() {
    int n = 12;
    GraphDef g{"K2_6_minusC6", n, 6, {}};
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            int ci = i % 6, cj = j % 6;
            if (ci == cj) continue;
            if ((i / 6) != (j / 6) && ((ci + 1) % 6 == cj)) continue;
            g.edges.push_back({i, j});
        }
    }
    return g;
}

void print_ce(const string& tag, const Digraph& D, const QKStats& st) {
    cout << "!!! COUNTEREXAMPLE FOUND [" << tag << "] n=" << D.n
         << " qks=" << st.num_qks << " pc=" << st.num_pc
         << " disj_pc=" << st.num_disj_pc << " max_disj_cov=" << st.max_disj_cov
         << " max_pc_cov=" << st.max_pc_cov << "\n";
    cout << "ARCS:";
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if ((D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
    cout << "\n" << flush;
}

void run_sa_on_graph(const GraphDef& G, bool allow_digons, int restarts, int steps_per_restart, uint64_t seed) {
    mt19937_64 rng(seed);
    int m = (int)G.edges.size();
    vector<int> state(m);
    vector<pair<uint32_t, uint32_t>> qks;

    int best_disj_pc = 1e9, best_pc = 1e9, best_qks = 1e9;
    bool found_ce = false;

    for (int r = 0; r < restarts && !found_ce; ++r) {
        Digraph D(G.n);
        for (int e = 0; e < m; ++e) {
            int u = G.edges[e].first, v = G.edges[e].second;
            int s = allow_digons ? (rng() % 5 == 0 ? 2 : (rng() & 1)) : (rng() & 1);
            state[e] = s;
            if (s == 0 || s == 2) D.add_arc(u, v);
            if (s == 1 || s == 2) D.add_arc(v, u);
        }
        for (int guard = 0; guard < 100 && !D.is_source_free(); ++guard) {
            for (int v = 0; v < G.n; ++v) {
                if (D.in[v] == 0) {
                    vector<int> inc;
                    for (int e = 0; e < m; ++e)
                        if (G.edges[e].first == v || G.edges[e].second == v) inc.push_back(e);
                    if (inc.empty()) break;
                    int e = inc[rng() % inc.size()];
                    int a = G.edges[e].first, b = G.edges[e].second;
                    D.out[a] &= ~(1u << b); D.in[b] &= ~(1u << a);
                    D.out[b] &= ~(1u << a); D.in[a] &= ~(1u << b);
                    state[e] = (a == v) ? 1 : 0;
                    if (state[e] == 0) D.add_arc(a, b);
                    else D.add_arc(b, a);
                }
            }
        }
        if (!D.is_source_free()) continue;

        QKStats cur = evaluate(D, qks);
        best_disj_pc = min(best_disj_pc, cur.num_disj_pc);
        best_pc = min(best_pc, cur.num_pc);
        best_qks = min(best_qks, cur.num_qks);
        if (cur.num_disj_pc == 0 || cur.num_pc == 0) {
            print_ce(G.name + (allow_digons ? "_digon" : "_ori"), D, cur);
            found_ce = true;
            break;
        }

        for (int step = 0; step < steps_per_restart; ++step) {
            double temp = 10.0 * pow(0.002, (double)step / steps_per_restart);
            int e = rng() % m;
            int old_s = state[e];
            int new_s = !allow_digons ? (1 - old_s) : ((old_s + 1 + (rng() % 2)) % 3);
            int u = G.edges[e].first, v = G.edges[e].second;
            D.out[u] &= ~(1u << v); D.in[v] &= ~(1u << u);
            D.out[v] &= ~(1u << u); D.in[u] &= ~(1u << v);
            if (new_s == 0 || new_s == 2) D.add_arc(u, v);
            if (new_s == 1 || new_s == 2) D.add_arc(v, u);

            if (!D.is_source_free()) {
                D.out[u] &= ~(1u << v); D.in[v] &= ~(1u << u);
                D.out[v] &= ~(1u << u); D.in[u] &= ~(1u << v);
                if (old_s == 0 || old_s == 2) D.add_arc(u, v);
                if (old_s == 1 || old_s == 2) D.add_arc(v, u);
                continue;
            }

            QKStats nxt = evaluate(D, qks);
            double delta = nxt.smooth_score - cur.smooth_score;
            if (delta <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-delta / temp)) {
                state[e] = new_s;
                cur = nxt;
                best_disj_pc = min(best_disj_pc, cur.num_disj_pc);
                best_pc = min(best_pc, cur.num_pc);
                best_qks = min(best_qks, cur.num_qks);
                if (cur.num_disj_pc == 0 || cur.num_pc == 0) {
                    print_ce(G.name + (allow_digons ? "_digon" : "_ori"), D, cur);
                    found_ce = true;
                    break;
                }
            } else {
                D.out[u] &= ~(1u << v); D.in[v] &= ~(1u << u);
                D.out[v] &= ~(1u << u); D.in[u] &= ~(1u << v);
                if (old_s == 0 || old_s == 2) D.add_arc(u, v);
                if (old_s == 1 || old_s == 2) D.add_arc(v, u);
            }
        }
    }
    cout << setw(18) << left << (G.name + (allow_digons ? "(dig)" : "(ori)"))
         << " chi=" << G.chi << " n=" << setw(2) << G.n << " m=" << setw(3) << m
         << " | min_disj_pc=" << setw(4) << best_disj_pc
         << " min_pc=" << setw(4) << best_pc
         << " min_qks=" << setw(3) << best_qks << "\n" << flush;
}

void check_circulant_orientations(const string& name, int n, int chi, const vector<int>& half_gens) {
    int k = (int)half_gens.size();
    int min_disj_pc = 1e9, min_pc = 1e9, min_qks = 1e9;
    vector<pair<uint32_t, uint32_t>> qks;
    for (int mask = 0; mask < (1 << k); ++mask) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) {
            for (int g = 0; g < k; ++g) {
                int d = half_gens[g];
                int dir = (mask >> g) & 1;
                int j = (i + (dir ? (n - d) : d)) % n;
                D.add_arc(i, j);
            }
        }
        QKStats st = evaluate(D, qks);
        min_disj_pc = min(min_disj_pc, st.num_disj_pc);
        min_pc = min(min_pc, st.num_pc);
        min_qks = min(min_qks, st.num_qks);
        if (st.num_disj_pc == 0 || st.num_pc == 0) {
            print_ce(name + "_circ_mask" + to_string(mask), D, st);
        }
    }
    cout << "[CIRC] " << setw(12) << left << name << " chi=" << chi << " n=" << n
         << " (" << (1 << k) << " oris): min_disj_pc=" << min_disj_pc
         << " min_pc=" << min_pc << " min_qks=" << min_qks << "\n" << flush;
}

int main() {
    cout << "=== Phase 1: Exhaustive Circulant Orientations of QR(13) (chi=5) & QR(17) (chi=6) ===\n";
    check_circulant_orientations("QR(13)", 13, 5, {1, 3, 4});
    check_circulant_orientations("QR(17)", 17, 6, {1, 2, 4, 8});
    check_circulant_orientations("C11_bar", 11, 6, {2, 3, 4, 5});
    check_circulant_orientations("C12_bar_no6", 12, 6, {2, 3, 4, 5});
    check_circulant_orientations("C9_bar", 9, 5, {2, 3, 4});

    cout << "\n=== Phase 2: Orientation SA on Prime chi=6 and chi=5 Graphs ===\n";
    vector<GraphDef> graphs;
    graphs.push_back(make_grotzsch_complement());
    graphs.push_back(make_chvatal_complement());
    graphs.push_back(make_circulant("C11_bar", 11, 6, {2, 3, 4, 5}));
    graphs.push_back(make_circulant("C12_bar", 12, 6, {2, 3, 4, 5, 6}));
    graphs.push_back(make_circulant("QR(17)", 17, 6, {1, 2, 4, 8}));
    graphs.push_back(make_k26_minus_c6());
    graphs.push_back(make_circulant("C9_bar", 9, 5, {2, 3, 4}));
    graphs.push_back(make_petersen_complement());
    graphs.push_back(make_circulant("C10_bar", 10, 5, {2, 3, 4, 5}));
    graphs.push_back(make_circulant("QR(13)", 13, 5, {1, 3, 4}));

    for (const auto& G : graphs) {
        int restarts = (G.n <= 13) ? 20 : 12;
        int steps = (G.n <= 13) ? 6000 : 3000;
        run_sa_on_graph(G, false, restarts, steps, 1001 + G.n * 17 + G.chi);
        run_sa_on_graph(G, true,  restarts / 2, steps, 2002 + G.n * 17 + G.chi);
    }
    return 0;
}
