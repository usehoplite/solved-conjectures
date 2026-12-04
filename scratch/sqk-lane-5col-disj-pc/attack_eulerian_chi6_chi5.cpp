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

EvalRes evaluate_no_ok(const Digraph& D, vector<pair<uint32_t, uint32_t>>& qks) {
    qks.clear();
    uint32_t adj[24];
    for (int i = 0; i < D.n; ++i) adj[i] = D.out[i] | D.in[i];
    dfs_is(D, adj, 0, D.full, qks);
    EvalRes r;
    r.num_qks = (int)qks.size();
    for (int i = 0; i < r.num_qks; ++i) {
        int c = __builtin_popcount(qks[i].second);
        if (c > r.max_qk_cov) r.max_qk_cov = c;
        if (qks[i].second == D.full) { r.num_ok++; r.num_pc++; }
        for (int j = i + 1; j < r.num_qks; ++j) {
            if ((qks[i].second | qks[j].second) == D.full) {
                r.num_pc++;
                if ((qks[i].first & qks[j].first) == 0) r.num_disj_pc++;
            }
        }
    }
    // Strongly forbid out-kernels!
    r.energy = (double)r.num_disj_pc + 1000.0 * r.num_ok + 0.05 * r.num_pc;
    return r;
}

vector<pair<int,int>> edges_of_complement(int n, const vector<pair<int,int>>& ne) {
    bool b[24][24] = {};
    for (auto [u, v] : ne) b[u][v] = b[v][u] = true;
    vector<pair<int,int>> res;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (!b[i][j]) res.push_back({i, j});
    return res;
}

// Build a near-regular orientation (|d+ - d-| <= 1 for all vertices) by greedy degree-balancing
Digraph init_balanced(int n, const vector<pair<int,int>>& edges, vector<int>& st, mt19937_64& rng) {
    int m = (int)edges.size();
    st.resize(m);
    Digraph D(n);
    for (int e = 0; e < m; ++e) {
        st[e] = rng() & 1;
        if (st[e] == 0) D.add_arc(edges[e].first, edges[e].second);
        else D.add_arc(edges[e].second, edges[e].first);
    }
    // Balance degrees until max |d+ - d-| <= 2
    for (int it = 0; it < 2000; ++it) {
        int best_v = -1, best_imb = 1;
        for (int v = 0; v < n; ++v) {
            int imb = abs(__builtin_popcount(D.out[v]) - __builtin_popcount(D.in[v]));
            if (imb > best_imb) { best_imb = imb; best_v = v; }
        }
        if (best_v == -1) break;
        bool too_out = (__builtin_popcount(D.out[best_v]) > __builtin_popcount(D.in[best_v]));
        vector<int> cands;
        for (int e = 0; e < m; ++e) {
            int u = edges[e].first, v = edges[e].second;
            if (too_out) {
                if ((u == best_v && st[e] == 0) || (v == best_v && st[e] == 1)) cands.push_back(e);
            } else {
                if ((u == best_v && st[e] == 1) || (v == best_v && st[e] == 0)) cands.push_back(e);
            }
        }
        if (cands.empty()) break;
        int e = cands[rng() % cands.size()];
        int u = edges[e].first, v = edges[e].second;
        D.del_arc(u, v); D.del_arc(v, u);
        st[e] = 1 - st[e];
        if (st[e] == 0) D.add_arc(u, v); else D.add_arc(v, u);
    }
    return D;
}

void run_balanced_sa(const string& name, int n, int chi, const vector<pair<int,int>>& edges,
                     int max_imb, int restarts, int steps, uint64_t seed) {
    int m = (int)edges.size();
    int best_dpc = 1e9, best_pc = 1e9, best_ok = 1e9, best_qks = 0;
    atomic<bool> found(false);

    #pragma omp parallel for schedule(dynamic)
    for (int r = 0; r < restarts; ++r) {
        if (found.load()) continue;
        mt19937_64 rng(seed + r * 1000003ULL);
        vector<int> st;
        Digraph D = init_balanced(n, edges, st, rng);
        if (!D.is_source_free()) continue;

        vector<pair<uint32_t, uint32_t>> qks;
        EvalRes cur = evaluate_no_ok(D, qks);
        int loc_dpc = (cur.num_ok == 0 ? cur.num_disj_pc : 1e9);
        int loc_pc  = (cur.num_ok == 0 ? cur.num_pc : 1e9);
        int loc_qks = cur.num_qks;
        if (cur.num_disj_pc == 0 || cur.num_pc == 0) {
            if (!found.exchange(true)) {
                #pragma omp critical
                {
                    cout << "!!! COUNTEREXAMPLE [" << name << "] chi=" << chi << " n=" << n
                         << " qks=" << cur.num_qks << " ok=" << cur.num_ok
                         << " pc=" << cur.num_pc << " disj_pc=" << cur.num_disj_pc << "\nARCS:";
                    for (int u = 0; u < n; ++u)
                        for (int v = 0; v < n; ++v)
                            if ((D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
                    cout << "\n" << flush;
                }
            }
            continue;
        }

        for (int step = 0; step < steps && !found.load(); ++step) {
            double temp = 4.0 * pow(0.01, (double)step / steps);
            int e = rng() % m;
            int old_s = st[e], new_s = 1 - old_s;
            int u = edges[e].first, v = edges[e].second;
            D.del_arc(u, v); D.del_arc(v, u);
            if (new_s == 0) D.add_arc(u, v); else D.add_arc(v, u);

            bool deg_ok = D.is_source_free();
            if (deg_ok && max_imb < 99) {
                int iu = abs(__builtin_popcount(D.out[u]) - __builtin_popcount(D.in[u]));
                int iv = abs(__builtin_popcount(D.out[v]) - __builtin_popcount(D.in[v]));
                if (iu > max_imb || iv > max_imb) deg_ok = false;
            }
            if (!deg_ok) {
                D.del_arc(u, v); D.del_arc(v, u);
                if (old_s == 0) D.add_arc(u, v); else D.add_arc(v, u);
                continue;
            }

            EvalRes nxt = evaluate_no_ok(D, qks);
            double delta = nxt.energy - cur.energy;
            if (delta <= 0 || uniform_real_distribution<double>(0,1)(rng) < exp(-delta / temp)) {
                st[e] = new_s;
                cur = nxt;
                if (cur.num_ok == 0 && cur.num_disj_pc < loc_dpc) {
                    loc_dpc = cur.num_disj_pc;
                    loc_pc = cur.num_pc;
                    loc_qks = cur.num_qks;
                }
                if (cur.num_disj_pc == 0 || cur.num_pc == 0) {
                    if (!found.exchange(true)) {
                        #pragma omp critical
                        {
                            cout << "!!! COUNTEREXAMPLE [" << name << "] chi=" << chi << " n=" << n
                                 << " qks=" << cur.num_qks << " ok=" << cur.num_ok
                                 << " pc=" << cur.num_pc << " disj_pc=" << cur.num_disj_pc << "\nARCS:";
                            for (int a = 0; a < n; ++a)
                                for (int b = 0; b < n; ++b)
                                    if ((D.out[a] >> b) & 1u) cout << " (" << a << "," << b << ")";
                            cout << "\n" << flush;
                        }
                    }
                    break;
                }
            } else {
                D.del_arc(u, v); D.del_arc(v, u);
                if (old_s == 0) D.add_arc(u, v); else D.add_arc(v, u);
            }
        }
        #pragma omp critical
        {
            if (loc_dpc < best_dpc) { best_dpc = loc_dpc; best_pc = loc_pc; best_qks = loc_qks; }
        }
    }
    cout << setw(22) << left << name << " chi=" << chi << " n=" << setw(2) << n
         << " max_imb=" << setw(2) << max_imb
         << " | min_dpc(ok=0)=" << setw(4) << best_dpc
         << " pc=" << setw(4) << best_pc << " qks=" << best_qks << "\n" << flush;
}

int main() {
    // Sanity: K7
    {
        vector<pair<int,int>> E;
        for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j) E.push_back({i,j});
        run_balanced_sa("SANITY_K7", 7, 7, E, 2, 16, 4000, 1);
    }
    // Chvatal_bar (12, chi=6, alpha=2, 7-regular!)
    {
        vector<pair<int,int>> ne = {
            {0,1},{0,4},{0,6},{0,9},{1,2},{1,5},{1,7},{2,3},{2,6},{2,8},
            {3,4},{3,7},{3,9},{4,5},{4,8},{5,10},{5,11},{6,10},{6,11},
            {7,8},{7,11},{8,10},{9,10},{9,11}
        };
        auto E = edges_of_complement(12, ne);
        run_balanced_sa("Chvatal_bar_imb3", 12, 6, E, 3, 64, 20000, 101);
        run_balanced_sa("Chvatal_bar_noOK", 12, 6, E, 99, 64, 20000, 102);
    }
    // Grotzsch_bar (11, chi=6, alpha=2)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 5; ++i) {
            ne.push_back({i, (i+1)%5}); ne.push_back({5+i, (i+1)%5});
            ne.push_back({5+i, (i+4)%5}); ne.push_back({10, 5+i});
        }
        auto E = edges_of_complement(11, ne);
        run_balanced_sa("Grotzsch_bar_imb2", 11, 6, E, 2, 64, 20000, 201);
        run_balanced_sa("Grotzsch_bar_noOK", 11, 6, E, 99, 64, 20000, 202);
    }
    // C11_bar (11, chi=6, 8-regular)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 11; ++i) ne.push_back({i, (i+1)%11});
        auto E = edges_of_complement(11, ne);
        run_balanced_sa("C11_bar_imb2", 11, 6, E, 2, 64, 20000, 301);
        run_balanced_sa("C11_bar_noOK", 11, 6, E, 99, 64, 20000, 302);
    }
    // C5 v C5 (10, chi=6, 7-regular)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 5; ++i) { ne.push_back({i, (i+2)%5}); ne.push_back({5+i, 5+(i+2)%5}); }
        auto E = edges_of_complement(10, ne);
        run_balanced_sa("C5_v_C5_imb3", 10, 6, E, 3, 64, 20000, 401);
        run_balanced_sa("C5_v_C5_noOK", 10, 6, E, 99, 64, 20000, 402);
    }
    // C6 U C5 bar (11, chi=6, 8-regular)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 6; ++i) ne.push_back({i, (i+1)%6});
        for (int i = 0; i < 5; ++i) ne.push_back({6+i, 6+(i+1)%5});
        auto E = edges_of_complement(11, ne);
        run_balanced_sa("C6UC5_bar_imb2", 11, 6, E, 2, 64, 20000, 501);
    }
    // Petersen_bar (10, chi=5, 6-regular)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 5; ++i) {
            ne.push_back({i, (i+1)%5}); ne.push_back({5+i, 5+(i+2)%5}); ne.push_back({i, 5+i});
        }
        auto E = edges_of_complement(10, ne);
        run_balanced_sa("Petersen_bar_imb2", 10, 5, E, 2, 64, 20000, 601);
        run_balanced_sa("Petersen_bar_noOK", 10, 5, E, 99, 64, 20000, 602);
    }
    // QR(13) (13, chi=5, 6-regular)
    {
        vector<pair<int,int>> E;
        bool b[24][24] = {};
        for (int i = 0; i < 13; ++i)
            for (int d : {1,3,4}) { int j = (i+d)%13; b[i][j]=b[j][i]=true; }
        for (int i = 0; i < 13; ++i) for (int j = i+1; j < 13; ++j) if (b[i][j]) E.push_back({i,j});
        run_balanced_sa("QR13_imb2", 13, 5, E, 2, 48, 12000, 701);
        run_balanced_sa("QR13_noOK", 13, 5, E, 99, 48, 12000, 702);
    }
    // QR(17) (17, chi=6, 8-regular)
    {
        vector<pair<int,int>> E;
        bool b[24][24] = {};
        for (int i = 0; i < 17; ++i)
            for (int d : {1,2,4,8}) { int j = (i+d)%17; b[i][j]=b[j][i]=true; }
        for (int i = 0; i < 17; ++i) for (int j = i+1; j < 17; ++j) if (b[i][j]) E.push_back({i,j});
        run_balanced_sa("QR17_imb2", 17, 6, E, 2, 32, 6000, 801);
        run_balanced_sa("QR17_noOK", 17, 6, E, 99, 32, 6000, 802);
    }
    return 0;
}
