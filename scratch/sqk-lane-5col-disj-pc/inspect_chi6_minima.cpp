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
    int num_qks = 0, num_ok = 0, num_pc = 0, num_disj_pc = 0, deg_imbal = 0;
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

EvalRes evaluate(const Digraph& D, vector<pair<uint32_t, uint32_t>>& qks, bool regular_bias) {
    qks.clear();
    uint32_t adj[24];
    for (int i = 0; i < D.n; ++i) adj[i] = D.out[i] | D.in[i];
    dfs_is(D, adj, 0, D.full, qks);
    EvalRes r;
    r.num_qks = (int)qks.size();
    for (int i = 0; i < r.num_qks; ++i) {
        if (qks[i].second == D.full) { r.num_ok++; r.num_pc++; }
        for (int j = i + 1; j < r.num_qks; ++j) {
            if ((qks[i].second | qks[j].second) == D.full) {
                r.num_pc++;
                if ((qks[i].first & qks[j].first) == 0) r.num_disj_pc++;
            }
        }
    }
    int imbal = 0;
    for (int i = 0; i < D.n; ++i) {
        int d = __builtin_popcount(D.out[i]) - __builtin_popcount(D.in[i]);
        imbal += d * d;
    }
    r.deg_imbal = imbal;
    // Primary: num_disj_pc; if regular_bias, also prefer balanced out/in degrees (like Paley!)
    r.energy = (double)r.num_disj_pc + 0.05 * r.num_pc + (regular_bias ? 0.02 * imbal : 0.0);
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

void probe_graph(const string& name, int n, const vector<pair<int,int>>& edges, bool regular_bias, int restarts, int steps) {
    int m = (int)edges.size();
    int best_dpc = 1e9, best_pc = 1e9;
    Digraph bestD(n);
    EvalRes bestR;

    #pragma omp parallel for schedule(dynamic)
    for (int r = 0; r < restarts; ++r) {
        mt19937_64 rng(900001ULL + r * 1000003ULL + (regular_bias ? 777 : 0));
        vector<int> st(m);
        Digraph D(n);
        for (int e = 0; e < m; ++e) {
            st[e] = rng() & 1;
            if (st[e] == 0) D.add_arc(edges[e].first, edges[e].second);
            else D.add_arc(edges[e].second, edges[e].first);
        }
        for (int g = 0; g < 100 && !D.is_source_free(); ++g) {
            for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
                vector<int> inc;
                for (int e = 0; e < m; ++e) if (edges[e].first == v || edges[e].second == v) inc.push_back(e);
                int e = inc[rng() % inc.size()];
                int a = edges[e].first, b = edges[e].second;
                D.del_arc(a, b); D.del_arc(b, a);
                st[e] = (a == v) ? 1 : 0;
                if (st[e] == 0) D.add_arc(a, b); else D.add_arc(b, a);
            }
        }
        if (!D.is_source_free()) continue;
        vector<pair<uint32_t, uint32_t>> qks;
        EvalRes cur = evaluate(D, qks, regular_bias);
        EvalRes locBestR = cur;
        Digraph locBestD = D;
        for (int step = 0; step < steps; ++step) {
            double temp = 4.0 * pow(0.01, (double)step / steps);
            int e = rng() % m;
            int old_s = st[e], new_s = 1 - old_s;
            int u = edges[e].first, v = edges[e].second;
            D.del_arc(u, v); D.del_arc(v, u);
            if (new_s == 0) D.add_arc(u, v); else D.add_arc(v, u);
            if (!D.is_source_free()) {
                D.del_arc(u, v); D.del_arc(v, u);
                if (old_s == 0) D.add_arc(u, v); else D.add_arc(v, u);
                continue;
            }
            EvalRes nxt = evaluate(D, qks, regular_bias);
            double delta = nxt.energy - cur.energy;
            if (delta <= 0 || uniform_real_distribution<double>(0,1)(rng) < exp(-delta / temp)) {
                st[e] = new_s;
                cur = nxt;
                if (cur.num_disj_pc < locBestR.num_disj_pc ||
                    (cur.num_disj_pc == locBestR.num_disj_pc && cur.num_pc < locBestR.num_pc)) {
                    locBestR = cur;
                    locBestD = D;
                }
                if (cur.num_disj_pc == 0) break;
            } else {
                D.del_arc(u, v); D.del_arc(v, u);
                if (old_s == 0) D.add_arc(u, v); else D.add_arc(v, u);
            }
        }
        #pragma omp critical
        {
            if (locBestR.num_disj_pc < best_dpc ||
                (locBestR.num_disj_pc == best_dpc && locBestR.num_pc < best_pc)) {
                best_dpc = locBestR.num_disj_pc;
                best_pc = locBestR.num_pc;
                bestR = locBestR;
                bestD = locBestD;
            }
        }
    }
    cout << setw(22) << left << (name + (regular_bias ? "(reg)" : "(free)"))
         << " n=" << n << " | dpc=" << bestR.num_disj_pc << " pc=" << bestR.num_pc
         << " ok=" << bestR.num_ok << " qks=" << bestR.num_qks << " imbal=" << bestR.deg_imbal << "\n";
    if (bestR.num_disj_pc == 0) {
        cout << "!!! FOUND COUNTEREXAMPLE ON " << name << " !!!\nARCS:";
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if ((bestD.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
        cout << "\n";
    } else if (bestR.num_disj_pc <= 2) {
        vector<pair<uint32_t, uint32_t>> qks;
        evaluate(bestD, qks, false);
        cout << "  out-degs:";
        for (int i = 0; i < n; ++i) cout << " " << __builtin_popcount(bestD.out[i]);
        cout << " | QK sizes:";
        for (auto [q, c] : qks) cout << " " << __builtin_popcount(q) << "(" << __builtin_popcount(c) << ")";
        cout << "\n";
    }
    cout << flush;
}

int main() {
    // Chvatal_bar (12, chi=6, alpha=2)
    {
        vector<pair<int,int>> ne = {
            {0,1},{0,4},{0,6},{0,9},{1,2},{1,5},{1,7},{2,3},{2,6},{2,8},
            {3,4},{3,7},{3,9},{4,5},{4,8},{5,10},{5,11},{6,10},{6,11},
            {7,8},{7,11},{8,10},{9,10},{9,11}
        };
        auto E = edges_of_complement(12, ne);
        probe_graph("Chvatal_bar", 12, E, false, 48, 15000);
        probe_graph("Chvatal_bar", 12, E, true,  48, 15000);
    }
    // Grotzsch_bar (11, chi=6, alpha=2)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 5; ++i) {
            ne.push_back({i, (i+1)%5}); ne.push_back({5+i, (i+1)%5});
            ne.push_back({5+i, (i+4)%5}); ne.push_back({10, 5+i});
        }
        auto E = edges_of_complement(11, ne);
        probe_graph("Grotzsch_bar", 11, E, false, 48, 15000);
        probe_graph("Grotzsch_bar", 11, E, true,  48, 15000);
    }
    // C11_bar (11, chi=6, alpha=2)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 11; ++i) ne.push_back({i, (i+1)%11});
        auto E = edges_of_complement(11, ne);
        probe_graph("C11_bar", 11, E, true, 48, 15000);
    }
    // C5 v C5 (10, chi=6, alpha=2)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 5; ++i) { ne.push_back({i, (i+2)%5}); ne.push_back({5+i, 5+(i+2)%5}); }
        auto E = edges_of_complement(10, ne);
        probe_graph("C5_v_C5", 10, E, true, 48, 15000);
    }
    // Petersen_bar (10, chi=5, alpha=2)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 5; ++i) {
            ne.push_back({i, (i+1)%5}); ne.push_back({5+i, 5+(i+2)%5}); ne.push_back({i, 5+i});
        }
        auto E = edges_of_complement(10, ne);
        probe_graph("Petersen_bar", 10, E, true, 48, 15000);
    }
    return 0;
}
