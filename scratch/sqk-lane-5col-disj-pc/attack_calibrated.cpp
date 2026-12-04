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
    int num_qks = 0, num_ok = 0, num_pc = 0, num_disj_pc = 0;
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
    for (int i = 0; i < r.num_qks; ++i) {
        if (qks[i].second == D.full) { r.num_ok++; r.num_pc++; }
        for (int j = i + 1; j < r.num_qks; ++j) {
            if ((qks[i].second | qks[j].second) == D.full) {
                r.num_pc++;
                if ((qks[i].first & qks[j].first) == 0) r.num_disj_pc++;
            }
        }
    }
    // Clean unit-scale energy: primary = num_disj_pc, secondary = num_ok + 0.1*num_pc
    // (NO penalty on miss==1 so P_7 has energy = 0.0!)
    r.energy = (double)r.num_disj_pc + 2.0 * r.num_ok + 0.05 * r.num_pc;
    return r;
}

void dump_ce(const string& tag, const Digraph& D, const EvalRes& r, const vector<int>& part) {
    #pragma omp critical
    {
        cout << "!!! COUNTEREXAMPLE [" << tag << "] n=" << D.n
             << " qks=" << r.num_qks << " ok=" << r.num_ok
             << " pc=" << r.num_pc << " disj_pc=" << r.num_disj_pc << "\n";
        if (!part.empty()) {
            cout << "PARTS:";
            for (int p : part) cout << " " << p;
            cout << "\n";
        }
        cout << "ARCS:";
        for (int u = 0; u < D.n; ++u)
            for (int v = 0; v < D.n; ++v)
                if ((D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
        cout << "\n" << flush;
    }
}

// pm: 0 = {none, u->v, v->u} (+digon), 1 = {u->v, v->u} (+digon, fixed undirected edge), 2 = {none, u->v} (acyc)
void run_sa(const string& tag, int n, const vector<int>& part,
            const vector<tuple<int,int,int>>& pairs,
            bool allow_digons, int restarts, int steps, uint64_t base_seed) {
    int m = (int)pairs.size();
    int best_dpc = 1e9, best_pc = 1e9;
    int hits = 0;
    atomic<bool> found(false);

    #pragma omp parallel for schedule(dynamic)
    for (int r = 0; r < restarts; ++r) {
        if (found.load() && tag.find("SANITY") == string::npos) continue;
        mt19937_64 rng(base_seed + r * 1000003ULL);
        vector<int> st(m, 0);
        Digraph D(n);
        double p_edge = 0.75 + 0.25 * (r % 3) / 2.0;
        for (int e = 0; e < m; ++e) {
            auto [u, v, pm] = pairs[e];
            if (pm == 1) {
                int s = allow_digons ? (1 + (rng() % 3)) : (1 + (rng() % 2));
                st[e] = s;
                if (s == 1 || s == 3) D.add_arc(u, v);
                if (s == 2 || s == 3) D.add_arc(v, u);
            } else if (pm == 2) {
                if (uniform_real_distribution<double>(0,1)(rng) < p_edge) { st[e] = 1; D.add_arc(u, v); }
            } else {
                if (uniform_real_distribution<double>(0,1)(rng) < p_edge) {
                    int s = allow_digons ? (1 + (rng() % 3)) : (1 + (rng() % 2));
                    st[e] = s;
                    if (s == 1 || s == 3) D.add_arc(u, v);
                    if (s == 2 || s == 3) D.add_arc(v, u);
                }
            }
        }
        for (int g = 0; g < 100 && !D.is_source_free(); ++g) {
            for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
                vector<int> inc;
                for (int e = 0; e < m; ++e) {
                    auto [a, b, pm] = pairs[e];
                    if (pm == 2 && b == v) inc.push_back(e);
                    if (pm != 2 && (a == v || b == v)) inc.push_back(e);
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
        if (cur.num_disj_pc == 0) {
            #pragma omp atomic
            hits++;
            if (!found.exchange(true)) dump_ce(tag, D, cur, part);
            continue;
        }
        for (int step = 0; step < steps; ++step) {
            if (found.load() && tag.find("SANITY") == string::npos) break;
            double temp = 5.0 * pow(0.01, (double)step / steps);
            int e = rng() % m;
            auto [u, v, pm] = pairs[e];
            int old_s = st[e];
            int new_s;
            if (pm == 2) new_s = 1 - old_s;
            else if (pm == 1) {
                if (!allow_digons) new_s = 3 - old_s;
                else new_s = 1 + ((old_s - 1 + 1 + (rng() % 2)) % 3);
            } else {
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
                if (cur.num_disj_pc == 0) {
                    #pragma omp atomic
                    hits++;
                    if (!found.exchange(true)) dump_ce(tag, D, cur, part);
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
         << " | min_disj_pc=" << setw(3) << best_dpc << " min_pc=" << setw(3) << best_pc
         << " hits=" << hits << "/" << restarts << "\n" << flush;
}

vector<tuple<int,int,int>> edges_of_complement(int n, const vector<pair<int,int>>& ne) {
    bool b[24][24] = {};
    for (auto [u, v] : ne) b[u][v] = b[v][u] = true;
    vector<tuple<int,int,int>> res;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (!b[i][j]) res.push_back({i, j, 1});
    return res;
}

int main() {
    cout << "=== 1. Calibration Sanity Checks (chi=7, n=7) ===\n";
    {
        vector<tuple<int,int,int>> p_fix, p_gen;
        for (int i = 0; i < 7; ++i)
            for (int j = i + 1; j < 7; ++j) {
                p_fix.push_back({i, j, 1});
                p_gen.push_back({i, j, 0});
            }
        run_sa("SANITY_K7_ori", 7, {}, p_fix, false, 16, 4000, 111);
        run_sa("SANITY_7col_gen", 7, {0,1,2,3,4,5,6}, p_gen, false, 16, 6000, 222);
    }

    cout << "\n=== 2. Calibrated Fixed-Graph chi=6 & chi=5 Attack ===\n";
    // Grotzsch_bar (11, chi=6)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 5; ++i) {
            ne.push_back({i, (i+1)%5}); ne.push_back({5+i, (i+1)%5});
            ne.push_back({5+i, (i+4)%5}); ne.push_back({10, 5+i});
        }
        run_sa("Grotzsch_bar(chi=6)", 11, {}, edges_of_complement(11, ne), false, 40, 10000, 301);
    }
    // Chvatal_bar (12, chi=6)
    {
        vector<pair<int,int>> ne = {
            {0,1},{0,4},{0,6},{0,9},{1,2},{1,5},{1,7},{2,3},{2,6},{2,8},
            {3,4},{3,7},{3,9},{4,5},{4,8},{5,10},{5,11},{6,10},{6,11},
            {7,8},{7,11},{8,10},{9,10},{9,11}
        };
        run_sa("Chvatal_bar(chi=6)", 12, {}, edges_of_complement(12, ne), false, 40, 10000, 302);
    }
    // C11_bar (11, chi=6)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 11; ++i) ne.push_back({i, (i+1)%11});
        run_sa("C11_bar(chi=6)", 11, {}, edges_of_complement(11, ne), false, 40, 10000, 303);
    }
    // C5 v C5 (10, chi=6)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 5; ++i) {
            ne.push_back({i, (i+2)%5});
            ne.push_back({5+i, 5+(i+2)%5});
        }
        run_sa("C5_v_C5(chi=6)", 10, {}, edges_of_complement(10, ne), false, 40, 10000, 304);
    }
    // C6 U C5 bar (11, chi=6)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 6; ++i) ne.push_back({i, (i+1)%6});
        for (int i = 0; i < 5; ++i) ne.push_back({6+i, 6+(i+1)%5});
        run_sa("C6_U_C5_bar(chi=6)", 11, {}, edges_of_complement(11, ne), false, 40, 10000, 305);
    }
    // QR(17) (17, chi=6)
    {
        vector<tuple<int,int,int>> p;
        bool b[24][24] = {};
        for (int i = 0; i < 17; ++i)
            for (int d : {1,2,4,8}) { int j = (i+d)%17; b[i][j]=b[j][i]=true; }
        for (int i = 0; i < 17; ++i)
            for (int j = i + 1; j < 17; ++j) if (b[i][j]) p.push_back({i,j,1});
        run_sa("QR17(chi=6)", 17, {}, p, false, 24, 5000, 306);
    }
    // QR(13) (13, chi=5)
    {
        vector<tuple<int,int,int>> p;
        bool b[24][24] = {};
        for (int i = 0; i < 13; ++i)
            for (int d : {1,3,4}) { int j = (i+d)%13; b[i][j]=b[j][i]=true; }
        for (int i = 0; i < 13; ++i)
            for (int j = i + 1; j < 13; ++j) if (b[i][j]) p.push_back({i,j,1});
        run_sa("QR13(chi=5)", 13, {}, p, false, 40, 10000, 307);
    }
    // Petersen_bar (10, chi=5)
    {
        vector<pair<int,int>> ne;
        for (int i = 0; i < 5; ++i) {
            ne.push_back({i, (i+1)%5}); ne.push_back({5+i, 5+(i+2)%5}); ne.push_back({i, 5+i});
        }
        run_sa("Petersen_bar(chi=5)", 10, {}, edges_of_complement(10, ne), false, 40, 10000, 308);
    }

    cout << "\n=== 3. Calibrated General 6-col & 5-col & Bip+Acyc+IS ===\n";
    for (int n : {8, 9, 10, 11, 12, 14}) {
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = i % 6;
        vector<tuple<int,int,int>> p;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) if (col[i] != col[j]) p.push_back({i,j,0});
        run_sa("GEN_6col_n" + to_string(n), n, col, p, false, 32, 10000, 500 + n);
    }
    for (int n : {8, 9, 10, 11, 12}) {
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = i % 5;
        vector<tuple<int,int,int>> p;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) if (col[i] != col[j]) p.push_back({i,j,0});
        run_sa("GEN_5col_n" + to_string(n), n, col, p, false, 32, 10000, 600 + n);
    }
    // Bip + Acyc + IS
    for (auto [c0, c1, a_sz, r_sz] : vector<tuple<int,int,int,int>>{{1,1,4,1},{2,1,4,1},{2,2,4,1},{2,2,5,1},{2,2,5,2}}) {
        int n = c0 + c1 + a_sz + r_sz;
        vector<int> part;
        for (int i = 0; i < c0; ++i) part.push_back(0);
        for (int i = 0; i < c1; ++i) part.push_back(1);
        for (int i = 0; i < a_sz; ++i) part.push_back(2);
        for (int i = 0; i < r_sz; ++i) part.push_back(3);
        vector<tuple<int,int,int>> p;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                if (part[i] == part[j]) { if (part[i] == 2) p.push_back({i,j,2}); }
                else p.push_back({i,j,0});
            }
        run_sa("Bip(" + to_string(c0) + "," + to_string(c1) + ")+Acyc(" + to_string(a_sz) + ")+IS(" + to_string(r_sz) + ")",
               n, part, p, false, 32, 10000, 700 + n * 13 + a_sz);
    }
    return 0;
}
