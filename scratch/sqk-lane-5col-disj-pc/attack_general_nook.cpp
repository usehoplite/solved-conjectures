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

EvalRes evaluate_nook(const Digraph& D, vector<pair<uint32_t, uint32_t>>& qks) {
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
    r.energy = (double)r.num_disj_pc + 1000.0 * r.num_ok + 0.05 * r.num_pc;
    return r;
}

void run_gen_nook(const string& tag, int n, const vector<int>& part,
                  const vector<tuple<int,int,int>>& pairs,
                  bool allow_digons, int restarts, int steps, uint64_t base_seed) {
    int m = (int)pairs.size();
    int best_dpc = 1e9, best_pc = 1e9, best_qks = 0;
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
            if (pm == 2) {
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
        EvalRes cur = evaluate_nook(D, qks);
        int loc_dpc = (cur.num_ok == 0 ? cur.num_disj_pc : 1e9);
        int loc_pc  = (cur.num_ok == 0 ? cur.num_pc : 1e9);
        int loc_qks = cur.num_qks;
        if (cur.num_disj_pc == 0 || cur.num_pc == 0) {
            if (!found.exchange(true)) {
                #pragma omp critical
                {
                    cout << "!!! COUNTEREXAMPLE [" << tag << "] n=" << n
                         << " qks=" << cur.num_qks << " ok=" << cur.num_ok
                         << " pc=" << cur.num_pc << " disj_pc=" << cur.num_disj_pc << "\nPARTS:";
                    for (int x : part) cout << " " << x;
                    cout << "\nARCS:";
                    for (int a = 0; a < n; ++a)
                        for (int b = 0; b < n; ++b)
                            if ((D.out[a] >> b) & 1u) cout << " (" << a << "," << b << ")";
                    cout << "\n" << flush;
                }
            }
            continue;
        }
        for (int step = 0; step < steps && !found.load(); ++step) {
            double temp = 5.0 * pow(0.01, (double)step / steps);
            int e = rng() % m;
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
            EvalRes nxt = evaluate_nook(D, qks);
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
                            cout << "!!! COUNTEREXAMPLE [" << tag << "] n=" << n
                                 << " qks=" << cur.num_qks << " ok=" << cur.num_ok
                                 << " pc=" << cur.num_pc << " disj_pc=" << cur.num_disj_pc << "\nPARTS:";
                            for (int x : part) cout << " " << x;
                            cout << "\nARCS:";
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
                if (old_s == 1 || old_s == 3) D.add_arc(u, v);
                if (old_s == 2 || old_s == 3) D.add_arc(v, u);
            }
        }
        #pragma omp critical
        {
            if (loc_dpc < best_dpc) { best_dpc = loc_dpc; best_pc = loc_pc; best_qks = loc_qks; }
        }
    }
    cout << setw(28) << left << tag << " n=" << setw(2) << n
         << " | min_dpc(ok=0)=" << setw(4) << best_dpc
         << " pc=" << setw(4) << best_pc << " qks=" << best_qks << "\n" << flush;
}

int main() {
    cout << "=== 1. General 6-Colorable noOK SA (n=8..16, ori & dig) ===\n";
    for (int n : {8, 9, 10, 11, 12, 13, 14, 15, 16}) {
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = i % 6;
        vector<tuple<int,int,int>> p;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) if (col[i] != col[j]) p.push_back({i,j,0});
        int R = (n <= 12) ? 40 : 24;
        int S = (n <= 12) ? 12000 : 6000;
        run_gen_nook("GEN6_ori_n" + to_string(n), n, col, p, false, R, S, 10000 + n * 31);
        if (n <= 12) run_gen_nook("GEN6_dig_n" + to_string(n), n, col, p, true, R / 2, S, 20000 + n * 31);
    }

    cout << "\n=== 2. General 5-Colorable noOK SA (n=8..15, ori & dig) ===\n";
    for (int n : {8, 9, 10, 11, 12, 13, 14, 15}) {
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = i % 5;
        vector<tuple<int,int,int>> p;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) if (col[i] != col[j]) p.push_back({i,j,0});
        int R = (n <= 12) ? 32 : 20;
        int S = (n <= 12) ? 10000 : 5000;
        run_gen_nook("GEN5_ori_n" + to_string(n), n, col, p, false, R, S, 30000 + n * 31);
    }

    cout << "\n=== 3. Bipartite + Acyclic + IS noOK SA (n=7..13) ===\n";
    for (auto [c0, c1, a_sz, r_sz] : vector<tuple<int,int,int,int>>{
        {1,1,4,1},{2,1,4,1},{1,1,5,1},{2,2,4,1},{2,1,5,1},{2,2,5,1},{2,2,5,2},{3,2,5,2},{2,2,6,2},{3,3,5,2}
    }) {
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
        run_gen_nook("Bip(" + to_string(c0) + "," + to_string(c1) + ")+Acyc(" + to_string(a_sz) + ")+IS(" + to_string(r_sz) + ")",
                     n, part, p, false, 32, 10000, 40000 + n * 17 + a_sz);
    }
    return 0;
}
