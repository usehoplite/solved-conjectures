#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{}, in[32]{};
    int col[32]{};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = 0; }
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 Np(u32 S) const {
        u32 res = 0, x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; res |= out[v]; }
        return res;
    }
    u32 Np_closed(u32 S) const { return S | Np(S); }
    u32 Npp_closed(u32 S) const { return Np_closed(Np_closed(S)); }
    bool is_indep(u32 S) const {
        u32 x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; if (out[v] & S) return false; }
        return true;
    }
    bool is_qk(u32 S) const {
        u32 all = (1u << n) - 1u;
        return is_indep(S) && (Npp_closed(S) == all);
    }
};

void enum_qks(const Digraph& D, vector<u32>& qks) {
    qks.clear();
    u32 all = (1u << D.n) - 1u;
    u32 adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = D.out[i] | D.in[i];
    function<void(int, u32, u32)> dfs = [&](int idx, u32 cur, u32 avail) {
        if (D.Npp_closed(cur) == all) qks.push_back(cur);
        u32 rem = avail & (~((1u << idx) - 1u));
        while (rem) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(v + 1, cur | (1u << v), avail & ~adj[v] & ~(1u << v));
        }
    };
    dfs(0, 0, all);
}

pair<int,int> count_pairs(const Digraph& D, const vector<u32>& qks) {
    u32 all = (1u << D.n) - 1u;
    int m = (int)qks.size();
    vector<u32> np(m);
    for (int i = 0; i < m; ++i) np[i] = D.Np_closed(qks[i]);
    int disj = 0, cov = 0;
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0) {
                disj++;
                if ((np[i] | np[j]) == all) cov++;
            }
    return {disj, cov};
}

// Compute an out-kernel of a bipartite / OKP induced subdigraph S (by exact search for small n)
u32 find_ok(const Digraph& D, u32 S) {
    if (S == 0) return 0;
    u32 adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & S;
    u32 ans = 0;
    bool found = false;
    function<void(int, u32, u32)> dfs = [&](int idx, u32 cur, u32 avail) {
        if (found) return;
        if ((D.Np_closed(cur) & S) == S) { ans = cur; found = true; return; }
        u32 rem = avail & (~((1u << idx) - 1u));
        while (rem && !found) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(v + 1, cur | (1u << v), avail & ~adj[v] & ~(1u << v));
        }
    };
    dfs(0, 0, S);
    assert(found);
    return ans;
}

// Lane 109 Q1*
u32 lane109_Q1(const Digraph& D, u32 A1, u32 A2, u32 I) {
    u32 X = A2 & ~D.Np(A1);
    u32 tA1 = A1 | X;
    u32 tA2 = A2 & ~X;
    u32 U = tA1 & ~D.Np(tA2);
    u32 R1 = 0;
    u32 x = I;
    while (x) {
        int r = __builtin_ctz(x); x &= x - 1;
        if ((D.in[r] & (U | tA2)) == 0) R1 |= (1u << r);
    }
    u32 KU = find_ok(D, U & ~D.Np(R1));
    u32 Wp = tA2 & ~(D.Np(R1) | D.Np(KU));
    u32 KW = find_ok(D, Wp);
    return R1 | KU | KW;
}

Digraph random_kcol(mt19937_64& rng, int n, int k, double p, bool allow_digons) {
    Digraph D;
    while (true) {
        D.clear(n);
        for (int i = 0; i < n; ++i) D.col[i] = (i < k) ? i : (int)(rng() % k);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) {
                if (D.col[u] == D.col[v]) continue;
                if (allow_digons) {
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(u, v);
                    if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(v, u);
                } else {
                    if (uniform_real_distribution<double>(0,1)(rng) < p) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                }
            }
        if (D.source_free()) return D;
    }
}

void sa_search_kcol(int k, int n, bool allow_digons, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    vector<u32> qks;
    int min_cov = 1e9, min_disj = 1e9, total_evals = 0;
    bool found_ce = false;
    Digraph bestD;
    for (int r = 0; r < restarts && !found_ce; ++r) {
        double p = allow_digons ? 0.5 : 0.95;
        Digraph D = random_kcol(rng, n, k, p, allow_digons);
        enum_qks(D, qks);
        auto [disj, cov] = count_pairs(D, qks);
        double curE = (cov == 0) ? -1000.0 : (double)cov + 0.001 * disj;
        total_evals++;
        if (cov < min_cov) { min_cov = cov; bestD = D; }
        if (disj < min_disj) min_disj = disj;
        if (cov == 0) { found_ce = true; break; }
        for (int s = 0; s < steps; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.col[u] == D.col[v]) continue;
            Digraph N = D;
            if (allow_digons) {
                if (N.has_arc(u, v)) N.del_arc(u, v); else N.add_arc(u, v);
            } else {
                if (N.has_arc(u, v)) { N.del_arc(u, v); N.add_arc(v, u); }
                else if (N.has_arc(v, u)) { N.del_arc(v, u); N.add_arc(u, v); }
                else { if (rng() & 1) N.add_arc(u, v); else N.add_arc(v, u); }
            }
            if (!N.source_free()) continue;
            enum_qks(N, qks);
            auto [nd, nc] = count_pairs(N, qks);
            total_evals++;
            double nE = (nc == 0) ? -1000.0 : (double)nc + 0.001 * nd;
            double T = max(0.05, 5.0 * (1.0 - (double)s / steps));
            if (nE <= curE || uniform_real_distribution<double>(0,1)(rng) < exp((curE - nE) / T)) {
                D = N; curE = nE; disj = nd; cov = nc;
                if (cov < min_cov) { min_cov = cov; bestD = D; }
                if (disj < min_disj) min_disj = disj;
                if (cov == 0) { found_ce = true; break; }
            }
        }
    }
    cout << "k=" << k << " n=" << n << " dig=" << allow_digons
         << " evals=" << total_evals << " min_cov=" << min_cov
         << " min_disj=" << min_disj << " found_CE=" << found_ce << "\n";
}

void print_mask(u32 m, int n) {
    cout << "{";
    bool first = true;
    for (int i = 0; i < n; ++i) if ((m >> i) & 1) { if (!first) cout << ","; cout << i; first = false; }
    cout << "}";
}

int main() {
    cout << "=== Sanity check k=7, n=7 (should find P7) ===\n";
    sa_search_kcol(7, 7, false, 20, 1000, 777);
    cout << "=== Push k=6, n=11, 12 (dense oriented) ===\n";
    sa_search_kcol(6, 11, false, 40, 1500, 611);
    sa_search_kcol(6, 12, false, 30, 1000, 612);

    cout << "=== Find minimal D8-type witness (5-col where D - Q1* has 0 QKs) ===\n";
    mt19937_64 rng(12345);
    vector<u32> qks;
    for (int n = 6; n <= 9; ++n) {
        bool found = false;
        for (int t = 0; t < 200000 && !found; ++t) {
            Digraph D = random_kcol(rng, n, 5, 0.45, false);
            u32 C[5]{};
            for (int i = 0; i < n; ++i) C[D.col[i]] |= (1u << i);
            u32 A1 = C[0] | C[1], A2 = C[2] | C[3], I = C[4];
            u32 Q1 = lane109_Q1(D, A1, A2, I);
            enum_qks(D, qks);
            int disj_from_Q1 = 0;
            for (u32 q : qks) if ((q & Q1) == 0) disj_from_Q1++;
            if (disj_from_Q1 == 0) {
                found = true;
                auto [disj, cov] = count_pairs(D, qks);
                cout << "Found at n=" << n << " trial=" << t << " |QKs|=" << qks.size()
                     << " total_disj=" << disj << " total_np_cov=" << cov << "\n";
                cout << "  colors: "; for (int i = 0; i < n; ++i) cout << D.col[i] << " "; cout << "\n";
                cout << "  arcs: ";
                for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (D.has_arc(u, v)) cout << u << "->" << v << " ";
                cout << "\n  Q1* = "; print_mask(Q1, n); cout << "\n";
                cout << "  Valid 2-disj-QK N+-covers (first 6):\n";
                int shown = 0;
                u32 all = (1u << n) - 1u;
                for (size_t i = 0; i < qks.size() && shown < 6; ++i)
                    for (size_t j = i + 1; j < qks.size() && shown < 6; ++j)
                        if ((qks[i] & qks[j]) == 0 && (D.Np_closed(qks[i]) | D.Np_closed(qks[j])) == all) {
                            cout << "    "; print_mask(qks[i], n); cout << " , "; print_mask(qks[j], n); cout << "\n";
                            shown++;
                        }
            }
        }
        if (found) break;
    }
    return 0;
}
