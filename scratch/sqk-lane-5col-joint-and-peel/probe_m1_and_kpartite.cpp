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
    bool sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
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

pair<u32, u32> lane104_2okp(const Digraph& D, u32 A1, u32 A2) {
    u32 H = A1 | A2;
    if (H == 0) return {0, 0};
    u32 X = A2 & ~D.Np(A1);
    u32 tA1 = A1 | X;
    u32 tA2 = A2 & ~X;
    u32 U = tA1 & ~D.Np(tA2);
    u32 KU = find_ok(D, U);
    u32 Wp = tA2 & ~D.Np(KU);
    u32 KW = find_ok(D, Wp);
    u32 Q1 = KU | KW;

    u32 B1 = tA1 & ~KU;
    u32 Y = tA2 & ~KW;
    u32 Y0 = Y & ~D.Np(B1);
    u32 KY0 = find_ok(D, Y0);
    u32 B1p = B1 & ~D.Np(KY0);
    u32 KB1p = find_ok(D, B1p);
    u32 Q2 = KY0 | KB1p;
    return {Q1, Q2};
}

pair<u32, u32> engine1A_qks(const Digraph& D, u32 I, u32 A1_full, u32 A2_full) {
    u32 all = (1u << D.n) - 1u;
    u32 Dp = all & ~D.Np_closed(I);
    u32 rem = Dp;
    u32 K0 = 0;
    while (true) {
        u32 srcs = 0, x = rem;
        while (x) {
            int v = __builtin_ctz(x); x &= x - 1;
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (srcs == 0) break;
        K0 |= srcs;
        rem &= ~(srcs | (D.Np(srcs) & rem));
    }
    auto [P1, P2] = lane104_2okp(D, A1_full & rem, A2_full & rem);
    u32 Qp1 = K0 | P1, Qp2 = K0 | P2;
    u32 Q1 = (I & ~D.Np(Qp1)) | Qp1;
    u32 Q2 = (I & ~D.Np(Qp2)) | Qp2;
    return {Q1, Q2};
}

// Test complete k-partite tournaments K_{m,...,m}
void test_complete_kpartite(int k, int m, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int n = k * m;
    vector<u32> qks;
    int min_cov = 1e9, min_disj = 1e9, evals = 0;
    bool found_ce = false;
    Digraph bestD;

    for (int r = 0; r < restarts && !found_ce; ++r) {
        Digraph D;
        while (true) {
            D.clear(n);
            for (int i = 0; i < n; ++i) D.col[i] = i / m;
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (D.col[u] == D.col[v]) continue;
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                }
            if (D.source_free()) break;
        }
        // In complete k-partite, every QK is a subset of ONE color class!
        auto fast_eval = [&](const Digraph& G) -> pair<int,int> {
            u32 all = (1u << n) - 1u;
            qks.clear();
            for (int c = 0; c < k; ++c) {
                int base = c * m;
                for (int mask = 1; mask < (1 << m); ++mask) {
                    u32 S = (u32)mask << base;
                    if (G.Npp_closed(S) == all) qks.push_back(S);
                }
            }
            int M = (int)qks.size();
            vector<u32> np(M);
            for (int i = 0; i < M; ++i) np[i] = G.Np_closed(qks[i]);
            int d = 0, cv = 0;
            for (int i = 0; i < M; ++i)
                for (int j = i + 1; j < M; ++j)
                    if ((qks[i] & qks[j]) == 0) {
                        d++;
                        if ((np[i] | np[j]) == all) cv++;
                    }
            return {d, cv};
        };
        auto [disj, cov] = fast_eval(D);
        evals++;
        double curE = (cov == 0) ? -1000.0 : (double)cov + 0.001 * disj;
        if (cov < min_cov) { min_cov = cov; bestD = D; }
        if (disj < min_disj) min_disj = disj;
        if (cov == 0) { found_ce = true; break; }
        for (int s = 0; s < steps; ++s) {
            int u = rng() % n, v = rng() % n;
            if (D.col[u] == D.col[v]) continue;
            Digraph N = D;
            if (N.has_arc(u, v)) { N.del_arc(u, v); N.add_arc(v, u); }
            else { N.del_arc(v, u); N.add_arc(u, v); }
            if (!N.source_free()) continue;
            auto [nd, nc] = fast_eval(N);
            evals++;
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
    cout << "Complete " << k << "-partite (m=" << m << ", n=" << n << "): evals=" << evals
         << " min_cov=" << min_cov << " min_disj=" << min_disj << " found_CE=" << found_ce << "\n";
}

int main() {
    cout << "=== 1. Complete 5-partite & 6-partite Tournaments ===\n";
    test_complete_kpartite(5, 2, 40, 2000, 502);
    test_complete_kpartite(5, 3, 40, 2000, 503);
    test_complete_kpartite(6, 2, 40, 2000, 602);
    test_complete_kpartite(6, 3, 40, 2000, 603);

    cout << "=== 2. Does Engine 1A's Q1 have a disjoint QK / N+-cover partner in D - Q1? ===\n";
    mt19937_64 rng(777);
    vector<u32> qks;
    int total = 0, single_no_disj = 0, single_no_cov = 0, all5_no_disj = 0, all5_no_cov = 0;
    for (int n = 6; n <= 10; ++n) {
        for (int t = 0; t < 3000; ++t) {
            Digraph D;
            while (true) {
                D.clear(n);
                for (int i = 0; i < n; ++i) D.col[i] = (i < 5) ? i : (int)(rng() % 5);
                double p = 0.3 + 0.4 * (t % 3) / 2.0;
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (D.col[u] == D.col[v]) continue;
                        if (uniform_real_distribution<double>(0,1)(rng) < p) {
                            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                        }
                    }
                if (D.source_free()) break;
            }
            total++;
            enum_qks(D, qks);
            u32 all = (1u << n) - 1u;
            u32 C[5]{};
            for (int i = 0; i < n; ++i) C[D.col[i]] |= (1u << i);
            bool any_disj = false, any_cov = false;
            for (int c = 0; c < 5; ++c) {
                int o[4], idx = 0;
                for (int k = 0; k < 5; ++k) if (k != c) o[idx++] = k;
                auto [Q1, Q2] = engine1A_qks(D, C[c], C[o[0]] | C[o[1]], C[o[2]] | C[o[3]]);
                u32 np1 = D.Np_closed(Q1);
                bool d1 = false, cv1 = false;
                for (u32 q : qks) {
                    if ((q & Q1) == 0) {
                        d1 = true;
                        if ((np1 | D.Np_closed(q)) == all) { cv1 = true; break; }
                    }
                }
                if (c == 4) {
                    if (!d1) single_no_disj++;
                    if (!cv1) single_no_cov++;
                }
                if (d1) any_disj = true;
                if (cv1) any_cov = true;
            }
            if (!any_disj) all5_no_disj++;
            if (!any_cov) all5_no_cov++;
        }
    }
    cout << "Over " << total << " random 5-col digraphs (n=6..10):\n";
    cout << "  Fixed I=C4: Engine1A Q1 has no disjoint QK=" << single_no_disj << ", no N+-cover partner=" << single_no_cov << "\n";
    cout << "  Best of 5 colors: no disjoint QK=" << all5_no_disj << ", no N+-cover partner=" << all5_no_cov << "\n";
    return 0;
}
