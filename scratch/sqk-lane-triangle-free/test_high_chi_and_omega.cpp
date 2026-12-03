#include <bits/stdc++.h>
using namespace std;

struct LPResult { double val; bool ok; };

LPResult solve_game_lp(const vector<uint64_t>& covers, int n) {
    vector<uint64_t> uniq = covers;
    sort(uniq.begin(), uniq.end());
    uniq.erase(unique(uniq.begin(), uniq.end()), uniq.end());
    sort(uniq.begin(), uniq.end(), [](uint64_t a, uint64_t b){
        return __builtin_popcountll(a) > __builtin_popcountll(b);
    });
    vector<uint64_t> maxc;
    for (uint64_t c : uniq) {
        bool sub = false;
        for (uint64_t q : maxc) if ((c & q) == c) { sub = true; break; }
        if (!sub) maxc.push_back(c);
    }
    int m = (int)maxc.size();
    if (m == 0) return {0.0, true};
    vector<vector<double>> T(m + 1, vector<double>(n + 1, 0.0));
    vector<int> B(m), N(n);
    for (int i = 0; i < m; i++) {
        B[i] = n + i;
        uint64_t mask = maxc[i];
        for (int j = 0; j < n; j++) T[i][j] = ((mask >> j) & 1ULL) ? 1.0 : 0.0;
        T[i][n] = 1.0;
    }
    for (int j = 0; j < n; j++) { N[j] = j; T[m][j] = -1.0; }
    T[m][n] = 0.0;

    auto pivot = [&](int r, int s) {
        double inv = 1.0 / T[r][s];
        for (int i = 0; i <= m; i++) {
            if (i == r) continue;
            double factor = T[i][s] * inv;
            if (fabs(factor) < 1e-15) continue;
            for (int j = 0; j <= n; j++) if (j != s) T[i][j] -= factor * T[r][j];
            T[i][s] = -factor;
        }
        for (int j = 0; j <= n; j++) if (j != s) T[r][j] *= inv;
        T[r][s] = inv;
        swap(B[r], N[s]);
    };

    const double EPS = 1e-11;
    bool converged = false;
    for (int iter = 0; iter < 50000; iter++) {
        int s = -1;
        if (iter < 1500) {
            double best = -EPS;
            for (int j = 0; j < n; j++) if (T[m][j] < best) { best = T[m][j]; s = j; }
        } else {
            int best_id = INT_MAX;
            for (int j = 0; j < n; j++) if (T[m][j] < -EPS && N[j] < best_id) { best_id = N[j]; s = j; }
        }
        if (s == -1) { converged = true; break; }
        int r = -1;
        double min_ratio = 1e300;
        for (int i = 0; i < m; i++) {
            if (T[i][s] > EPS) {
                double ratio = T[i][n] / T[i][s];
                if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && B[i] < B[r])) {
                    min_ratio = ratio; r = i;
                }
            }
        }
        if (r == -1) break;
        pivot(r, s);
    }
    if (!converged || T[m][n] <= 1e-12) return {0.0, false};
    return {1.0 / T[m][n], true};
}

struct Digraph {
    int n;
    vector<uint64_t> out, in, adj;
    Digraph(int n=0) : n(n), out(n,0), in(n,0), adj(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v); in[v] |= (1ULL << u);
        adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u);
        if (!((out[v] >> u) & 1ULL)) { adj[u] &= ~(1ULL << v); adj[v] &= ~(1ULL << u); }
    }
    vector<uint64_t> enumerate_qks(uint64_t sub, int limit = 80000) const {
        vector<uint64_t> qks;
        vector<int> verts;
        for (int v = 0; v < n; v++) if ((sub >> v) & 1ULL) verts.push_back(v);
        vector<uint64_t> in2_sub(n, 0), out2_sub(n, 0);
        for (int v : verts) {
            uint64_t in1 = (in[v] & sub) | (1ULL << v), in2 = in1, tmp = in1;
            while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; in2 |= (in[u] & sub); }
            in2_sub[v] = in2;
            uint64_t o1 = (out[v] & sub) | (1ULL << v), o2 = o1; tmp = o1;
            while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; o2 |= (out[u] & sub); }
            out2_sub[v] = o2;
        }
        bool aborted = false;
        function<void(uint64_t, uint64_t, uint64_t)> dfs = [&](uint64_t Q, uint64_t rem, uint64_t cov2) {
            if (aborted) return;
            uint64_t uncov = sub & ~cov2;
            if (uncov == 0) {
                qks.push_back(Q);
                if ((int)qks.size() > limit) { aborted = true; return; }
                if (rem == 0) return;
                int v = __builtin_ctzll(rem);
                uint64_t nrem = rem & ~(1ULL << v);
                dfs(Q | (1ULL << v), nrem & ~adj[v], cov2 | out2_sub[v]);
                dfs(Q, nrem, cov2);
                return;
            }
            int best_u = -1, best_cnt = 1000;
            uint64_t tmp = uncov;
            while (tmp) {
                int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
                int cnt = __builtin_popcountll(in2_sub[u] & rem);
                if (cnt == 0) return;
                if (cnt < best_cnt) { best_cnt = cnt; best_u = u; if (cnt == 1) break; }
            }
            uint64_t cands = in2_sub[best_u] & rem, excl = 0;
            while (cands) {
                int v = __builtin_ctzll(cands); cands &= cands - 1;
                dfs(Q | (1ULL << v), (rem & ~excl & ~(1ULL << v)) & ~adj[v], cov2 | out2_sub[v]);
                excl |= (1ULL << v);
            }
        };
        dfs(0ULL, sub, 0ULL);
        if (aborted) qks.clear();
        return qks;
    }
    uint64_t closed_out(uint64_t Q) const {
        uint64_t c = Q, tmp = Q;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; c |= out[u]; }
        return c;
    }
    pair<double, int> val_lqk(int limit = 60000) const {
        uint64_t full = (1ULL << n) - 1;
        auto qks = enumerate_qks(full, limit);
        if (qks.empty()) return {2.0, -1};
        vector<uint64_t> covers;
        for (auto Q : qks) covers.push_back(closed_out(Q));
        auto lp = solve_game_lp(covers, n);
        return {lp.ok ? lp.val : 2.0, (int)qks.size()};
    }
    int clique_number() const {
        int best = 0;
        function<void(uint64_t, uint64_t, int)> bk = [&](uint64_t R, uint64_t P, int sz) {
            if (P == 0) { best = max(best, sz); return; }
            if (sz + __builtin_popcountll(P) <= best) return;
            while (P) {
                int v = __builtin_ctzll(P);
                P &= ~(1ULL << v);
                bk(R | (1ULL << v), P & adj[v], sz + 1);
            }
        };
        bk(0, (1ULL << n) - 1, 0);
        return best;
    }
};

vector<pair<int,int>> paley17_edges() {
    // QR mod 17: 1, 2, 4, 8, 9, 13, 15, 16
    set<int> qr = {1, 2, 4, 8, 9, 13, 15, 16};
    vector<pair<int,int>> e;
    for (int u = 0; u < 17; u++)
        for (int v = u + 1; v < 17; v++)
            if (qr.count((v - u) % 17)) e.push_back({u, v});
    return e;
}

vector<pair<int,int>> myc_grotzsch_edges() {
    vector<pair<int,int>> g;
    for (int i = 0; i < 5; i++) {
        g.push_back({i, (i+1)%5});
        g.push_back({5+i, (i+1)%5});
        g.push_back({5+i, (i+4)%5});
        g.push_back({10, 5+i});
    }
    int n = 11;
    vector<pair<int,int>> e = g;
    for (auto [u, v] : g) {
        e.push_back({u, n + v});
        e.push_back({v, n + u});
    }
    int apex = 2 * n;
    for (int i = 0; i < n; i++) e.push_back({apex, n + i});
    return e;
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(314159);

    // 1. Paley 17 (omega = 3, K4-free): circulant orientations + SA orientations
    cout << "=== 1. PALEY 17 (n=17, omega=3, K4-free, conjecture >= 2/3 = 0.666667) ===\n";
    auto p17 = paley17_edges();
    {
        Digraph Dtest(17);
        for (auto [u, v] : p17) Dtest.add_arc(u, v);
        cout << "  Verified omega(P_17) = " << Dtest.clique_number() << "\n";
    }
    // All 8 circulant orientations of P_17
    vector<int> gens = {1, 2, 4, 8};
    for (int mask = 0; mask < 8; mask++) {
        vector<int> S = {1};
        for (int i = 1; i < 4; i++) S.push_back(((mask >> (i-1)) & 1) ? (17 - gens[i]) : gens[i]);
        Digraph D(17);
        for (int i = 0; i < 17; i++) for (int s : S) D.add_arc(i, (i + s) % 17);
        auto [v, nq] = D.val_lqk();
        cout << "  Circ P17(";
        for (int i = 0; i < 4; i++) cout << (i?",":"") << S[i];
        cout << "): val_LQK = " << v << " (qks=" << nq << ")\n";
    }
    // SA over orientations of P_17
    double best_p17 = 2.0;
    for (int r = 0; r < 6; r++) {
        int m = (int)p17.size();
        vector<int> dir(m);
        Digraph D(17);
        for (int i = 0; i < m; i++) {
            dir[i] = rng() & 1;
            if (dir[i]) D.add_arc(p17[i].first, p17[i].second);
            else D.add_arc(p17[i].second, p17[i].first);
        }
        double cur = D.val_lqk().first;
        for (int st = 0; st < 200; st++) {
            double temp = 0.02 * pow(0.05, (double)st / 200.0);
            int idx = rng() % m;
            auto [u, v] = p17[idx];
            Digraph cand = D;
            if (dir[idx]) { cand.del_arc(u, v); cand.add_arc(v, u); }
            else { cand.del_arc(v, u); cand.add_arc(u, v); }
            double nxt = cand.val_lqk().first;
            if (nxt < 1.5 && (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / temp))) {
                D = move(cand); dir[idx] ^= 1; cur = nxt;
                best_p17 = min(best_p17, cur);
            }
        }
    }
    cout << "  SA min val_LQK on P_17 = " << best_p17 << "\n\n";

    // 2. Mycielskian of Grotzsch (n=23, chi=5, triangle-free)
    cout << "=== 2. MYCIELSKIAN OF GROTZSCH (n=23, chi=5, triangle-free) ===\n";
    auto mg = myc_grotzsch_edges();
    {
        Digraph Dtest(23);
        for (auto [u, v] : mg) Dtest.add_arc(u, v);
        cout << "  Verified omega(M(Grotzsch)) = " << Dtest.clique_number() << ", |E| = " << mg.size() << "\n";
    }
    double min_mg = 2.0;
    int solved = 0;
    for (int t = 0; t < 20; t++) {
        Digraph D(23);
        for (auto [u, v] : mg) {
            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
        }
        auto [v, nq] = D.val_lqk(80000);
        if (v < 1.5) {
            solved++;
            min_mg = min(min_mg, v);
            if (t < 5 || v < 0.85) cout << "  trial " << t << ": val_LQK = " << v << " (qks=" << nq << ")\n";
        }
    }
    cout << "  Solved " << solved << "/20 random orientations of M(Grotzsch), min val_LQK = " << min_mg << "\n";
    return 0;
}
