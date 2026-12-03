#include <bits/stdc++.h>
using namespace std;

struct LPResult {
    double val;
    bool ok;
};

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
    for (int iter = 0; iter < 40000; iter++) {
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
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
        if (!((out[v] >> u) & 1ULL)) {
            adj[u] &= ~(1ULL << v);
            adj[v] &= ~(1ULL << u);
        }
    }
    bool can_add_edge_tf(int u, int v) const {
        if (u == v) return false;
        if ((adj[u] >> v) & 1ULL) return true;
        return (adj[u] & adj[v]) == 0;
    }
    vector<uint64_t> enumerate_qks(uint64_t sub, int limit = 30000) const {
        vector<uint64_t> qks;
        vector<int> verts;
        for (int v = 0; v < n; v++) if ((sub >> v) & 1ULL) verts.push_back(v);
        vector<uint64_t> in2_sub(n, 0), out2_sub(n, 0);
        for (int v : verts) {
            uint64_t in1 = (in[v] & sub) | (1ULL << v);
            uint64_t in2 = in1, tmp = in1;
            while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; in2 |= (in[u] & sub); }
            in2_sub[v] = in2;
            uint64_t o1 = (out[v] & sub) | (1ULL << v);
            uint64_t o2 = o1; tmp = o1;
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
                int u = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                int cnt = __builtin_popcountll(in2_sub[u] & rem);
                if (cnt == 0) return;
                if (cnt < best_cnt) { best_cnt = cnt; best_u = u; if (cnt == 1) break; }
            }
            uint64_t cands = in2_sub[best_u] & rem;
            uint64_t excl = 0;
            while (cands) {
                int v = __builtin_ctzll(cands);
                cands &= cands - 1;
                dfs(Q | (1ULL << v), (rem & ~excl & ~(1ULL << v)) & ~adj[v], cov2 | out2_sub[v]);
                excl |= (1ULL << v);
            }
        };
        dfs(0ULL, sub, 0ULL);
        if (aborted) qks.clear();
        return qks;
    }
    uint64_t closed_out(uint64_t Q, uint64_t sub) const {
        uint64_t c = Q, tmp = Q;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; c |= (out[u] & sub); }
        return c;
    }
    uint64_t dist2_out(uint64_t Q, uint64_t sub) const {
        return closed_out(closed_out(Q, sub), sub);
    }
    double val_lqk() const {
        uint64_t full = (1ULL << n) - 1;
        auto qks = enumerate_qks(full, 15000);
        if (qks.empty()) return 2.0;
        vector<uint64_t> covers;
        covers.reserve(qks.size());
        for (auto Q : qks) covers.push_back(closed_out(Q, full));
        auto lp = solve_game_lp(covers, n);
        return lp.ok ? lp.val : 2.0;
    }
    double mv_type1_val(int v) const {
        uint64_t full = (1ULL << n) - 1;
        uint64_t Mv = full & ~(adj[v] | (1ULL << v));
        if (Mv == 0) return 0.0;
        auto qks = enumerate_qks(Mv, 15000);
        if (qks.empty()) return -1.0;
        vector<int> mv_verts;
        for (int u = 0; u < n; u++) if ((Mv >> u) & 1ULL) mv_verts.push_back(u);
        int k = (int)mv_verts.size();
        vector<uint64_t> bad_covers;
        for (uint64_t Qp : qks) {
            if (dist2_out(Qp | (1ULL << v), full) != full) {
                uint64_t co = closed_out(Qp, Mv);
                uint64_t comp = 0;
                for (int i = 0; i < k; i++) if ((co >> mv_verts[i]) & 1ULL) comp |= (1ULL << i);
                bad_covers.push_back(comp);
            }
        }
        if (bad_covers.empty()) return 0.0;
        uint64_t uni = 0;
        for (auto c : bad_covers) uni |= c;
        if (uni != ((1ULL << k) - 1)) return 0.0;
        auto lp = solve_game_lp(bad_covers, k);
        return lp.ok ? lp.val : -1.0;
    }
    void print_arcs() const {
        for (int u = 0; u < n; u++) {
            uint64_t tmp = out[u];
            while (tmp) {
                int v = __builtin_ctzll(tmp); tmp &= tmp - 1;
                cout << "(" << u << "," << v << ") ";
            }
        }
        cout << "\n";
    }
};

Digraph make_circulant(int n, const vector<int>& S) {
    Digraph D(n);
    for (int i = 0; i < n; i++)
        for (int s : S) D.add_arc(i, (i + s + n) % n);
    return D;
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(987654321);

    cout << "=== 1. LARGER TRIANGLE-FREE ORIENTED CIRCULANTS (n=22..25, deg 2..3) ===\n";
    double min_val = 2.0, max_mv = -1.0;
    string min_name, max_mv_name;
    int tested = 0;
    for (int n = 22; n <= 25; n++) {
        int half = (n - 1) / 2;
        vector<int> gens;
        for (int s = 1; s <= half; s++) gens.push_back(s);
        int G = (int)gens.size();
        for (int sz = 2; sz <= 3; sz++) {
            vector<int> idx(sz);
            iota(idx.begin(), idx.end(), 0);
            while (true) {
                vector<int> U;
                for (int i : idx) U.push_back(gens[i]);
                vector<int> pm;
                for (int s : U) { pm.push_back(s); pm.push_back(n - s); }
                bool tri = false;
                for (int a : pm) for (int b : pm) for (int c : pm)
                    if ((a + b + c) % n == 0) tri = true;
                if (!tri) {
                    int masks = (1 << (sz - 1));
                    for (int mask = 0; mask < masks; mask++) {
                        vector<int> S;
                        S.push_back(U[0]);
                        for (int i = 1; i < sz; i++) S.push_back(((mask >> (i-1)) & 1) ? (n - U[i]) : U[i]);
                        Digraph D = make_circulant(n, S);
                        double mv = D.mv_type1_val(0);
                        string name = "C_" + to_string(n) + "(";
                        for (int i = 0; i < sz; i++) name += (i?",":"") + to_string(S[i]);
                        name += ")";
                        if (mv > max_mv + 1e-9) { max_mv = mv; max_mv_name = name; }
                        if (mv >= 0.499) {
                            cout << "  FOUND M(v) Type-1 >= 1/2! val=" << mv << " on " << name << "\n";
                        }
                        if (n <= 23 || sz == 3) {
                            double v = D.val_lqk();
                            if (v < 1.5) {
                                tested++;
                                if (v < min_val - 1e-9) { min_val = v; min_name = name; }
                                if (v < 0.799999) {
                                    cout << "  FOUND val_LQK < 4/5! val=" << v << " on " << name << "\n";
                                }
                            }
                        }
                    }
                }
                int p = sz - 1;
                while (p >= 0 && idx[p] == G - sz + p) p--;
                if (p < 0) break;
                idx[p]++;
                for (int j = p + 1; j < sz; j++) idx[j] = idx[j-1] + 1;
            }
        }
    }
    cout << "Tested " << tested << " larger circulants for val_LQK. Min val_LQK=" << min_val << " (" << min_name << ")\n";
    cout << "Max M(0) Type-1 val (n=22..25) = " << max_mv << " (" << max_mv_name << ")\n\n";

    cout << "=== 2. SA MINIMIZING val_LQK ON TRIANGLE-FREE DIGRAPHS ===\n";
    for (int allow_digon = 0; allow_digon <= 1; allow_digon++) {
        cout << (allow_digon ? "--- General (digons allowed) ---\n" : "--- Oriented (no digons) ---\n");
        for (int n : {7, 8, 9, 10, 11, 12, 13, 14}) {
            double global_best = 2.0;
            Digraph best_D(n);
            int restarts = (n <= 11) ? 15 : 8;
            int steps = (n <= 11) ? 1500 : 600;
            for (int r = 0; r < restarts; r++) {
                Digraph D(n);
                vector<pair<int,int>> pairs;
                for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) pairs.push_back({u, v});
                shuffle(pairs.begin(), pairs.end(), rng);
                for (auto [u, v] : pairs) {
                    if (D.can_add_edge_tf(u, v) && (rng() % 100 < 75)) {
                        if (allow_digon && (rng() % 5 == 0)) { D.add_arc(u, v); D.add_arc(v, u); }
                        else if (rng() & 1) D.add_arc(u, v);
                        else D.add_arc(v, u);
                    }
                }
                double cur = D.val_lqk();
                for (int st = 0; st < steps; st++) {
                    double temp = 0.05 * pow(0.01, (double)st / steps);
                    Digraph cand = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool has_uv = (cand.out[u] >> v) & 1ULL;
                    bool has_vu = (cand.out[v] >> u) & 1ULL;
                    int op = rng() % 3;
                    if (op == 0 && (has_uv || has_vu)) {
                        if (has_uv && !has_vu) { cand.del_arc(u, v); if (rng() & 1) cand.add_arc(v, u); }
                        else if (has_vu && !has_uv) { cand.del_arc(v, u); if (rng() & 1) cand.add_arc(u, v); }
                        else { cand.del_arc(u, v); }
                    } else if (op == 1 && !has_uv && cand.can_add_edge_tf(u, v)) {
                        if (allow_digon || !has_vu) cand.add_arc(u, v);
                    } else if (has_uv && !has_vu) {
                        cand.del_arc(u, v); cand.add_arc(v, u);
                    } else continue;

                    double nxt = cand.val_lqk();
                    if (nxt < 1.5 && (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / temp))) {
                        D = move(cand);
                        cur = nxt;
                        if (cur < global_best - 1e-9) {
                            global_best = cur;
                            best_D = D;
                        }
                    }
                }
            }
            cout << "  n=" << n << ": best val_LQK=" << global_best << "\n";
            if (global_best < 0.799999) {
                cout << "  *** BEAT 4/5! Arcs: "; best_D.print_arcs();
            }
        }
    }
    return 0;
}
