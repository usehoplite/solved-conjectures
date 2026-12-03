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
    vector<uint64_t> enumerate_qks(uint64_t sub, int limit = 25000) const {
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
        auto qks = enumerate_qks(full, 20000);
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
    pair<double, double> mv_min_and_avg() const {
        double mn = 2.0, sm = 0.0;
        for (int v = 0; v < n; v++) {
            double mv = mv_type1_val(v);
            if (mv < -0.5) return {-1.0, -1.0};
            mn = min(mn, mv);
            sm += mv;
        }
        return {mn, sm / n};
    }
};

vector<pair<int,int>> r35_edges() {
    // C_13({+-1, +-5})
    vector<pair<int,int>> e;
    for (int i = 0; i < 13; i++) {
        e.push_back({i, (i+1)%13});
        e.push_back({i, (i+5)%13});
    }
    return e;
}
vector<pair<int,int>> clebsch_edges() {
    vector<pair<int,int>> e;
    for (int u = 0; u < 16; u++)
        for (int v = u + 1; v < 16; v++) {
            int w = __builtin_popcount(u ^ v);
            if (w == 1 || w == 4) e.push_back({u, v});
        }
    return e;
}
vector<pair<int,int>> grotzsch_edges() {
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; i++) {
        e.push_back({i, (i+1)%5});
        e.push_back({5+i, (i+1)%5});
        e.push_back({5+i, (i+4)%5});
        e.push_back({10, 5+i});
    }
    return e;
}
vector<pair<int,int>> chvatal_edges() {
    return {
        {0,1},{0,4},{0,6},{0,9},{1,2},{1,5},{1,7},{2,3},{2,6},{2,8},
        {3,4},{3,7},{3,9},{4,5},{4,8},{5,10},{5,11},{6,10},{6,11},
        {7,8},{7,11},{8,10},{9,10},{9,11}
    };
}
vector<pair<int,int>> c5_blowup_edges(int k) {
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; i++) {
        int j = (i + 1) % 5;
        for (int a = 0; a < k; a++)
            for (int b = 0; b < k; b++)
                e.push_back({i*k + a, j*k + b});
    }
    return e;
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(424242);

    // 1. Adversarial orientation SA minimizing val_LQK on fixed triangle-free graphs
    cout << "=== 1. ADVERSARIAL ORIENTATION SA FOR val_LQK ===\n";
    vector<tuple<string, int, vector<pair<int,int>>>> graphs = {
        {"Grotzsch", 11, grotzsch_edges()},
        {"Chvatal", 12, chvatal_edges()},
        {"R(3,5)_13", 13, r35_edges()},
        {"C5[E3]_15", 15, c5_blowup_edges(3)},
        {"Clebsch_16", 16, clebsch_edges()}
    };
    for (auto &[name, n, edges] : graphs) {
        double best = 2.0;
        int m = (int)edges.size();
        int restarts = (n <= 13) ? 10 : 5;
        int steps = (n <= 13) ? 400 : 150;
        for (int r = 0; r < restarts; r++) {
            vector<int> dir(m);
            Digraph D(n);
            for (int i = 0; i < m; i++) {
                dir[i] = rng() & 1;
                if (dir[i]) D.add_arc(edges[i].first, edges[i].second);
                else D.add_arc(edges[i].second, edges[i].first);
            }
            double cur = D.val_lqk();
            for (int st = 0; st < steps; st++) {
                double temp = 0.03 * pow(0.02, (double)st / steps);
                int idx = rng() % m;
                auto [u, v] = edges[idx];
                Digraph cand = D;
                if (dir[idx]) { cand.del_arc(u, v); cand.add_arc(v, u); }
                else { cand.del_arc(v, u); cand.add_arc(u, v); }
                double nxt = cand.val_lqk();
                if (nxt < 1.5 && (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / temp))) {
                    D = move(cand);
                    dir[idx] ^= 1;
                    cur = nxt;
                    best = min(best, cur);
                }
            }
        }
        cout << "  " << name << ": min val_LQK = " << best << "\n";
    }

    // 2. SA MAXIMIZING min_v val_{M(v)}(B_v^Type1) on triangle-free oriented graphs (n=10..16)
    cout << "\n=== 2. SA MAXIMIZING min_v M(v) Type-1 ON TRIANGLE-FREE DIGRAPHS ===\n";
    for (int n : {10, 12, 14, 16}) {
        double best_min = -1.0, best_avg = -1.0;
        Digraph best_D(n);
        int restarts = 8;
        int steps = (n <= 12) ? 400 : 200;
        for (int r = 0; r < restarts; r++) {
            Digraph D(n);
            vector<pair<int,int>> pairs;
            for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) pairs.push_back({u, v});
            shuffle(pairs.begin(), pairs.end(), rng);
            for (auto [u, v] : pairs) {
                if (D.can_add_edge_tf(u, v) && (rng() % 100 < 85)) {
                    if (rng() & 1) D.add_arc(u, v);
                    else D.add_arc(v, u);
                }
            }
            auto [cur_mn, cur_avg] = D.mv_min_and_avg();
            double cur_score = cur_mn + 0.1 * cur_avg;
            for (int st = 0; st < steps; st++) {
                double temp = 0.05 * pow(0.05, (double)st / steps);
                Digraph cand = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool has_uv = (cand.out[u] >> v) & 1ULL;
                bool has_vu = (cand.out[v] >> u) & 1ULL;
                int op = rng() % 3;
                if (op == 0 && (has_uv || has_vu)) {
                    if (has_uv) { cand.del_arc(u, v); if (rng() & 1) cand.add_arc(v, u); }
                    else { cand.del_arc(v, u); if (rng() & 1) cand.add_arc(u, v); }
                } else if (op == 1 && !has_uv && !has_vu && cand.can_add_edge_tf(u, v)) {
                    cand.add_arc(u, v);
                } else if (has_uv) {
                    cand.del_arc(u, v); cand.add_arc(v, u);
                } else continue;
                auto [nxt_mn, nxt_avg] = cand.mv_min_and_avg();
                if (nxt_mn < -0.5) continue;
                double nxt_score = nxt_mn + 0.1 * nxt_avg;
                if (nxt_score >= cur_score || uniform_real_distribution<double>(0,1)(rng) < exp((nxt_score - cur_score) / temp)) {
                    D = move(cand);
                    cur_mn = nxt_mn; cur_avg = nxt_avg; cur_score = nxt_score;
                    if (cur_mn > best_min + 1e-9 || (fabs(cur_mn - best_min) < 1e-9 && cur_avg > best_avg)) {
                        best_min = cur_mn; best_avg = cur_avg; best_D = D;
                    }
                }
            }
        }
        cout << "  n=" << n << ": best min_v M(v)_T1 = " << best_min << " (avg=" << best_avg << ")\n";
    }
    return 0;
}
