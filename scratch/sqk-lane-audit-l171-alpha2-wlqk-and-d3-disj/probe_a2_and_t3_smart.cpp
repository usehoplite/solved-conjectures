#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    int max_dplus() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, __builtin_popcount(out[i]));
        return m;
    }
    uint32_t np_closed(uint32_t S) const {
        uint32_t r = S;
        for (uint32_t m = S; m; m &= m - 1) r |= out[__builtin_ctz(m)];
        return r;
    }
    uint32_t npp_closed(uint32_t S) const {
        return np_closed(np_closed(S));
    }
    vector<uint32_t> all_qks() const {
        vector<uint32_t> res;
        uint32_t all = (1u << n) - 1;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbid) {
            if (idx == n) {
                if (cur && npp_closed(cur) == all) res.push_back(cur);
                return;
            }
            dfs(idx + 1, cur, forbid);
            if (!((forbid >> idx) & 1u)) {
                dfs(idx + 1, cur | (1u << idx), forbid | out[idx] | in[idx] | (1u << idx));
            }
        };
        dfs(0, 0, 0);
        return res;
    }
    int alpha() const {
        int best = 0;
        function<void(int, int, uint32_t)> dfs = [&](int idx, int sz, uint32_t forbid) {
            if (sz + (n - idx) <= best) return;
            if (idx == n) { best = max(best, sz); return; }
            if (!((forbid >> idx) & 1u)) {
                dfs(idx + 1, sz + 1, forbid | out[idx] | in[idx] | (1u << idx));
            }
            dfs(idx + 1, sz, forbid);
        };
        dfs(0, 0, 0);
        return best;
    }
    bool has_1qk() const {
        uint32_t all = (1u << n) - 1;
        for (int i = 0; i < n; i++) if (npp_closed(1u << i) == all) return true;
        return false;
    }
};

// Compute approximate min_{w in Delta} max_{Q in QKs} w(N^+[Q]) via multiplicative weights
double approx_beta_wlqk(const Digraph& D, const vector<uint32_t>& qks, vector<double>& out_w) {
    int n = D.n, m = (int)qks.size();
    vector<uint32_t> cov(m);
    for (int i = 0; i < m; i++) cov[i] = D.np_closed(qks[i]);
    vector<double> w(n, 1.0 / n);
    vector<double> avg_w(n, 0.0);
    int T = 400;
    double eta = 0.25;
    for (int t = 0; t < T; t++) {
        // find Q maximizing w(cov[Q])
        int best_q = 0;
        double best_v = -1.0;
        for (int i = 0; i < m; i++) {
            double s = 0;
            for (uint32_t mask = cov[i]; mask; mask &= mask - 1) s += w[__builtin_ctz(mask)];
            if (s > best_v) { best_v = s; best_q = i; }
        }
        for (int v = 0; v < n; v++) avg_w[v] += w[v];
        // decrease weights on cov[best_q]
        double sum = 0;
        for (int v = 0; v < n; v++) {
            if ((cov[best_q] >> v) & 1u) w[v] *= exp(-eta);
            sum += w[v];
        }
        for (int v = 0; v < n; v++) w[v] /= sum;
    }
    for (int v = 0; v < n; v++) avg_w[v] /= T;
    out_w = avg_w;
    double best_v = 0;
    for (int i = 0; i < m; i++) {
        double s = 0;
        for (uint32_t mask = cov[i]; mask; mask &= mask - 1) s += avg_w[__builtin_ctz(mask)];
        best_v = max(best_v, s);
    }
    return best_v;
}

int count_disj(const vector<uint32_t>& qks) {
    int d = 0, m = (int)qks.size();
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            if ((qks[i] & qks[j]) == 0) d++;
    return d;
}

void search_a2_min_beta() {
    mt19937 rng(777);
    cout << "=== Target 2: Searching alpha<=2 for minimum beta_WLQK (n=6..10) ===\n";
    for (int n : {7, 8, 9, 10}) {
        double best_beta = 1.0;
        Digraph bestD;
        vector<double> bestW;
        for (int restart = 0; restart < 40; restart++) {
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    int r = rng() % 10;
                    if (r < 4) D.add(i, j);
                    else if (r < 8) D.add(j, i);
                    else if (r == 8) { D.add(i, j); D.add(j, i); }
                }
            int tries = 0;
            while (D.alpha() > 2 && tries++ < 80) {
                int u = rng() % n, v = rng() % n;
                if (u != v) D.add(u, v);
            }
            if (!D.source_free() || D.alpha() > 2) continue;
            auto qks = D.all_qks();
            vector<double> w;
            double cur = approx_beta_wlqk(D, qks, w);
            if (cur < best_beta) { best_beta = cur; bestD = D; bestW = w; }
            for (int step = 0; step < 250; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                if (D2.has(u, v)) D2.del(u, v); else D2.add(u, v);
                if (!D2.source_free() || D2.alpha() > 2) continue;
                auto q2 = D2.all_qks();
                vector<double> w2;
                double b2 = approx_beta_wlqk(D2, q2, w2);
                if (b2 < cur || (b2 < cur + 0.015 && rng() % 100 < 10)) {
                    D = D2; cur = b2;
                    if (cur < best_beta) { best_beta = cur; bestD = D; bestW = w2; }
                }
            }
        }
        auto qks = bestD.all_qks();
        int n1qk = 0;
        for (auto q : qks) if (__builtin_popcount(q) == 1) n1qk++;
        cout << "  n=" << n << " min_beta_approx=" << fixed << setprecision(5) << best_beta
             << " #QKs=" << qks.size() << " #1QKs=" << n1qk << "\n";
    }
}

void search_a3_and_d3_no1qk() {
    mt19937 rng(999);
    cout << "=== Target 3A: Smart SA for alpha<=3, NO 1-QKs (or min disj/QKs) ===\n";
    for (int n : {8, 9, 10, 11, 12}) {
        int best_disj = 1e9;
        Digraph bestD;
        for (int restart = 0; restart < 150; restart++) {
            Digraph D(n);
            int sinks = (restart % 4);
            int core = n - sinks;
            for (int i = 0; i < core; i++)
                for (int j = i + 1; j < core; j++) {
                    int r = rng() % 10;
                    if (r < 4) D.add(i, j);
                    else if (r < 8) D.add(j, i);
                }
            for (int s = core; s < n; s++) {
                D.add(rng() % core, s);
                if (rng() % 2) D.add(rng() % core, s);
            }
            for (int u = 0; u < core; u++) if (D.in[u] == 0) D.add((u + 1) % core, u);
            int tries = 0;
            while (D.alpha() > 3 && tries++ < 80) {
                int u = rng() % core, v = rng() % n;
                if (u != v) D.add(u, v);
            }
            if (!D.source_free() || D.alpha() > 3) continue;
            auto score_fn = [&](const Digraph& G) -> pair<int, double> {
                auto qks = G.all_qks();
                int d = count_disj(qks);
                int n1 = 0;
                for (auto q : qks) if (__builtin_popcount(q) == 1) n1++;
                // strongly penalize having <=2 QKs or having 1-QKs
                double sc = d + 10.0 * n1 + (qks.size() <= 2 ? 50.0 : 0.0);
                return {d, sc};
            };
            auto [cd, csc] = score_fn(D);
            if (cd < best_disj) { best_disj = cd; bestD = D; }
            for (int step = 0; step < 500; step++) {
                int u = rng() % core, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                if (D2.has(u, v)) D2.del(u, v); else D2.add(u, v);
                if (!D2.source_free() || D2.alpha() > 3) continue;
                auto [d2, sc2] = score_fn(D2);
                if (sc2 < csc || (sc2 <= csc + 2.0 && rng() % 100 < 8)) {
                    D = D2; cd = d2; csc = sc2;
                    if (cd < best_disj) { best_disj = cd; bestD = D; }
                }
                if (best_disj == 0) break;
            }
            if (best_disj == 0) break;
        }
        auto qks = bestD.all_qks();
        cout << "  n=" << n << " min_disj=" << best_disj << " #QKs=" << qks.size();
        if (best_disj == 0) cout << " *** FOUND 0-DISJ-QK ALPHA<=3! ***";
        cout << "\n";
    }
}

int main() {
    search_a2_min_beta();
    search_a3_and_d3_no1qk();
    return 0;
}
