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
};

int count_disj(const vector<uint32_t>& qks) {
    int d = 0, m = (int)qks.size();
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            if ((qks[i] & qks[j]) == 0) d++;
    return d;
}

void sa_alpha3_deep() {
    mt19937 rng(12345);
    cout << "=== Deep SA: alpha(D) <= 3 for 0 disjoint QKs (n=7..13, incl. planted sinks) ===\n";
    for (int n : {7, 8, 9, 10, 11, 12, 13}) {
        int best_disj = 1e9;
        Digraph bestD;
        int evals = 0;
        for (int restart = 0; restart < 120; restart++) {
            Digraph D(n);
            int sinks = (restart % 4); // 0, 1, 2, 3 sinks
            int core = n - sinks;
            // Dense core to keep alpha<=3
            for (int i = 0; i < core; i++)
                for (int j = i + 1; j < core; j++) {
                    int r = rng() % 10;
                    if (r < 4) D.add(i, j);
                    else if (r < 8) D.add(j, i);
                    else if (r == 8) { D.add(i, j); D.add(j, i); }
                }
            // Connect core to sinks
            for (int s = core; s < n; s++) {
                for (int u = 0; u < core; u++) {
                    if (rng() % 3 == 0) D.add(u, s);
                }
                if (D.in[s] == 0) D.add(rng() % core, s);
            }
            for (int u = 0; u < core; u++) {
                if (D.in[u] == 0) {
                    int v = (u + 1) % core;
                    D.add(v, u);
                }
            }
            // Repair alpha > 3 by adding random arcs in core
            int tries = 0;
            while (D.alpha() > 3 && tries++ < 50) {
                int u = rng() % core, v = rng() % n;
                if (u != v) D.add(u, v);
            }
            if (!D.source_free() || D.alpha() > 3) continue;
            auto qks = D.all_qks();
            int cur = count_disj(qks);
            if (cur < best_disj) { best_disj = cur; bestD = D; }
            for (int step = 0; step < 500; step++) {
                evals++;
                int u = rng() % core;
                int v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                if (D2.has(u, v)) D2.del(u, v); else D2.add(u, v);
                if (!D2.source_free() || D2.alpha() > 3) continue;
                auto q2 = D2.all_qks();
                int d2 = count_disj(q2);
                if (d2 < cur || (d2 == cur && rng() % 2 == 0) || (d2 <= cur + 2 && rng() % 100 < 5)) {
                    D = D2; cur = d2;
                    if (cur < best_disj) { best_disj = cur; bestD = D; }
                }
                if (best_disj == 0) break;
            }
            if (best_disj == 0) break;
        }
        cout << "  n=" << n << " evals=" << evals << " min_disj=" << best_disj;
        if (best_disj == 0) cout << " *** FOUND! ***";
        cout << "\n";
        if (best_disj <= 1) {
            auto qks = bestD.all_qks();
            cout << "    alpha=" << bestD.alpha() << " #QKs=" << qks.size() << " arcs:";
            for (int u = 0; u < bestD.n; u++)
                for (int v = 0; v < bestD.n; v++)
                    if (bestD.has(u, v)) cout << "(" << u << "," << v << ")";
            cout << "\n    QKs: ";
            for (auto q : qks) {
                cout << "{";
                bool first = true;
                for (int i = 0; i < bestD.n; i++) if ((q >> i) & 1) { if (!first) cout << ","; cout << i; first = false; }
                cout << "} ";
            }
            cout << "\n";
        }
    }
}

int main() {
    sa_alpha3_deep();
    return 0;
}
