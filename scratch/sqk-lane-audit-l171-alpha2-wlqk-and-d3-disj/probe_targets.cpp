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
    int max_dminus() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, __builtin_popcount(in[i]));
        return m;
    }
    uint32_t np_closed(uint32_t S) const {
        uint32_t r = S;
        for (uint32_t m = S; m; m &= m - 1) r |= out[__builtin_ctz(m)];
        return r;
    }
    uint32_t npp_closed(uint32_t S) const {
        uint32_t p = np_closed(S);
        return np_closed(p);
    }
    bool is_indep(uint32_t S) const {
        for (uint32_t m = S; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            if (out[u] & S) return false;
        }
        return true;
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

void probe_d3_and_a3() {
    mt19937 rng(42);
    cout << "=== Probing Delta+ <= 3 (with sinks & digons) for 0 disjoint QKs ===\n";
    for (int n : {9, 11, 13, 15}) {
        int best_disj = 1e9;
        Digraph bestD;
        int evals = 0;
        for (int restart = 0; restart < 40; restart++) {
            Digraph D(n);
            int num_sinks = (restart % 4);
            int core = n - num_sinks;
            for (int u = 0; u < core; u++) {
                vector<int> cand;
                for (int v = 0; v < n; v++) if (v != u) cand.push_back(v);
                shuffle(cand.begin(), cand.end(), rng);
                int deg = 1 + (rng() % 3);
                for (int k = 0; k < deg && k < (int)cand.size(); k++) D.add(u, cand[k]);
            }
            for (int v = 0; v < n; v++) {
                if (D.in[v] == 0) {
                    for (int u = 0; u < core; u++) {
                        if (u != v && __builtin_popcount(D.out[u]) < 3) {
                            D.add(u, v);
                            break;
                        }
                    }
                    if (D.in[v] == 0) {
                        int u = (v == 0 ? 1 : 0);
                        int w = __builtin_ctz(D.out[u]);
                        D.del(u, w);
                        D.add(u, v);
                    }
                }
            }
            if (!D.source_free() || D.max_dplus() > 3) continue;
            auto qks = D.all_qks();
            int cur_disj = 0;
            for (size_t i = 0; i < qks.size(); i++)
                for (size_t j = i + 1; j < qks.size(); j++)
                    if ((qks[i] & qks[j]) == 0) cur_disj++;
            if (cur_disj < best_disj) { best_disj = cur_disj; bestD = D; }
            for (int step = 0; step < 300; step++) {
                evals++;
                int u = rng() % core;
                int v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                if (D2.has(u, v)) {
                    D2.del(u, v);
                } else {
                    if (__builtin_popcount(D2.out[u]) == 3) {
                        vector<int> outs;
                        for (uint32_t m = D2.out[u]; m; m &= m - 1) outs.push_back(__builtin_ctz(m));
                        D2.del(u, outs[rng() % outs.size()]);
                    }
                    D2.add(u, v);
                }
                if (!D2.source_free() || D2.max_dplus() > 3) continue;
                auto q2 = D2.all_qks();
                int d2 = 0;
                for (size_t i = 0; i < q2.size(); i++)
                    for (size_t j = i + 1; j < q2.size(); j++)
                        if ((q2[i] & q2[j]) == 0) d2++;
                if (d2 <= cur_disj || (rng() % 100 < 5)) {
                    D = D2; cur_disj = d2;
                    if (cur_disj < best_disj) { best_disj = cur_disj; bestD = D; }
                }
                if (best_disj == 0) break;
            }
            if (best_disj == 0) break;
        }
        cout << "  n=" << n << " evals=" << evals << " min_disj_pairs=" << best_disj;
        if (best_disj == 0) cout << "  *** FOUND 0-DISJ-QK WITNESS FOR Delta+<=3! ***";
        cout << "\n";
        if (best_disj == 0) {
            cout << "  Arcs: ";
            for (int u = 0; u < bestD.n; u++)
                for (int v = 0; v < bestD.n; v++)
                    if (bestD.has(u, v)) cout << "(" << u << "," << v << ") ";
            cout << "\n";
        }
    }

    cout << "=== Probing alpha <= 3 (with sinks & digons) for 0 disjoint QKs ===\n";
    for (int n : {8, 9, 10, 11, 12}) {
        int best_disj = 1e9;
        Digraph bestD;
        int evals = 0;
        for (int restart = 0; restart < 40; restart++) {
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    int r = rng() % 10;
                    if (r < 4) D.add(i, j);
                    else if (r < 8) D.add(j, i);
                    else if (r == 8) { D.add(i, j); D.add(j, i); }
                }
            if (!D.source_free() || D.alpha() > 3) continue;
            auto qks = D.all_qks();
            int cur_disj = 0;
            for (size_t i = 0; i < qks.size(); i++)
                for (size_t j = i + 1; j < qks.size(); j++)
                    if ((qks[i] & qks[j]) == 0) cur_disj++;
            if (cur_disj < best_disj) { best_disj = cur_disj; bestD = D; }
            for (int step = 0; step < 300; step++) {
                evals++;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                if (D2.has(u, v)) D2.del(u, v); else D2.add(u, v);
                if (!D2.source_free() || D2.alpha() > 3) continue;
                auto q2 = D2.all_qks();
                int d2 = 0;
                for (size_t i = 0; i < q2.size(); i++)
                    for (size_t j = i + 1; j < q2.size(); j++)
                        if ((q2[i] & q2[j]) == 0) d2++;
                if (d2 <= cur_disj || (rng() % 100 < 5)) {
                    D = D2; cur_disj = d2;
                    if (cur_disj < best_disj) { best_disj = cur_disj; bestD = D; }
                }
                if (best_disj == 0) break;
            }
            if (best_disj == 0) break;
        }
        cout << "  n=" << n << " evals=" << evals << " min_disj_pairs=" << best_disj;
        if (best_disj == 0) cout << "  *** FOUND 0-DISJ-QK WITNESS FOR alpha<=3! ***";
        cout << "\n";
        if (best_disj == 0) {
            cout << "  Arcs: ";
            for (int u = 0; u < bestD.n; u++)
                for (int v = 0; v < bestD.n; v++)
                    if (bestD.has(u, v)) cout << "(" << u << "," << v << ") ";
            cout << "\n";
        }
    }
}

int main() {
    probe_d3_and_a3();
    return 0;
}
