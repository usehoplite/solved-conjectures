#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> adj, radj;
    Digraph(int n=0) : n(n), adj(n, 0), radj(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        adj[u] |= (1u << v);
        radj[v] |= (1u << u);
    }
    uint32_t out_closed(uint32_t mask) const {
        uint32_t res = mask;
        for (uint32_t m = mask; m; m &= m - 1) res |= adj[__builtin_ctz(m)];
        return res;
    }
    uint32_t out2_closed(uint32_t mask) const { return out_closed(out_closed(mask)); }
    bool has_indom() const {
        for (int x = 0; x < n; x++)
            for (uint32_t m = adj[x]; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if ((radj[x] & ~radj[v]) == 0) return true;
            }
        return false;
    }
};

vector<uint32_t> all_qks(const Digraph& D, uint32_t sub) {
    if (sub == 0) return {0};
    vector<int> verts;
    for (int v = 0; v < D.n; v++) if ((sub >> v) & 1) verts.push_back(v);
    vector<uint32_t> sym(D.n), outs(D.n);
    for (int v : verts) {
        sym[v] = (D.adj[v] | D.radj[v]) & sub;
        outs[v] = D.adj[v] & sub;
    }
    vector<uint32_t> res;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t chosen, uint32_t avail) {
        uint32_t n1 = chosen;
        for (uint32_t m = chosen; m; m &= m - 1) n1 |= outs[__builtin_ctz(m)];
        uint32_t n2 = n1;
        for (uint32_t m = n1; m; m &= m - 1) n2 |= outs[__builtin_ctz(m)];
        if (n2 == sub) res.push_back(chosen);
        for (int i = idx; i < (int)verts.size(); i++) {
            int v = verts[i];
            if ((avail >> v) & 1)
                dfs(i + 1, chosen | (1u << v), avail & ~(sym[v] | (1u << v)));
        }
    };
    dfs(0, 0, sub);
    return res;
}

vector<uint32_t> all_indep(const Digraph& D) {
    vector<uint32_t> sym(D.n);
    for (int v = 0; v < D.n; v++) sym[v] = D.adj[v] | D.radj[v];
    vector<uint32_t> res;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int v, uint32_t chosen, uint32_t avail) {
        if (chosen) res.push_back(chosen);
        for (int u = v; u < D.n; u++) {
            if ((avail >> u) & 1)
                dfs(u + 1, chosen | (1u << u), avail & ~(sym[u] | (1u << u)));
        }
    };
    dfs(0, 0, (1u << D.n) - 1);
    return res;
}

double weight(const vector<double>& f, uint32_t mask) {
    double s = 0;
    for (uint32_t m = mask; m; m &= m - 1) s += f[__builtin_ctz(m)];
    return s;
}

double rhs_qlqk(const vector<double>& f) {
    double l2 = 0;
    for (double x : f) l2 += x * x;
    return 0.5 + 0.5 * l2;
}

int main() {
    mt19937 rng(4242);
    uniform_real_distribution<double> U(0.0, 1.0);

    cout << "=== Testing lex-max I* and repairs R1 (U=V\\N++[I*]), R3 (H=V\\N+[I*]) on 2000 random digraphs (n=6..9) ===" << endl;
    int total_checks = 0, not_qk = 0;
    int r1_best_fail = 0, r1_worst_fail = 0;
    int r3_best_fail = 0, r3_worst_fail = 0;
    double min_r1_best = 1e9, min_r3_best = 1e9, min_r3_worst = 1e9;

    for (int g = 0; g < 600; g++) {
        int n = 6 + (g % 4); // 6,7,8,9
        Digraph D(n);
        double p = (g % 3 == 0) ? 0.35 : ((g % 3 == 1) ? 0.55 : 0.75);
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                double r = U(rng);
                if (r < p / 2) D.add_arc(u, v);
                else if (r < p) D.add_arc(v, u);
                else if (r < p + 0.05) { D.add_arc(u, v); D.add_arc(v, u); }
            }
        auto indep = all_indep(D);
        uint32_t full = (1u << n) - 1;
        for (int wt = 0; wt < 10; wt++) {
            vector<double> f(n, 0.0);
            if (wt % 2 == 0) {
                double s = 0;
                for (int i = 0; i < n; i++) { f[i] = -log(max(1e-12, U(rng))); s += f[i]; }
                for (double& x : f) x /= s;
            } else {
                int k = 2 + (rng() % (n - 1));
                vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
                shuffle(perm.begin(), perm.end(), rng);
                double s = 0;
                for (int i = 0; i < k; i++) { f[perm[i]] = -log(max(1e-12, U(rng))); s += f[perm[i]]; }
                for (double& x : f) x /= s;
            }
            double rhs = rhs_qlqk(f);
            // Find lex-max I*: max (f(N^+[I]), f(N^{++}[I]), |N^+[I]|, |N^{++}[I]|)
            uint32_t istar = 0;
            tuple<double, double, int, int> best_key(-1, -1, -1, -1);
            for (uint32_t I : indep) {
                uint32_t n1 = D.out_closed(I);
                uint32_t n2 = D.out_closed(n1);
                double w1 = weight(f, n1);
                double w2 = weight(f, n2);
                auto key = make_tuple(round(w1 * 1e9) / 1e9, round(w2 * 1e9) / 1e9, __builtin_popcount(n1), __builtin_popcount(n2));
                if (key > best_key) { best_key = key; istar = I; }
            }
            total_checks++;
            if (D.out2_closed(istar) == full) continue;
            not_qk++;

            // Repair R1: Q' in Q(D[V \ N^{++}[I*]]), form (I* \ N^+(Q')) U Q'
            uint32_t u1 = full & ~D.out2_closed(istar);
            auto q1s = all_qks(D, u1);
            double b1 = -1e9, w1 = 1e9;
            for (uint32_t q : q1s) {
                uint32_t out_q = D.out_closed(q);
                uint32_t rep = (istar & ~out_q) | q;
                // Note: check if rep is a QK!
                if (D.out2_closed(rep) == full) {
                    double val = weight(f, D.out_closed(rep)) - rhs;
                    b1 = max(b1, val);
                    w1 = min(w1, val);
                }
            }
            if (b1 < -1e-9) r1_best_fail++;
            if (w1 < -1e-9) r1_worst_fail++;
            min_r1_best = min(min_r1_best, b1);

            // Repair R3: H = V \ N^+[I*], Q_H in Q(D[H]), form (I* \ N^+(Q_H)) U Q_H
            uint32_t h = full & ~D.out_closed(istar);
            auto q3s = all_qks(D, h);
            double b3 = -1e9, w3 = 1e9;
            for (uint32_t q : q3s) {
                uint32_t out_q = D.out_closed(q);
                uint32_t rep = (istar & ~out_q) | q;
                assert(D.out2_closed(rep) == full);
                double val = weight(f, D.out_closed(rep)) - rhs;
                b3 = max(b3, val);
                w3 = min(w3, val);
            }
            if (b3 < -1e-9) r3_best_fail++;
            if (w3 < -1e-9) r3_worst_fail++;
            min_r3_best = min(min_r3_best, b3);
            min_r3_worst = min(min_r3_worst, w3);
        }
    }
    cout << "Total checks: " << total_checks << ", lex-max I* not QK: " << not_qk << endl;
    cout << "R1 (U=V\\N++[I*]): best_fail=" << r1_best_fail << ", worst_fail=" << r1_worst_fail << ", min_best=" << min_r1_best << endl;
    cout << "R3 (H=V\\N+[I*]):  best_fail=" << r3_best_fail << ", worst_fail=" << r3_worst_fail << ", min_best=" << min_r3_best << ", min_worst=" << min_r3_worst << endl;
    return 0;
}
