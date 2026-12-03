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
    void del_arc(int u, int v) {
        adj[u] &= ~(1u << v);
        radj[v] &= ~(1u << u);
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

vector<uint32_t> all_kernels(const Digraph& D, uint32_t sub) {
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
        if (n1 == sub) res.push_back(chosen);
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
        for (int u = v; u < D.n; u++)
            if ((avail >> u) & 1)
                dfs(u + 1, chosen | (1u << u), avail & ~(sym[u] | (1u << u)));
    };
    dfs(0, 0, (1u << D.n) - 1);
    return res;
}

vector<uint32_t> f1_qks(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    unordered_set<uint32_t> s;
    for (int v = 0; v < D.n; v++) {
        uint32_t hv = full & ~(D.adj[v] | (1u << v));
        if (hv == 0) { s.insert(1u << v); continue; }
        for (uint32_t qv : all_qks(D, hv)) {
            if (qv & D.radj[v]) s.insert(qv);
            else s.insert(qv | (1u << v));
        }
    }
    return vector<uint32_t>(s.begin(), s.end());
}

double min_psi(const Digraph& D, const vector<uint32_t>& fam, mt19937& rng, vector<double>& best_f, int restarts=12, int steps=300) {
    int n = D.n;
    vector<uint32_t> covs;
    covs.reserve(fam.size());
    for (uint32_t q : fam) covs.push_back(D.out_closed(q));
    sort(covs.begin(), covs.end());
    covs.erase(unique(covs.begin(), covs.end()), covs.end());
    if (covs.empty()) return -1e9;

    auto eval_psi = [&](const vector<double>& f) -> double {
        double l2 = 0;
        for (double x : f) l2 += x * x;
        if (1.0 - l2 < 1e-9) return 1.0;
        double mx = 0;
        for (uint32_t c : covs) {
            double s = 0;
            for (uint32_t m = c; m; m &= m - 1) s += f[__builtin_ctz(m)];
            if (s > mx) mx = s;
        }
        return (mx - 0.5 - 0.5 * l2) / (1.0 - l2);
    };

    double global_best = 1e9;
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int r = 0; r < restarts; r++) {
        vector<double> f(n, 0.0);
        if (r == 0) fill(f.begin(), f.end(), 1.0 / n);
        else if (r % 3 == 1) {
            int k = 2 + (rng() % max(1, n - 1));
            vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), rng);
            double s = 0;
            for (int i = 0; i < k; i++) { f[perm[i]] = -log(max(1e-12, U(rng))); s += f[perm[i]]; }
            for (double& x : f) x /= s;
        } else {
            double s = 0;
            for (int i = 0; i < n; i++) { f[i] = -log(max(1e-12, U(rng))); s += f[i]; }
            for (double& x : f) x /= s;
        }
        double cur = eval_psi(f);
        if (cur < global_best) { global_best = cur; best_f = f; }
        double step = 0.2;
        for (int it = 0; it < steps; it++) {
            if (it == steps / 2) step = 0.05;
            if (it == 3 * steps / 4) step = 0.01;
            int i = rng() % n, j = rng() % n;
            if (i == j) continue;
            double delta = step * (2.0 * U(rng) - 1.0);
            if (f[i] + delta < 0) delta = -f[i];
            if (f[j] - delta < 0) delta = f[j];
            if (fabs(delta) < 1e-12) continue;
            f[i] += delta; f[j] -= delta;
            double nxt = eval_psi(f);
            if (nxt < cur) {
                cur = nxt;
                if (cur < global_best) { global_best = cur; best_f = f; }
            } else {
                f[i] -= delta; f[j] += delta;
            }
        }
    }
    return global_best;
}

double weight(const vector<double>& f, uint32_t mask) {
    double s = 0;
    for (uint32_t m = mask; m; m &= m - 1) s += f[__builtin_ctz(m)];
    return s;
}

int main() {
    mt19937 rng(9999);
    uniform_real_distribution<double> U(0.0, 1.0);

    // 1. Deeper KP-Break test: D[S] = random bipartite (n_S = 5 or 6, hence KP!), D[T] = tournament (n_T = 3, 4)
    cout << "=== 1. KP-Break (D[S] random bipartite n_S=5..6, D[T] tournament n_T=3..4): Special QKs ===" << endl;
    double best_kp = 1e9;
    int kp_tested = 0, kp_neg = 0;
    for (int trial = 0; trial < 500; trial++) {
        int a = 2 + (trial % 2), b = 3; // n_S = 5 or 6
        int s_n = a + b, t_n = 3 + ((trial / 2) % 2);
        int n = s_n + t_n;
        Digraph D(n);
        // Random bipartite on [0..a-1] x [a..s_n-1]
        for (int u = 0; u < a; u++)
            for (int v = a; v < s_n; v++) {
                int r = rng() % 3;
                if (r == 0) D.add_arc(u, v);
                else if (r == 1) D.add_arc(v, u);
            }
        // Tournament on T
        for (int u = s_n; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if (rng() % 2) D.add_arc(u, v); else D.add_arc(v, u);
        // S <-> T
        for (int u = 0; u < s_n; u++)
            for (int v = s_n; v < n; v++) {
                int r = rng() % 3;
                if (r == 0) D.add_arc(u, v);
                else if (r == 1) D.add_arc(v, u);
            }
        if (D.has_indom()) continue;
        kp_tested++;
        uint32_t full = (1u << n) - 1, smask = (1u << s_n) - 1;
        vector<uint32_t> spec;
        for (uint32_t q : all_qks(D, full)) if ((q & ~smask) == 0) spec.push_back(q);
        for (int v = s_n; v < n; v++) {
            uint32_t mv = full & ~(D.adj[v] | D.radj[v] | (1u << v));
            for (uint32_t k : all_kernels(D, mv)) spec.push_back((1u << v) | k);
        }
        vector<double> bf;
        double ps = min_psi(D, spec, rng, bf, 10, 200);
        if (ps < best_kp) best_kp = ps;
        if (ps < -1e-6) {
            kp_neg++;
            cout << "  [KP-SPEC FAIL] s_n=" << s_n << " t_n=" << t_n << " psi=" << ps << endl;
        }
    }
    cout << "KP-Break random bipartite tested=" << kp_tested << ", min_psi_spec=" << best_kp << ", neg=" << kp_neg << endl;

    // 2. F_1(D) on 4-colorable digraphs (n=8, 9, 10) AND check when F_1(D) != Q(D)
    cout << "\n=== 2. F_1(D) on 4-colorable digraphs (n=8,9,10) ===" << endl;
    double best_f1_4c = 1e9;
    int f1_strict_sub = 0, f1_4c_neg = 0;
    for (int trial = 0; trial < 300; trial++) {
        int n = 8 + (trial % 3); // 8,9,10
        Digraph D(n);
        vector<int> col(n);
        for (int i = 0; i < n; i++) col[i] = i % 4;
        double p = (trial % 2 == 0) ? 0.5 : 0.75;
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                if (col[u] == col[v]) continue;
                double r = U(rng);
                if (r < p / 2) D.add_arc(u, v);
                else if (r < p) D.add_arc(v, u);
            }
        auto qks = all_qks(D, (1u << n) - 1);
        auto f1 = f1_qks(D);
        if (f1.size() < qks.size()) f1_strict_sub++;
        vector<double> bf;
        double pf1 = min_psi(D, f1, rng, bf, 10, 200);
        if (pf1 < best_f1_4c) best_f1_4c = pf1;
        if (pf1 < -1e-6) f1_4c_neg++;
    }
    cout << "4-colorable F_1(D): tested=300, F_1 != Q(D) in " << f1_strict_sub << "/300, min_psi=" << best_f1_4c << ", neg=" << f1_4c_neg << endl;

    // 3. Find smallest counterexample to H_{I*}-lifting (Repair R3) on n=6,7
    cout << "\n=== 3. Search for small (n=6,7) counterexample to H_{I*}-lifting (R3) ===" << endl;
    bool found_r3 = false;
    for (int n = 6; n <= 7 && !found_r3; n++) {
        for (int g = 0; g < 3000 && !found_r3; g++) {
            Digraph D(n);
            double p = 0.55;
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    double r = U(rng);
                    if (r < p / 2) D.add_arc(u, v);
                    else if (r < p) D.add_arc(v, u);
                }
            auto indep = all_indep(D);
            uint32_t full = (1u << n) - 1;
            for (int wt = 0; wt < 15 && !found_r3; wt++) {
                vector<double> f(n);
                double s = 0;
                for (int i = 0; i < n; i++) { f[i] = (rng() % 5); s += f[i]; }
                if (s == 0) continue;
                for (double& x : f) x /= s;
                double l2 = 0; for (double x : f) l2 += x * x;
                double rhs = 0.5 + 0.5 * l2;
                uint32_t istar = 0;
                tuple<double, double, int, int> best_key(-1, -1, -1, -1);
                for (uint32_t I : indep) {
                    uint32_t n1 = D.out_closed(I), n2 = D.out_closed(n1);
                    auto key = make_tuple(round(weight(f, n1) * 1e9) / 1e9, round(weight(f, n2) * 1e9) / 1e9, __builtin_popcount(n1), __builtin_popcount(n2));
                    if (key > best_key) { best_key = key; istar = I; }
                }
                if (D.out2_closed(istar) == full) continue;
                uint32_t h = full & ~D.out_closed(istar);
                auto qhs = all_qks(D, h);
                double best_rep = -1;
                for (uint32_t q : qhs) {
                    uint32_t rep = (istar & ~D.out_closed(q)) | q;
                    best_rep = max(best_rep, weight(f, D.out_closed(rep)));
                }
                if (best_rep < rhs - 1e-6) {
                    found_r3 = true;
                    cout << "FOUND R3 FAIL at n=" << n << ": best_rep=" << best_rep << " < rhs=" << rhs << " (I* cov=" << weight(f, D.out_closed(istar)) << ")" << endl;
                    cout << "  arcs: ";
                    for (int u = 0; u < n; u++)
                        for (int v = 0; v < n; v++)
                            if ((D.adj[u] >> v) & 1) cout << "(" << u << "," << v << "), ";
                    cout << endl;
                    cout << "  f (scaled): ";
                    for (int i = 0; i < n; i++) cout << round(f[i] * s) << "/" << s << " ";
                    cout << endl;
                    cout << "  istar mask=" << istar << endl;
                }
            }
        }
    }
    return 0;
}
