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

vector<uint32_t> f1_mv_qks(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    unordered_set<uint32_t> s;
    for (int v = 0; v < D.n; v++) {
        uint32_t mv = full & ~(D.adj[v] | D.radj[v] | (1u << v));
        for (uint32_t qv : all_qks(D, mv)) {
            uint32_t q = qv | (1u << v);
            if (D.out2_closed(q) == full) s.insert(q);
        }
    }
    return vector<uint32_t>(s.begin(), s.end());
}

double weight(const vector<double>& f, uint32_t mask) {
    double s = 0;
    for (uint32_t m = mask; m; m &= m - 1) s += f[__builtin_ctz(m)];
    return s;
}

double min_psi(const Digraph& D, const vector<uint32_t>& fam, mt19937& rng, vector<double>& best_f, int restarts=15, int steps=300) {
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
            double s = weight(f, c);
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

int main() {
    mt19937 rng(314159);
    uniform_real_distribution<double> U(0.0, 1.0);

    cout << "=== 1. Search smallest tournament counterexample to F_1(T) (n=7,8,9) ===" << endl;
    for (int n = 7; n <= 9; n++) {
        int strict = 0, neg = 0;
        double best_psi = 1e9;
        Digraph best_D;
        vector<double> best_f;
        int trials = (n == 7) ? 5000 : ((n == 8) ? 5000 : 2000);
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++)
                    if (rng() % 2) D.add_arc(u, v); else D.add_arc(v, u);
            auto qks = all_qks(D, (1u << n) - 1);
            auto f1 = f1_qks(D);
            if (f1.size() < qks.size()) {
                strict++;
                vector<double> bf;
                double pf1 = min_psi(D, f1, rng, bf, 15, 300);
                if (pf1 < best_psi) { best_psi = pf1; best_D = D; best_f = bf; }
                if (pf1 < -1e-6) neg++;
            }
        }
        cout << "n=" << n << ": F1<Q in " << strict << "/" << trials << ", neg=" << neg << ", best_psi=" << best_psi << endl;
        if (best_psi < -1e-6) {
            cout << "  arcs: ";
            for (int u = 0; u < n; u++)
                for (int v = 0; v < n; v++)
                    if ((best_D.adj[u] >> v) & 1) cout << "(" << u << "," << v << "), ";
            cout << endl;
            cout << "  best_f: ";
            for (double x : best_f) cout << fixed << setprecision(4) << x << " ";
            cout << endl;
            auto qks = all_qks(best_D, (1u << n) - 1);
            auto f1 = f1_qks(best_D);
            cout << "  |Q|=" << qks.size() << " |F1|=" << f1.size() << endl;
            // Check max cov on best_f
            double mx = 0;
            for (uint32_t q : f1) mx = max(mx, weight(best_f, best_D.out_closed(q)));
            double l2 = 0; for (double x : best_f) l2 += x * x;
            cout << "  max_f1=" << mx << ", rhs=" << (0.5 + 0.5 * l2) << endl;
            break;
        }
    }

    cout << "\n=== 2. SA on F_1^M(D) for general digraphs (n=6,7,8,9) ===" << endl;
    double best_f1m = 1e9;
    int f1m_empty = 0, f1m_neg = 0;
    Digraph best_Dm;
    vector<double> best_fm;
    for (int run = 0; run < 40; run++) {
        int n = 6 + (run % 4);
        Digraph D(n);
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                int r = rng() % 4;
                if (r == 0) D.add_arc(u, v);
                else if (r == 1) D.add_arc(v, u);
            }
        auto eval_m = [&](const Digraph& G, vector<double>& bf) -> double {
            auto fm = f1_mv_qks(G);
            if (fm.empty()) return -100.0;
            return min_psi(G, fm, rng, bf, 8, 150);
        };
        vector<double> bf;
        double cur = eval_m(D, bf);
        if (cur < best_f1m) { best_f1m = cur; best_Dm = D; best_fm = bf; }
        for (int step = 0; step < 60; step++) {
            Digraph D2 = D;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            D2.del_arc(u, v); D2.del_arc(v, u);
            int r = rng() % 4;
            if (r == 0) D2.add_arc(u, v);
            else if (r == 1) D2.add_arc(v, u);
            vector<double> bf2;
            double nxt = eval_m(D2, bf2);
            if (nxt < cur || (double)rng() / rng.max() < exp((cur - nxt) / 0.02)) {
                D = D2; cur = nxt;
                if (cur < best_f1m) { best_f1m = cur; best_Dm = D; best_fm = bf2; }
            }
        }
        if (cur < -50.0) f1m_empty++;
        else if (cur < -1e-6) f1m_neg++;
    }
    cout << "SA F_1^M(D): empty=" << f1m_empty << ", neg=" << f1m_neg << ", best_psi=" << best_f1m << endl;
    if (best_f1m < -1e-6) {
        cout << "  best_Dm (n=" << best_Dm.n << ") arcs: ";
        for (int u = 0; u < best_Dm.n; u++)
            for (int v = 0; v < best_Dm.n; v++)
                if ((best_Dm.adj[u] >> v) & 1) cout << "(" << u << "," << v << "), ";
        cout << endl;
        if (!best_fm.empty()) {
            cout << "  best_fm: ";
            for (double x : best_fm) cout << fixed << setprecision(4) << x << " ";
            cout << endl;
        }
    }
    return 0;
}
