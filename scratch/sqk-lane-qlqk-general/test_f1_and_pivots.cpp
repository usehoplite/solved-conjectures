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

    cout << "=== 1. Single-pivot EXACT H_v-lifting on 300 random digraphs (n=7,8) ===" << endl;
    int fails_out = 0, fails_f = 0, fails_diff = 0;
    int fails_out_half = 0, fails_f_half = 0, fails_diff_half = 0;
    double min_out = 1e9, min_f = 1e9, min_diff = 1e9;
    for (int g = 0; g < 300; g++) {
        int n = 7 + (g % 2);
        Digraph D(n);
        double p = 0.55;
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                double r = U(rng);
                if (r < p / 2) D.add_arc(u, v);
                else if (r < p) D.add_arc(v, u);
            }
        uint32_t full = (1u << n) - 1;
        vector<vector<uint32_t>> lifts(n);
        for (int v = 0; v < n; v++) {
            uint32_t hv = full & ~(D.adj[v] | (1u << v));
            for (uint32_t qv : all_qks(D, hv)) {
                if (qv & D.radj[v]) lifts[v].push_back(qv);
                else lifts[v].push_back(qv | (1u << v));
            }
        }
        for (int wt = 0; wt < 10; wt++) {
            vector<double> f(n);
            double s = 0;
            for (int i = 0; i < n; i++) { f[i] = -log(max(1e-12, U(rng))); s += f[i]; }
            for (double& x : f) x /= s;
            double l2 = 0; for (double x : f) l2 += x * x;
            double rhs = 0.5 + 0.5 * l2;

            auto best_lift = [&](int v) -> double {
                double mx = 0;
                for (uint32_t q : lifts[v]) mx = max(mx, weight(f, D.out_closed(q)));
                return mx;
            };
            int v_out = 0, v_f = 0, v_diff = 0;
            for (int v = 1; v < n; v++) {
                if (weight(f, D.adj[v] | (1u << v)) > weight(f, D.adj[v_out] | (1u << v_out))) v_out = v;
                if (f[v] > f[v_f]) v_f = v;
                double d1 = weight(f, D.adj[v] | (1u << v)) - weight(f, D.radj[v]);
                double d0 = weight(f, D.adj[v_diff] | (1u << v_diff)) - weight(f, D.radj[v_diff]);
                if (d1 > d0) v_diff = v;
            }
            double bo = best_lift(v_out), bf = best_lift(v_f), bd = best_lift(v_diff);
            min_out = min(min_out, bo - rhs);
            min_f = min(min_f, bf - rhs);
            min_diff = min(min_diff, bd - rhs);
            if (bo < rhs - 1e-9) fails_out++;
            if (bf < rhs - 1e-9) fails_f++;
            if (bd < rhs - 1e-9) fails_diff++;
            if (bo < 0.5 - 1e-9) fails_out_half++;
            if (bf < 0.5 - 1e-9) fails_f_half++;
            if (bd < 0.5 - 1e-9) fails_diff_half++;
        }
    }
    cout << "max_out:  qlqk_fail=" << fails_out << "/3000 (wlqk_fail=" << fails_out_half << "), min_margin=" << min_out << endl;
    cout << "max_f:    qlqk_fail=" << fails_f << "/3000 (wlqk_fail=" << fails_f_half << "), min_margin=" << min_f << endl;
    cout << "max_diff: qlqk_fail=" << fails_diff << "/3000 (wlqk_fail=" << fails_diff_half << "), min_margin=" << min_diff << endl;

    cout << "\n=== 2. 1-step M(v)-lifting F_1^M(D) on 300 random digraphs (n=7,8) ===" << endl;
    int mv_empty = 0, mv_neg = 0;
    double min_mv = 1e9;
    for (int g = 0; g < 300; g++) {
        int n = 7 + (g % 2);
        Digraph D(n);
        double p = 0.55;
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                double r = U(rng);
                if (r < p / 2) D.add_arc(u, v);
                else if (r < p) D.add_arc(v, u);
            }
        auto fm = f1_mv_qks(D);
        if (fm.empty()) { mv_empty++; continue; }
        vector<double> bf;
        double pm = min_psi(D, fm, rng, bf, 8, 150);
        if (pm < min_mv) min_mv = pm;
        if (pm < -1e-6) mv_neg++;
    }
    cout << "F_1^M(D): empty=" << mv_empty << "/300, neg=" << mv_neg << "/300, min_psi=" << min_mv << endl;

    cout << "\n=== 3. Tournaments n=7..10: F_1(D) vs Q(D) ===" << endl;
    double best_tour_f1 = 1e9;
    int tour_strict = 0, tour_neg = 0;
    for (int t = 0; t < 2000; t++) {
        int n = 7 + (t % 4);
        Digraph D(n);
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if (rng() % 2) D.add_arc(u, v); else D.add_arc(v, u);
        auto qks = all_qks(D, (1u << n) - 1);
        auto f1 = f1_qks(D);
        if (f1.size() < qks.size()) {
            tour_strict++;
            vector<double> bf;
            double pf1 = min_psi(D, f1, rng, bf, 10, 200);
            if (pf1 < best_tour_f1) best_tour_f1 = pf1;
            if (pf1 < -1e-6) {
                tour_neg++;
                if (tour_neg <= 3) cout << "  [TOUR F1 FAIL] n=" << n << " |Q|=" << qks.size() << " |F1|=" << f1.size() << " psi=" << pf1 << endl;
            }
        }
    }
    cout << "Tournaments n=7..10: F1 < Q in " << tour_strict << "/2000, min_psi_f1=" << best_tour_f1 << ", neg=" << tour_neg << endl;
    return 0;
}
