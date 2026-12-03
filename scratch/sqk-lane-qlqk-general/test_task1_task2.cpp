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
        for (uint32_t m = mask; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            res |= adj[v];
        }
        return res;
    }
    uint32_t out2_closed(uint32_t mask) const {
        return out_closed(out_closed(mask));
    }
    bool has_indom() const {
        for (int x = 0; x < n; x++) {
            for (uint32_t m = adj[x]; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if ((radj[x] & ~radj[v]) == 0) return true;
            }
        }
        return false;
    }
};

vector<uint32_t> all_qks(const Digraph& D, uint32_t sub) {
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
            if ((avail >> v) & 1) {
                dfs(i + 1, chosen | (1u << v), avail & ~(sym[v] | (1u << v)));
            }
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
            if ((avail >> v) & 1) {
                dfs(i + 1, chosen | (1u << v), avail & ~(sym[v] | (1u << v)));
            }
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

double min_psi(const Digraph& D, const vector<uint32_t>& fam, mt19937& rng, vector<double>& best_f, int restarts=15, int steps=400) {
    int n = D.n;
    vector<uint32_t> covs;
    covs.reserve(fam.size());
    for (uint32_t q : fam) covs.push_back(D.out_closed(q));
    sort(covs.begin(), covs.end());
    covs.erase(unique(covs.begin(), covs.end()), covs.end());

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
        if (r == 0) {
            fill(f.begin(), f.end(), 1.0 / n);
        } else if (r % 3 == 1) {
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
    mt19937 rng(2026);

    cout << "=== 1. KP-Break (D[S]=C4/C6, D[T]=semicomplete): Psi-min on Special QKs ===" << endl;
    double min_kp_spec = 1e9;
    int kp_spec_neg = 0, kp_tested = 0;
    for (int trial = 0; trial < 400; trial++) {
        int s_n = (trial % 2 == 0) ? 4 : 6;
        int t_n = 3 + (trial % 3);
        int n = s_n + t_n;
        Digraph D(n);
        for (int i = 0; i < s_n; i++) D.add_arc(i, (i + 1) % s_n);
        if (s_n == 6 && (trial % 4 == 3)) {
            D.add_arc(0, 3); D.add_arc(2, 5);
        }
        for (int u = s_n; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                double r = (double)rng() / rng.max();
                if (r < 0.45) D.add_arc(u, v);
                else if (r < 0.90) D.add_arc(v, u);
                else { D.add_arc(u, v); D.add_arc(v, u); }
            }
        double p = (trial % 3 == 0) ? 0.35 : ((trial % 3 == 1) ? 0.55 : 0.75);
        for (int u = 0; u < s_n; u++)
            for (int v = s_n; v < n; v++) {
                double r = (double)rng() / rng.max();
                if (r < p / 2) D.add_arc(u, v);
                else if (r < p) D.add_arc(v, u);
            }
        if (D.has_indom()) continue;
        kp_tested++;
        uint32_t full = (1u << n) - 1;
        uint32_t smask = (1u << s_n) - 1;
        auto qks = all_qks(D, full);
        vector<uint32_t> spec;
        for (uint32_t q : qks) if ((q & ~smask) == 0) spec.push_back(q);
        for (int v = s_n; v < n; v++) {
            uint32_t mv = full & ~(D.adj[v] | D.radj[v] | (1u << v));
            for (uint32_t a : all_kernels(D, mv)) spec.push_back((1u << v) | a);
        }
        vector<double> bf;
        double ps = min_psi(D, spec, rng, bf, 12, 300);
        if (ps < min_kp_spec) min_kp_spec = ps;
        if (ps < -1e-6) {
            kp_spec_neg++;
            double pa = min_psi(D, qks, rng, bf, 8, 200);
            if (kp_spec_neg <= 3) {
                cout << "  [KP-SPEC FAIL] s_n=" << s_n << " t_n=" << t_n << " psi_spec=" << ps << " psi_all=" << pa << endl;
            }
        }
    }
    cout << "KP-Break in-dom-free tested=" << kp_tested << ", min_psi_spec=" << min_kp_spec << ", spec_neg=" << kp_spec_neg << endl;

    cout << "\n=== 2. Multipartite-Break (D[S] acyclic, D[T] complete 3-partite): Psi-min on Special vs All ===" << endl;
    double min_mp_spec = 1e9, min_mp_all = 1e9;
    int mp_spec_neg = 0, mp_all_neg = 0, mp_tested = 0;
    for (int trial = 0; trial < 300; trial++) {
        int s_n = 3;
        int k = 3;
        int part_sz = 2;
        int t_n = k * part_sz;
        int n = s_n + t_n;
        Digraph D(n);
        for (int u = 0; u < s_n; u++)
            for (int v = u + 1; v < s_n; v++)
                if (rng() % 2) D.add_arc(u, v);
        vector<uint32_t> parts(k, 0);
        for (int a = 0; a < k; a++)
            for (int j = 0; j < part_sz; j++)
                parts[a] |= (1u << (s_n + a * part_sz + j));
        for (int a = 0; a < k; a++)
            for (int b = a + 1; b < k; b++)
                for (int i = 0; i < part_sz; i++)
                    for (int j = 0; j < part_sz; j++) {
                        int u = s_n + a * part_sz + i;
                        int v = s_n + b * part_sz + j;
                        if (rng() % 2) D.add_arc(u, v);
                        else D.add_arc(v, u);
                    }
        double p = 0.5;
        for (int u = 0; u < s_n; u++)
            for (int v = s_n; v < n; v++) {
                double r = (double)rng() / rng.max();
                if (r < p / 2) D.add_arc(u, v);
                else if (r < p) D.add_arc(v, u);
            }
        mp_tested++;
        uint32_t full = (1u << n) - 1;
        uint32_t smask = (1u << s_n) - 1;
        auto qks = all_qks(D, full);
        vector<uint32_t> spec;
        for (uint32_t q : qks) if ((q & ~smask) == 0) spec.push_back(q);
        for (int a = 0; a < k; a++) {
            uint32_t Ia = parts[a];
            uint32_t nb = Ia;
            for (uint32_t m = Ia; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                nb |= D.adj[v] | D.radj[v];
            }
            uint32_t mIa = full & ~nb;
            for (uint32_t ka : all_kernels(D, mIa)) {
                uint32_t q = Ia | ka;
                if (D.out2_closed(q) == full) spec.push_back(q);
            }
        }
        vector<double> bf;
        if (!spec.empty()) {
            double ps = min_psi(D, spec, rng, bf, 10, 250);
            if (ps < min_mp_spec) min_mp_spec = ps;
            if (ps < -1e-6) mp_spec_neg++;
        } else {
            mp_spec_neg++;
        }
        double pa = min_psi(D, qks, rng, bf, 10, 250);
        if (pa < min_mp_all) min_mp_all = pa;
        if (pa < -1e-6) mp_all_neg++;
    }
    cout << "Multipartite-Break tested=" << mp_tested << ", min_psi_spec=" << min_mp_spec << " (neg=" << mp_spec_neg << "), min_psi_all=" << min_mp_all << " (neg=" << mp_all_neg << ")" << endl;

    cout << "\n=== 3. 1-step F_1(D) Psi-min on 400 random digraphs (n=7..9) ===" << endl;
    double min_f1_psi = 1e9;
    int f1_neg = 0;
    for (int trial = 0; trial < 400; trial++) {
        int n = 7 + (trial % 3);
        Digraph D(n);
        double p = (trial % 3 == 0) ? 0.35 : ((trial % 3 == 1) ? 0.55 : 0.75);
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                double r = (double)rng() / rng.max();
                if (r < p / 2) D.add_arc(u, v);
                else if (r < p) D.add_arc(v, u);
                else if (r < p + 0.05) { D.add_arc(u, v); D.add_arc(v, u); }
            }
        auto f1 = f1_qks(D);
        vector<double> bf;
        double pf1 = min_psi(D, f1, rng, bf, 10, 250);
        if (pf1 < min_f1_psi) min_f1_psi = pf1;
        if (pf1 < -1e-6) {
            f1_neg++;
            if (f1_neg <= 3) {
                cout << "  [F1 FAIL] n=" << n << " psi_f1=" << pf1 << " |F1|=" << f1.size() << endl;
            }
        }
    }
    cout << "F_1(D) tested=400, min_psi_f1=" << min_f1_psi << ", f1_neg=" << f1_neg << endl;
    return 0;
}
