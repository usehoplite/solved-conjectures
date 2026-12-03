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

bool is_bipartite(const Digraph& D, uint32_t sub) {
    vector<int> col(D.n, -1);
    for (int s = 0; s < D.n; s++) {
        if (!((sub >> s) & 1) || col[s] != -1) continue;
        col[s] = 0;
        queue<int> q; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint32_t nb = (D.adj[u] | D.radj[u]) & sub;
            for (uint32_t m = nb; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if (col[v] == -1) { col[v] = 1 - col[u]; q.push(v); }
                else if (col[v] == col[u]) return false;
            }
        }
    }
    return true;
}

vector<uint32_t> max_bip_qks(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    unordered_set<uint32_t> res;
    // Find all maximal bipartite subsets (for n <= 10, 2^10 = 1024 is instant!)
    vector<uint32_t> bips;
    for (uint32_t mask = 1; mask <= full; mask++) {
        if (is_bipartite(D, mask)) bips.push_back(mask);
    }
    // Filter to inclusion-maximal bipartite subsets
    vector<bool> is_bip(1u << D.n, false);
    for (uint32_t m : bips) is_bip[m] = true;
    for (uint32_t m : bips) {
        bool maximal = true;
        for (int v = 0; v < D.n; v++) {
            if (!((m >> v) & 1) && is_bip[m | (1u << v)]) { maximal = false; break; }
        }
        if (maximal) {
            for (uint32_t k : all_kernels(D, m)) {
                if (D.out2_closed(k) == full) res.insert(k);
            }
        }
    }
    return vector<uint32_t>(res.begin(), res.end());
}

double weight(const vector<double>& f, uint32_t mask) {
    double s = 0;
    for (uint32_t m = mask; m; m &= m - 1) s += f[__builtin_ctz(m)];
    return s;
}

double min_psi(const Digraph& D, const vector<uint32_t>& fam, mt19937& rng, vector<double>& best_f, int restarts=12, int steps=250) {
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
    mt19937 rng(202604);
    uniform_real_distribution<double> U(0.0, 1.0);

    // 1. Hard KP-Break: D[S] = {0->1->2->3->0, 0->4, 2->4, 4->1} (bipartite, unique 1-kernel {0,2}, 4 not reversible sink), D[T] = T3/T4
    cout << "=== 1. Hard KP-Break (D[S] 5-vtx bipartite w/ unique kernel {0,2}, D[T]=T3/T4): SA on Special QKs ===" << endl;
    double best_hkp = 1e9;
    int hkp_neg = 0;
    for (int run = 0; run < 20; run++) {
        int s_n = 5, t_n = (run % 2 == 0) ? 3 : 4;
        int n = s_n + t_n;
        Digraph D(n);
        D.add_arc(0,1); D.add_arc(1,2); D.add_arc(2,3); D.add_arc(3,0);
        D.add_arc(0,4); D.add_arc(2,4); D.add_arc(4,1);
        for (int u = s_n; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if (rng() % 2) D.add_arc(u, v); else D.add_arc(v, u);
        for (int u = 0; u < s_n; u++)
            for (int v = s_n; v < n; v++) {
                int r = rng() % 3;
                if (r == 0) D.add_arc(u, v);
                else if (r == 1) D.add_arc(v, u);
            }
        auto eval_hkp = [&](const Digraph& G, vector<double>& bf) -> double {
            if (G.has_indom()) return 10.0;
            uint32_t full = (1u << G.n) - 1, smask = (1u << s_n) - 1;
            vector<uint32_t> spec;
            for (uint32_t q : all_qks(G, full)) if ((q & ~smask) == 0) spec.push_back(q);
            for (int v = s_n; v < G.n; v++) {
                uint32_t mv = full & ~(G.adj[v] | G.radj[v] | (1u << v));
                for (uint32_t k : all_kernels(G, mv)) spec.push_back((1u << v) | k);
            }
            return min_psi(G, spec, rng, bf, 10, 200);
        };
        vector<double> bf;
        double cur = eval_hkp(D, bf);
        if (cur < best_hkp) best_hkp = cur;
        for (int step = 0; step < 60; step++) {
            Digraph D2 = D;
            int u = rng() % s_n, v = s_n + rng() % t_n;
            D2.del_arc(u, v); D2.del_arc(v, u);
            int r = rng() % 3;
            if (r == 0) D2.add_arc(u, v);
            else if (r == 1) D2.add_arc(v, u);
            vector<double> bf2;
            double nxt = eval_hkp(D2, bf2);
            if (nxt < cur || (nxt < 5.0 && U(rng) < exp((cur - nxt) / 0.02))) {
                D = D2; cur = nxt;
                if (cur < best_hkp) best_hkp = cur;
            }
        }
        if (cur < -1e-6) hkp_neg++;
    }
    cout << "Hard KP-Break Special QKs: best_psi=" << best_hkp << ", neg=" << hkp_neg << endl;

    // 2. S-homogeneous Multipartite-Break (D[S] acyclic n_S=3, D[T] complete 3-partite 2+2+2, each w in S uniformly adjacent to each part I_a)
    cout << "\n=== 2. S-homogeneous Multipartite-Break (in-dom-free): Special QKs ===" << endl;
    double best_sh = 1e9;
    int sh_tested = 0, sh_neg = 0;
    for (int trial = 0; trial < 400; trial++) {
        int s_n = 3, k = 3, psz = 2, n = s_n + k * psz;
        Digraph D(n);
        for (int u = 0; u < s_n; u++)
            for (int v = u + 1; v < s_n; v++)
                if (rng() % 2) D.add_arc(u, v);
        vector<uint32_t> parts(k, 0);
        for (int a = 0; a < k; a++)
            for (int j = 0; j < psz; j++)
                parts[a] |= (1u << (s_n + a * psz + j));
        for (int a = 0; a < k; a++)
            for (int b = a + 1; b < k; b++)
                for (int i = 0; i < psz; i++)
                    for (int j = 0; j < psz; j++) {
                        int u = s_n + a * psz + i, v = s_n + b * psz + j;
                        if (rng() % 2) D.add_arc(u, v); else D.add_arc(v, u);
                    }
        // Uniform S <-> I_a
        for (int u = 0; u < s_n; u++)
            for (int a = 0; a < k; a++) {
                int r = rng() % 3;
                for (int j = 0; j < psz; j++) {
                    int v = s_n + a * psz + j;
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                }
            }
        sh_tested++;
        uint32_t full = (1u << n) - 1, smask = (1u << s_n) - 1;
        vector<uint32_t> spec;
        for (uint32_t q : all_qks(D, full)) if ((q & ~smask) == 0) spec.push_back(q);
        for (int a = 0; a < k; a++) {
            uint32_t Ia = parts[a], nb = Ia;
            for (uint32_t m = Ia; m; m &= m - 1) { int v = __builtin_ctz(m); nb |= D.adj[v] | D.radj[v]; }
            for (uint32_t ka : all_kernels(D, full & ~nb)) {
                uint32_t q = Ia | ka;
                if (D.out2_closed(q) == full) spec.push_back(q);
            }
        }
        vector<double> bf;
        double ps = min_psi(D, spec, rng, bf, 8, 150);
        if (ps < best_sh) best_sh = ps;
        if (ps < -1e-6) sh_neg++;
    }
    cout << "S-homogeneous Multipartite-Break: tested=" << sh_tested << ", best_psi_spec=" << best_sh << ", neg=" << sh_neg << endl;

    // 3. Off-coloring Q_maxBip(D) on 4-colorable digraphs (n=8,9)
    cout << "\n=== 3. Off-coloring Q_maxBip(D) on 200 random 4-colorable digraphs (n=8,9) ===" << endl;
    double best_mb = 1e9;
    int mb_neg = 0, mb_empty = 0;
    for (int trial = 0; trial < 200; trial++) {
        int n = 8 + (trial % 2);
        Digraph D(n);
        vector<int> col(n);
        for (int i = 0; i < n; i++) col[i] = i % 4;
        double p = (trial % 2 == 0) ? 0.55 : 0.8;
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                if (col[u] == col[v]) continue;
                double r = U(rng);
                if (r < p / 2) D.add_arc(u, v);
                else if (r < p) D.add_arc(v, u);
            }
        auto mb = max_bip_qks(D);
        if (mb.empty()) { mb_empty++; continue; }
        vector<double> bf;
        double pm = min_psi(D, mb, rng, bf, 10, 200);
        if (pm < best_mb) best_mb = pm;
        if (pm < -1e-6) {
            mb_neg++;
            if (mb_neg <= 3) cout << "  [Q_maxBip FAIL] n=" << n << " |mb|=" << mb.size() << " psi=" << pm << endl;
        }
    }
    cout << "Q_maxBip on 4-colorable: empty=" << mb_empty << "/200, neg=" << mb_neg << "/200, best_psi=" << best_mb << endl;
    return 0;
}
