#include <bits/stdc++.h>
using namespace std;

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
    uint64_t closed_out(uint64_t Q) const {
        uint64_t c = Q, tmp = Q;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; c |= out[u]; }
        return c;
    }
    // Chvatal-Lovasz QK from permutation perm[0..n-1]
    uint64_t cl_qk(const vector<int>& perm) const {
        uint64_t alive = (1ULL << n) - 1;
        vector<int> S;
        for (int v : perm) {
            if ((alive >> v) & 1ULL) {
                S.push_back(v);
                alive &= ~((1ULL << v) | out[v]);
            }
        }
        uint64_t K = 0, K_out = 0;
        for (int i = (int)S.size() - 1; i >= 0; i--) {
            int v = S[i];
            if (!((K_out >> v) & 1ULL)) {
                K |= (1ULL << v);
                K_out |= out[v];
            }
        }
        return K;
    }
    // Estimate min_v Pr[v in N^+[K(pi)]] over uniform random permutations
    double est_unif_cl(int samples, mt19937& rng) const {
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        vector<int> cnt(n, 0);
        for (int s = 0; s < samples; s++) {
            shuffle(perm.begin(), perm.end(), rng);
            uint64_t cov = closed_out(cl_qk(perm));
            for (int v = 0; v < n; v++) if ((cov >> v) & 1ULL) cnt[v]++;
        }
        int mn = *min_element(cnt.begin(), cnt.end());
        return (double)mn / samples;
    }
    // Exact min_v Pr[v in N^+[K(pi)]] for n <= 8
    double exact_unif_cl() const {
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        vector<int> cnt(n, 0);
        int tot = 0;
        do {
            uint64_t cov = closed_out(cl_qk(perm));
            for (int v = 0; v < n; v++) if ((cov >> v) & 1ULL) cnt[v]++;
            tot++;
        } while (next_permutation(perm.begin(), perm.end()));
        int mn = *min_element(cnt.begin(), cnt.end());
        return (double)mn / tot;
    }
    void print_arcs() const {
        for (int u = 0; u < n; u++) {
            uint64_t tmp = out[u];
            while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; cout << "(" << u << "," << v << ") "; }
        }
        cout << "\n";
    }
};

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(123456);

    cout << "=== SA MINIMIZING min_v Pr_unif[v in N^+[K_CL(pi)]] ON TRIANGLE-FREE DIGRAPHS ===\n";
    for (int n : {6, 7, 8, 9, 10, 12}) {
        double global_best = 2.0;
        Digraph best_D(n);
        int restarts = 10;
        int steps = 600;
        int samples = (n <= 7) ? 0 : 1500;
        for (int r = 0; r < restarts; r++) {
            Digraph D(n);
            vector<pair<int,int>> pairs;
            for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) pairs.push_back({u, v});
            shuffle(pairs.begin(), pairs.end(), rng);
            for (auto [u, v] : pairs) {
                if (D.can_add_edge_tf(u, v) && (rng() % 100 < 75)) {
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                }
            }
            auto eval = [&](const Digraph& G) {
                return (n <= 7) ? G.exact_unif_cl() : G.est_unif_cl(samples, rng);
            };
            double cur = eval(D);
            for (int st = 0; st < steps; st++) {
                double temp = 0.03 * pow(0.02, (double)st / steps);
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
                double nxt = eval(cand);
                if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / temp)) {
                    D = move(cand); cur = nxt;
                    if (cur < global_best - 1e-6) { global_best = cur; best_D = D; }
                }
            }
        }
        double verify = (n <= 8) ? best_D.exact_unif_cl() : best_D.est_unif_cl(20000, rng);
        cout << "  n=" << n << ": min_v Pr_unif = " << verify << "\n";
        if (verify < 0.5) { cout << "    < 1/2! Arcs: "; best_D.print_arcs(); }
    }
    return 0;
}
