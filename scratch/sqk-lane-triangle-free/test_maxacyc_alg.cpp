#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in, adj;
    Digraph(int n=0) : n(n), out(n,0), in(n,0), adj(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v); in[v] |= (1ULL << u);
        adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u);
        if (!((out[v] >> u) & 1ULL)) { adj[u] &= ~(1ULL << v); adj[v] &= ~(1ULL << u); }
    }
    bool can_add_edge_tf(int u, int v) const {
        if (u == v) return false;
        if ((adj[u] >> v) & 1ULL) return true;
        return (adj[u] & adj[v]) == 0;
    }
    // Check if induced subdigraph on mask `S` is acyclic (Kahn's algorithm on bitmasks)
    bool is_acyclic(uint64_t S) const {
        uint64_t rem = S;
        while (rem) {
            uint64_t sources = 0;
            uint64_t tmp = rem;
            while (tmp) {
                int v = __builtin_ctzll(tmp); tmp &= tmp - 1;
                if ((in[v] & rem) == 0) sources |= (1ULL << v);
            }
            if (sources == 0) return false;
            rem &= ~sources;
        }
        return true;
    }
    // Unique 1-kernel of acyclic induced subdigraph on `S`
    uint64_t acyclic_kernel(uint64_t S) const {
        uint64_t rem = S, K = 0;
        while (rem) {
            uint64_t sources = 0;
            uint64_t tmp = rem;
            while (tmp) {
                int v = __builtin_ctzll(tmp); tmp &= tmp - 1;
                if ((in[v] & rem) == 0) sources |= (1ULL << v);
            }
            K |= sources;
            uint64_t kill = sources;
            tmp = sources;
            while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; kill |= out[v]; }
            rem &= ~kill;
        }
        return K;
    }
    uint64_t closed_out(uint64_t Q) const {
        uint64_t c = Q, tmp = Q;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; c |= out[u]; }
        return c;
    }
    // Given ordering perm, build maximal acyclic S and return N^+[K(S)]
    uint64_t maxacyc_cover(const vector<int>& perm) const {
        uint64_t S = 0;
        for (int v : perm) {
            if (is_acyclic(S | (1ULL << v))) S |= (1ULL << v);
        }
        return closed_out(acyclic_kernel(S));
    }
    double est_unif(int samples, mt19937& rng) const {
        vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
        vector<int> cnt(n, 0);
        for (int s = 0; s < samples; s++) {
            shuffle(perm.begin(), perm.end(), rng);
            uint64_t cov = maxacyc_cover(perm);
            for (int v = 0; v < n; v++) if ((cov >> v) & 1ULL) cnt[v]++;
        }
        return (double)(*min_element(cnt.begin(), cnt.end())) / samples;
    }
    double est_expf(const vector<double>& f, int samples, mt19937& rng) const {
        uniform_real_distribution<double> U(1e-12, 1.0);
        vector<pair<double,int>> t(n);
        vector<int> perm(n);
        double sum = 0.0;
        for (int s = 0; s < samples; s++) {
            for (int v = 0; v < n; v++) t[v] = {-log(U(rng)) / max(f[v], 1e-9), v};
            sort(t.begin(), t.end());
            for (int i = 0; i < n; i++) perm[i] = t[i].second;
            uint64_t cov = maxacyc_cover(perm);
            double w = 0.0;
            for (int v = 0; v < n; v++) if ((cov >> v) & 1ULL) w += f[v];
            sum += w;
        }
        return sum / samples;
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
    mt19937 rng(777777);

    for (int tf_only = 1; tf_only >= 0; tf_only--) {
        cout << (tf_only ? "=== TRIANGLE-FREE ORIENTED ===\n" : "\n=== GENERAL ORIENTED ===\n");
        cout << "--- A. SA minimizing min_v Pr_unif[v in N^+[K(MaxAcyc(pi))]] ---\n";
        for (int n : {6, 8, 10, 12}) {
            double gbest = 2.0;
            Digraph best_D(n);
            for (int r = 0; r < 6; r++) {
                Digraph D(n);
                vector<pair<int,int>> pairs;
                for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) pairs.push_back({u, v});
                shuffle(pairs.begin(), pairs.end(), rng);
                for (auto [u, v] : pairs) {
                    if ((!tf_only || D.can_add_edge_tf(u, v)) && (rng() % 100 < 75)) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                }
                double cur = D.est_unif(600, rng);
                for (int st = 0; st < 300; st++) {
                    double temp = 0.03 * pow(0.02, (double)st / 300.0);
                    Digraph cand = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool has_uv = (cand.out[u] >> v) & 1ULL;
                    bool has_vu = (cand.out[v] >> u) & 1ULL;
                    int op = rng() % 3;
                    if (op == 0 && (has_uv || has_vu)) {
                        if (has_uv) { cand.del_arc(u, v); if (rng() & 1) cand.add_arc(v, u); }
                        else { cand.del_arc(v, u); if (rng() & 1) cand.add_arc(u, v); }
                    } else if (op == 1 && !has_uv && !has_vu && (!tf_only || cand.can_add_edge_tf(u, v))) {
                        cand.add_arc(u, v);
                    } else if (has_uv) {
                        cand.del_arc(u, v); cand.add_arc(v, u);
                    } else continue;
                    double nxt = cand.est_unif(600, rng);
                    if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / temp)) {
                        D = move(cand); cur = nxt;
                        if (cur < gbest - 1e-6) { gbest = cur; best_D = D; }
                    }
                }
            }
            double ver = best_D.est_unif(10000, rng);
            cout << "  n=" << n << ": min_v Pr_unif = " << ver << "\n";
            if (ver < 0.5) { cout << "    < 1/2! Arcs: "; best_D.print_arcs(); }
        }

        cout << "--- B. SA minimizing Exp(f) MaxAcyc-1K ---\n";
        for (int n : {6, 8, 10}) {
            double gbest = 2.0;
            Digraph best_D(n);
            vector<double> best_f(n);
            for (int r = 0; r < 6; r++) {
                Digraph D(n);
                vector<pair<int,int>> pairs;
                for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) pairs.push_back({u, v});
                shuffle(pairs.begin(), pairs.end(), rng);
                for (auto [u, v] : pairs) {
                    if ((!tf_only || D.can_add_edge_tf(u, v)) && (rng() % 100 < 75)) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                }
                vector<double> f(n); double s = 0;
                for (int i = 0; i < n; i++) { f[i] = uniform_real_distribution<double>(0.01, 1.0)(rng); s += f[i]; }
                for (double &x : f) x /= s;
                double cur = D.est_expf(f, 500, rng);
                for (int st = 0; st < 300; st++) {
                    double temp = 0.03 * pow(0.02, (double)st / 300.0);
                    Digraph cand = D;
                    vector<double> cf = f;
                    if (rng() & 1) {
                        int idx = rng() % n;
                        cf[idx] *= exp(normal_distribution<double>(0, 0.5)(rng));
                        if (rng() % 5 == 0) cf[idx] = 1e-6;
                        double cs = 0; for (double x : cf) cs += x;
                        for (double &x : cf) x /= cs;
                    } else {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        bool has_uv = (cand.out[u] >> v) & 1ULL;
                        bool has_vu = (cand.out[v] >> u) & 1ULL;
                        int op = rng() % 3;
                        if (op == 0 && (has_uv || has_vu)) {
                            if (has_uv) { cand.del_arc(u, v); if (rng() & 1) cand.add_arc(v, u); }
                            else { cand.del_arc(v, u); if (rng() & 1) cand.add_arc(u, v); }
                        } else if (op == 1 && !has_uv && !has_vu && (!tf_only || cand.can_add_edge_tf(u, v))) {
                            cand.add_arc(u, v);
                        } else if (has_uv) {
                            cand.del_arc(u, v); cand.add_arc(v, u);
                        } else continue;
                    }
                    double nxt = cand.est_expf(cf, 500, rng);
                    if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / temp)) {
                        D = move(cand); f = move(cf); cur = nxt;
                        if (cur < gbest - 1e-6) { gbest = cur; best_D = D; best_f = f; }
                    }
                }
            }
            double ver = best_D.est_expf(best_f, 10000, rng);
            cout << "  n=" << n << ": min Exp(f) = " << ver << "\n";
            if (ver < 0.5) { cout << "    < 1/2! Arcs: "; best_D.print_arcs(); }
        }
    }
    return 0;
}
