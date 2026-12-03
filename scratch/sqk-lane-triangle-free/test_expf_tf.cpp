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
    double est_expf(const vector<double>& f, int samples, mt19937& rng) const {
        uniform_real_distribution<double> U(1e-12, 1.0);
        vector<pair<double,int>> t(n);
        double sum = 0.0;
        for (int s = 0; s < samples; s++) {
            for (int v = 0; v < n; v++) {
                double rate = max(f[v], 1e-9);
                t[v] = {-log(U(rng)) / rate, v};
            }
            sort(t.begin(), t.end());
            uint64_t alive = (1ULL << n) - 1;
            vector<int> S;
            for (auto &[tv, v] : t) {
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
            uint64_t cov = K | K_out;
            double w = 0.0;
            for (int v = 0; v < n; v++) if ((cov >> v) & 1ULL) w += f[v];
            sum += w;
        }
        return sum / samples;
    }
    double greedy_cl(const vector<double>& f, bool use_out) const {
        uint64_t alive = (1ULL << n) - 1;
        vector<int> S;
        while (alive) {
            int best_v = -1; double best_val = -1.0;
            uint64_t tmp = alive;
            while (tmp) {
                int v = __builtin_ctzll(tmp); tmp &= tmp - 1;
                double val = 0.0;
                if (!use_out) val = f[v];
                else {
                    uint64_t m = ((1ULL << v) | out[v]) & alive;
                    while (m) { int u = __builtin_ctzll(m); m &= m - 1; val += f[u]; }
                }
                if (val > best_val) { best_val = val; best_v = v; }
            }
            S.push_back(best_v);
            alive &= ~((1ULL << best_v) | out[best_v]);
        }
        uint64_t K = 0, K_out = 0;
        for (int i = (int)S.size() - 1; i >= 0; i--) {
            int v = S[i];
            if (!((K_out >> v) & 1ULL)) { K |= (1ULL << v); K_out |= out[v]; }
        }
        uint64_t cov = K | K_out;
        double w = 0.0;
        for (int v = 0; v < n; v++) if ((cov >> v) & 1ULL) w += f[v];
        return w;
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
    mt19937 rng(20261203);

    cout << "=== 1. SA MINIMIZING Exp(f)-CLOCK CL ON TRIANGLE-FREE DIGRAPHS ===\n";
    for (int n : {6, 7, 8, 9, 10}) {
        double global_best = 2.0;
        Digraph best_D(n);
        vector<double> best_f(n);
        for (int r = 0; r < 12; r++) {
            Digraph D(n);
            vector<pair<int,int>> pairs;
            for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) pairs.push_back({u, v});
            shuffle(pairs.begin(), pairs.end(), rng);
            for (auto [u, v] : pairs) {
                if (D.can_add_edge_tf(u, v) && (rng() % 100 < 75)) {
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                }
            }
            vector<double> f(n);
            double s = 0;
            for (int i = 0; i < n; i++) { f[i] = uniform_real_distribution<double>(0.01, 1.0)(rng); s += f[i]; }
            for (int i = 0; i < n; i++) f[i] /= s;

            double cur = D.est_expf(f, 800, rng);
            for (int st = 0; st < 500; st++) {
                double temp = 0.03 * pow(0.02, (double)st / 500.0);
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
                    } else if (op == 1 && !has_uv && !has_vu && cand.can_add_edge_tf(u, v)) {
                        cand.add_arc(u, v);
                    } else if (has_uv) {
                        cand.del_arc(u, v); cand.add_arc(v, u);
                    } else continue;
                }
                double nxt = cand.est_expf(cf, 800, rng);
                if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / temp)) {
                    D = move(cand); f = move(cf); cur = nxt;
                    if (cur < global_best - 1e-6) { global_best = cur; best_D = D; best_f = f; }
                }
            }
        }
        double verify = best_D.est_expf(best_f, 50000, rng);
        cout << "  n=" << n << ": best Exp(f) = " << verify << "\n";
        if (verify < 0.5) {
            cout << "    < 1/2! f = [";
            for (int i = 0; i < n; i++) cout << (i?", ":"") << best_f[i];
            cout << "]\n    Arcs: "; best_D.print_arcs();
        }
    }

    cout << "\n=== 2. GREEDY CL (f(v) AND f(N^+_alive[v])) ON TRIANGLE-FREE DIGRAPHS ===\n";
    for (int use_out = 0; use_out <= 1; use_out++) {
        double worst = 2.0;
        for (int trial = 0; trial < 5000; trial++) {
            int n = 6 + (trial % 7);
            Digraph D(n);
            vector<pair<int,int>> pairs;
            for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) pairs.push_back({u, v});
            shuffle(pairs.begin(), pairs.end(), rng);
            for (auto [u, v] : pairs) {
                if (D.can_add_edge_tf(u, v) && (rng() % 100 < 75)) {
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                }
            }
            vector<double> f(n); double s = 0;
            for (int i = 0; i < n; i++) { f[i] = -log(uniform_real_distribution<double>(1e-6, 1.0)(rng)); s += f[i]; }
            for (double &x : f) x /= s;
            worst = min(worst, D.greedy_cl(f, use_out));
        }
        cout << "  use_out=" << use_out << ": worst = " << worst << "\n";
    }
    return 0;
}
