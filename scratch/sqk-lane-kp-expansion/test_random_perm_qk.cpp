#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    uint32_t out_nb(uint32_t S) const {
        uint32_t res = 0, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); res |= out[u]; tmp &= tmp - 1; }
        return res;
    }
};

// Given a permutation pi of 0..n-1, compute Chvatal-Lovasz QK Q(pi)
uint32_t perm_qk(const Digraph& D, const vector<int>& pi) {
    uint32_t rem = (1u << D.n) - 1;
    vector<int> pivots;
    for (int v : pi) {
        if ((rem >> v) & 1) {
            pivots.push_back(v);
            rem &= ~((1u << v) | D.out[v]);
        }
    }
    uint32_t Q = 0, Q_out = 0;
    for (int i = (int)pivots.size() - 1; i >= 0; i--) {
        int v = pivots[i];
        if (!((Q_out >> v) & 1)) {
            Q |= (1u << v);
            Q_out |= D.out[v];
        }
    }
    return Q;
}

double eval_f(const Digraph& D, uint32_t Q, const vector<double>& f) {
    uint32_t cov = Q | D.out_nb(Q);
    double s = 0.0;
    while (cov) { s += f[__builtin_ctz(cov)]; cov &= cov - 1; }
    return s;
}

// Estimate E[f(N^+[Q(pi)])] under weights w (smaller Exp(w_v) comes first)
double estimate_exp(const Digraph& D, const vector<double>& f, const vector<double>& w, int samples, mt19937& rng) {
    int n = D.n;
    vector<pair<double,int>> keys(n);
    vector<int> pi(n);
    double total = 0.0;
    uniform_real_distribution<double> U(1e-12, 1.0);
    for (int s = 0; s < samples; s++) {
        for (int v = 0; v < n; v++) {
            double rate = max(w[v], 1e-9);
            keys[v] = {-log(U(rng)) / rate, v};
        }
        sort(keys.begin(), keys.end());
        for (int i = 0; i < n; i++) pi[i] = keys[i].second;
        uint32_t Q = perm_qk(D, pi);
        total += eval_f(D, Q, f);
    }
    return total / samples;
}

int main() {
    cout << fixed << setprecision(5);
    mt19937 rng(42);

    // Construct adversarial weighted digraphs:
    // 1. Heavy vertex v with arc to a C3, or a C3 with arcs to a heavy vertex!
    // Wait: test a "blow-up" / skewed weight on a star, a C3+leaf, a tournament with skewed weights!
    // Example A: Transitive T_3 + heavy sink? No, sinks are easy.
    // Example B: v_0 (weight 0.49) -> v_1 (weight 0.51), and v_1 -> v_2 -> v_3 -> v_1 (C3 of tiny weights)!
    {
        Digraph D(4);
        D.add_arc(0, 1);
        D.add_arc(1, 2); D.add_arc(2, 3); D.add_arc(3, 1);
        vector<double> f = {0.01, 0.97, 0.01, 0.01};
        vector<double> unif(4, 1.0);
        vector<double> invf(4), fnp(4), invfnp(4);
        for (int v = 0; v < 4; v++) {
            invf[v] = 1.0 / max(f[v], 1e-6);
            double s = f[v];
            uint32_t nb = D.out[v];
            while (nb) { s += f[__builtin_ctz(nb)]; nb &= nb - 1; }
            fnp[v] = s;
            invfnp[v] = 1.0 / max(s, 1e-6);
        }
        cout << "Example B (0->1, C3(1,2,3), heavy 1):" << endl;
        cout << "  unif:   " << estimate_exp(D, f, unif, 5000, rng) << endl;
        cout << "  f:      " << estimate_exp(D, f, f, 5000, rng) << endl;
        cout << "  1/f:    " << estimate_exp(D, f, invf, 5000, rng) << endl;
        cout << "  f(N+):  " << estimate_exp(D, f, fnp, 5000, rng) << endl;
        cout << "  1/f(N+):" << estimate_exp(D, f, invfnp, 5000, rng) << endl;
    }

    // Example C: 500 random weighted digraphs on n=6..10 (both uniform and heavily skewed Dirichlet weights!)
    double min_unif = 1.0, min_f = 1.0, min_invf = 1.0, min_fnp = 1.0, min_invfnp = 1.0;
    for (int t = 0; t < 500; t++) {
        int n = 6 + (t % 5);
        Digraph D(n);
        double p = 0.25 + 0.65 * (t % 7) / 7.0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (uniform_real_distribution<double>(0,1)(rng) < p) {
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }
        // Skewed weights: exp(N(0, 2))
        vector<double> f(n);
        double sum = 0;
        normal_distribution<double> norm(0.0, 2.0);
        for (int v = 0; v < n; v++) { f[v] = exp(norm(rng)); sum += f[v]; }
        for (int v = 0; v < n; v++) f[v] /= sum;

        vector<double> unif(n, 1.0), invf(n), fnp(n), invfnp(n);
        for (int v = 0; v < n; v++) {
            invf[v] = 1.0 / max(f[v], 1e-9);
            double s = f[v];
            uint32_t nb = D.out[v];
            while (nb) { s += f[__builtin_ctz(nb)]; nb &= nb - 1; }
            fnp[v] = s;
            invfnp[v] = 1.0 / max(s, 1e-9);
        }
        min_unif   = min(min_unif,   estimate_exp(D, f, unif, 400, rng));
        min_f      = min(min_f,      estimate_exp(D, f, f, 400, rng));
        min_invf   = min(min_invf,   estimate_exp(D, f, invf, 400, rng));
        min_fnp    = min(min_fnp,    estimate_exp(D, f, fnp, 400, rng));
        min_invfnp = min(min_invfnp, estimate_exp(D, f, invfnp, 400, rng));
    }
    cout << "\n500 random skewed-weight oriented graphs (n=6..10):" << endl;
    cout << "  min E[unif]:    " << min_unif << endl;
    cout << "  min E[f]:       " << min_f << endl;
    cout << "  min E[1/f]:     " << min_invf << endl;
    cout << "  min E[f(N+)]:   " << min_fnp << endl;
    cout << "  min E[1/f(N+)]: " << min_invfnp << endl;

    return 0;
}
