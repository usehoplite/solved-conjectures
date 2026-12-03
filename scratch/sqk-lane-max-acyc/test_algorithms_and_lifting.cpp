#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t sources = 0, tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((D.in[v] & rem) == 0) sources |= (1u << v);
        }
        if (!sources) return false;
        rem &= ~sources;
    }
    return true;
}

uint32_t dag_kernel(const Digraph& D, uint32_t S) {
    uint32_t rem = S, K = 0;
    while (rem) {
        uint32_t sources = 0, tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((D.in[v] & rem) == 0) sources |= (1u << v);
        }
        K |= sources;
        uint32_t dom = sources;
        tmp = sources;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            dom |= D.out[v];
        }
        rem &= ~dom;
    }
    return K;
}

uint32_t closed_out(const Digraph& D, uint32_t K) {
    uint32_t res = K, tmp = K;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        res |= D.out[v];
    }
    return res;
}

double weight_of(uint32_t mask, const vector<double>& f) {
    double s = 0;
    while (mask) {
        int v = __builtin_ctz(mask);
        mask &= mask - 1;
        s += f[v];
    }
    return s;
}

// Greedy maximal acyclic set from an ordering pi of vertices
uint32_t greedy_max_acyc(const Digraph& D, const vector<int>& pi) {
    uint32_t S = 0;
    for (int v : pi) {
        if (is_acyclic(D, S | (1u << v))) S |= (1u << v);
    }
    return S;
}

// Alg 1: decreasing f(N^+[v])
double alg_dec_score(const Digraph& D, const vector<double>& f) {
    vector<int> pi(D.n); iota(pi.begin(), pi.end(), 0);
    vector<double> sc(D.n);
    for (int v = 0; v < D.n; ++v) sc[v] = weight_of(D.out[v] | (1u << v), f);
    sort(pi.begin(), pi.end(), [&](int a, int b) { return sc[a] > sc[b]; });
    uint32_t S = greedy_max_acyc(D, pi);
    return weight_of(closed_out(D, dag_kernel(D, S)), f);
}

// Alg 2: increasing f(N^+[v]) (sink-first!)
double alg_inc_score(const Digraph& D, const vector<double>& f) {
    vector<int> pi(D.n); iota(pi.begin(), pi.end(), 0);
    vector<double> sc(D.n);
    for (int v = 0; v < D.n; ++v) sc[v] = weight_of(D.out[v] | (1u << v), f);
    sort(pi.begin(), pi.end(), [&](int a, int b) { return sc[a] < sc[b]; });
    uint32_t S = greedy_max_acyc(D, pi);
    return weight_of(closed_out(D, dag_kernel(D, S)), f);
}

// Alg 3: Source-locked greedy: pick v1 max f(N^+[v]), add V \ N^-(v1) first (in dec score), then N^-(v1)
double alg_source_locked(const Digraph& D, const vector<double>& f) {
    vector<double> sc(D.n);
    for (int v = 0; v < D.n; ++v) sc[v] = weight_of(D.out[v] | (1u << v), f);
    int v1 = max_element(sc.begin(), sc.end()) - sc.begin();
    vector<int> pi;
    pi.push_back(v1);
    vector<int> rest1, rest2;
    for (int v = 0; v < D.n; ++v) if (v != v1) {
        if ((D.in[v1] >> v) & 1u) rest2.push_back(v);
        else rest1.push_back(v);
    }
    sort(rest1.begin(), rest1.end(), [&](int a, int b) { return sc[a] > sc[b]; });
    sort(rest2.begin(), rest2.end(), [&](int a, int b) { return sc[a] > sc[b]; });
    for (int v : rest1) pi.push_back(v);
    for (int v : rest2) pi.push_back(v);
    uint32_t S = greedy_max_acyc(D, pi);
    return weight_of(closed_out(D, dag_kernel(D, S)), f);
}

// Alg 4: Adaptive greedy maximizing f(N^+[K(S U {v})]) at each step
double alg_adaptive_greedy(const Digraph& D, const vector<double>& f) {
    uint32_t S = 0;
    while (true) {
        int best_v = -1;
        double best_val = -1.0;
        for (int v = 0; v < D.n; ++v) {
            if ((S >> v) & 1u) continue;
            if (!is_acyclic(D, S | (1u << v))) continue;
            double val = weight_of(closed_out(D, dag_kernel(D, S | (1u << v))), f);
            if (val > best_val) { best_val = val; best_v = v; }
        }
        if (best_v == -1) break;
        S |= (1u << best_v);
    }
    return weight_of(closed_out(D, dag_kernel(D, S)), f);
}

// Alg 5: Uniform random permutation expectation (Monte Carlo 200 samples)
double alg_unif_random_perm(const Digraph& D, const vector<double>& f, mt19937& rng) {
    vector<int> pi(D.n); iota(pi.begin(), pi.end(), 0);
    double sum = 0;
    int trials = 200;
    for (int t = 0; t < trials; ++t) {
        shuffle(pi.begin(), pi.end(), rng);
        uint32_t S = greedy_max_acyc(D, pi);
        sum += weight_of(closed_out(D, dag_kernel(D, S)), f);
    }
    return sum / trials;
}

// Alg 6: Reverse-Exp(f) / Sink-first f-weighted random permutation (sort by -Exp(f(v)), i.e. low f first, high f last? No, test BOTH!)
// Wait: in a tournament, if you put vertex v at the END of pi, it can ONLY enter S if it doesn't make a cycle.
// If you put vertex v at the START of pi, it ALWAYS enters S, and later vertices u -> v can take over as source!
// Test: f-weighted first (Exp(f) clock) vs reverse f-weighted (high f last).
double alg_weighted_perm(const Digraph& D, const vector<double>& f, bool high_f_first, mt19937& rng) {
    int trials = 200;
    double sum = 0;
    uniform_real_distribution<double> U(1e-9, 1.0);
    for (int t = 0; t < trials; ++t) {
        vector<pair<double,int>> keys(D.n);
        for (int v = 0; v < D.n; ++v) {
            double w = max(f[v], 1e-9);
            double key = -log(U(rng)) / w; // Exp(w): smaller for larger w
            keys[v] = {high_f_first ? key : -key, v};
        }
        sort(keys.begin(), keys.end());
        vector<int> pi(D.n);
        for (int i = 0; i < D.n; ++i) pi[i] = keys[i].second;
        uint32_t S = greedy_max_acyc(D, pi);
        sum += weight_of(closed_out(D, dag_kernel(D, S)), f);
    }
    return sum / trials;
}

// Alg 7: Tournament-style "High-score first" (greedy on H = {v : f(N^+[v]) >= 1/2} first, then L)
// Actually Alg 1 already does H before L!

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(2026);

    for (int kind = 0; kind < 3; ++kind) { // 0=tourn, 1=oriented, 2=general
        double min_a[7];
        fill(min_a, min_a + 7, 1.0);
        int fail_a[7] = {0};
        int total = 600;
        for (int t = 0; t < total; ++t) {
            int n = 7 + (t % 4); // n = 7..10
            Digraph D(n);
            if (kind == 0) {
                for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v)
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
            } else if (kind == 1) {
                double p = 0.25 + 0.6 * ((double)(rng()%1000)/1000.0);
                for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) {
                    double r = (double)(rng()%10000)/10000.0;
                    if (r < p/2) D.add_arc(u, v); else if (r < p) D.add_arc(v, u);
                }
            } else {
                double p = 0.25 + 0.6 * ((double)(rng()%1000)/1000.0);
                for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (u != v) {
                    if ((double)(rng()%10000)/10000.0 < p) D.add_arc(u, v);
                }
            }
            // Random Dirichlet/sparse weight f
            vector<double> f(n, 0.0);
            double s = 0;
            int mode_f = t % 3;
            for (int v = 0; v < n; ++v) {
                if (mode_f == 0) f[v] = 1.0; // uniform
                else if (mode_f == 1) f[v] = -log((double)(rng()%10000 + 1)/10001.0); // Dirichlet
                else f[v] = (rng() % 2 == 0) ? 0.0 : (double)(rng() % 10 + 1); // sparse
                s += f[v];
            }
            if (s < 1e-9) { f[0] = 1.0; s = 1.0; }
            for (double& x : f) x /= s;

            double vals[7];
            vals[0] = alg_dec_score(D, f);
            vals[1] = alg_inc_score(D, f);
            vals[2] = alg_source_locked(D, f);
            vals[3] = alg_adaptive_greedy(D, f);
            vals[4] = alg_unif_random_perm(D, f, rng);
            vals[5] = alg_weighted_perm(D, f, true, rng);
            vals[6] = alg_weighted_perm(D, f, false, rng);
            for (int i = 0; i < 7; ++i) {
                if (vals[i] < min_a[i]) min_a[i] = vals[i];
                if (vals[i] < 0.5 - 1e-7) fail_a[i]++;
            }
        }
        const char* kname = (kind == 0 ? "Tourn" : (kind == 1 ? "Orien" : "Gener"));
        const char* aname[7] = {"DecScore", "IncScore", "SrcLock ", "AdaptGrd", "UnifPerm", "ExpHighF", "ExpLowF "};
        cout << "=== " << kname << " (n=7..10, " << total << " instances) ===\n";
        for (int i = 0; i < 7; ++i) {
            cout << "  " << aname[i] << ": min=" << min_a[i] << " fails(<0.5)=" << fail_a[i] << "\n";
        }
    }
    return 0;
}
