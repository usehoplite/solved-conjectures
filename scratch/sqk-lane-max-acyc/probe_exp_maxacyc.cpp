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

double exact_exp_maxacyc(const Digraph& D, const vector<double>& f) {
    int n = D.n;
    vector<double> dp(1 << (2 * n), -1.0);
    uint32_t all = (1u << n) - 1;
    function<double(uint32_t, uint32_t)> solve = [&](uint32_t P, uint32_t S) -> double {
        if (P == all) return weight_of(closed_out(D, dag_kernel(D, S)), f);
        int key = (P << n) | S;
        if (dp[key] >= -0.5) return dp[key];
        uint32_t rem = all ^ P;
        double sum_f = 0.0;
        int cnt = 0;
        uint32_t tmp = rem;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; sum_f += f[v]; cnt++; }
        double ans = 0.0;
        tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            double prob = (sum_f > 1e-12) ? (f[v] / sum_f) : (1.0 / cnt);
            if (prob <= 0.0) continue;
            uint32_t S2 = is_acyclic(D, S | (1u << v)) ? (S | (1u << v)) : S;
            ans += prob * solve(P | (1u << v), S2);
        }
        return dp[key] = ans;
    };
    return solve(0, 0);
}

double mc_exp_maxacyc(const Digraph& D, const vector<double>& f, int trials, mt19937& rng) {
    int n = D.n;
    double sum = 0.0;
    uniform_real_distribution<double> U(1e-12, 1.0);
    vector<pair<double,int>> keys(n);
    for (int t = 0; t < trials; ++t) {
        for (int v = 0; v < n; ++v) {
            double key = (f[v] > 1e-12) ? (-log(U(rng)) / f[v]) : (1e9 + U(rng));
            keys[v] = {key, v};
        }
        sort(keys.begin(), keys.end());
        uint32_t S = 0;
        for (int i = 0; i < n; ++i) {
            int v = keys[i].second;
            if (is_acyclic(D, S | (1u << v))) S |= (1u << v);
        }
        sum += weight_of(closed_out(D, dag_kernel(D, S)), f);
    }
    return sum / trials;
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(20261203);

    // 1. Reproduce and print General n=5,6,7 minima (and try to push below 0.5!)
    for (int n : {4, 5, 6, 7}) {
        double gmin = 1.0;
        Digraph bestD(n);
        vector<double> bestF(n, 1.0/n);
        int restarts = (n <= 6 ? 25 : 15);
        int steps = (n <= 6 ? 1200 : 500);
        for (int rs = 0; rs < restarts; ++rs) {
            Digraph D(n);
            for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v)
                if (u != v && (rng() % 3 == 0)) D.add_arc(u, v);
            vector<double> f(n);
            double s = 0;
            for (int v = 0; v < n; ++v) { f[v] = (double)(rng() % 100 + 1); s += f[v]; }
            for (double& x : f) x /= s;
            double cur = exact_exp_maxacyc(D, f);
            if (cur < gmin) { gmin = cur; bestD = D; bestF = f; }
            for (int st = 0; st < steps; ++st) {
                Digraph D2 = D; vector<double> f2 = f;
                if (rng() % 3 == 0) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (D2.has_arc(u, v)) { D2.out[u] &= ~(1u<<v); D2.in[v] &= ~(1u<<u); }
                    else D2.add_arc(u, v);
                } else {
                    int v = rng() % n;
                    int m = rng() % 5;
                    if (m == 0) f2[v] = 0.0;
                    else if (m == 1) f2[v] *= 3.0;
                    else if (m == 2) f2[v] *= 0.3;
                    else if (m == 3) f2[v] = 1e-4;
                    else f2[v] = (double)(rng() % 100 + 1) / 100.0;
                    double s2 = 0; for (double x : f2) s2 += x;
                    if (s2 < 1e-9) continue;
                    for (double& x : f2) x /= s2;
                }
                double nxt = exact_exp_maxacyc(D2, f2);
                double temp = 0.03 * (1.0 - (double)st / steps) + 1e-5;
                if (nxt < cur || ((double)(rng()%10000)/10000.0) < exp((cur - nxt)/temp)) {
                    D = D2; f = f2; cur = nxt;
                    if (cur < gmin) { gmin = cur; bestD = D; bestF = f; }
                }
            }
        }
        cout << "General n=" << n << ": min E=" << gmin << "\n";
        cout << "  Edges: ";
        for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v)
            if (bestD.has_arc(u, v)) cout << u << "->" << v << " ";
        cout << "\n  f: ";
        for (double x : bestF) cout << x << " ";
        cout << "\n";
    }

    // 2. Test ExpHighF on Paley_7, Paley_11, and random tournaments n=10..15 with adversarial sparse f
    for (int p : {7, 11}) {
        Digraph P(p);
        vector<bool> qr(p, false);
        for (int x = 1; x < p; ++x) qr[(x*x)%p] = true;
        for (int u = 0; u < p; ++u) for (int v = 0; v < p; ++v)
            if (u != v && qr[(v - u + p) % p]) P.add_arc(u, v);
        vector<double> f(p, 1.0/p);
        cout << "Paley_" << p << " uniform f: E(ExpHighF) = " << mc_exp_maxacyc(P, f, 2000, rng) << "\n";
    }

    // 3. Test ExpHighF on oriented graphs n=5,6,7 with deeper SA
    for (int n : {5, 6, 7}) {
        double gmin = 1.0;
        Digraph bestD(n);
        vector<double> bestF(n, 1.0/n);
        for (int rs = 0; rs < 15; ++rs) {
            Digraph D(n);
            for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) {
                int r = rng() % 3;
                if (r == 0) D.add_arc(u, v); else if (r == 1) D.add_arc(v, u);
            }
            vector<double> f(n); double s = 0;
            for (int v = 0; v < n; ++v) { f[v] = (double)(rng()%100+1); s += f[v]; }
            for (double& x : f) x /= s;
            double cur = exact_exp_maxacyc(D, f);
            if (cur < gmin) { gmin = cur; bestD = D; bestF = f; }
            for (int st = 0; st < 800; ++st) {
                Digraph D2 = D; vector<double> f2 = f;
                if (rng() % 3 == 0) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int r = rng() % 3;
                    D2.out[u] &= ~(1u<<v); D2.in[v] &= ~(1u<<u);
                    D2.out[v] &= ~(1u<<u); D2.in[u] &= ~(1u<<v);
                    if (r == 0) D2.add_arc(u, v); else if (r == 1) D2.add_arc(v, u);
                } else {
                    int v = rng() % n;
                    int m = rng() % 5;
                    if (m == 0) f2[v] = 0.0;
                    else if (m == 1) f2[v] *= 3.0;
                    else if (m == 2) f2[v] *= 0.3;
                    else if (m == 3) f2[v] = 1e-4;
                    else f2[v] = (double)(rng() % 100 + 1) / 100.0;
                    double s2 = 0; for (double x : f2) s2 += x;
                    if (s2 < 1e-9) continue;
                    for (double& x : f2) x /= s2;
                }
                double nxt = exact_exp_maxacyc(D2, f2);
                double temp = 0.03 * (1.0 - (double)st / 800.0) + 1e-5;
                if (nxt < cur || ((double)(rng()%10000)/10000.0) < exp((cur - nxt)/temp)) {
                    D = D2; f = f2; cur = nxt;
                    if (cur < gmin) { gmin = cur; bestD = D; bestF = f; }
                }
            }
        }
        cout << "Oriented n=" << n << ": min E=" << gmin << "\n";
    }
    return 0;
}
