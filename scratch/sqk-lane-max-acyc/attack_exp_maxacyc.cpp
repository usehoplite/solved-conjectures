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
        if (P == all) {
            return weight_of(closed_out(D, dag_kernel(D, S)), f);
        }
        int key = (P << n) | S;
        if (dp[key] >= -0.5) return dp[key];
        uint32_t rem = all ^ P;
        double sum_f = 0.0;
        int cnt = 0;
        uint32_t tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            sum_f += f[v];
            cnt++;
        }
        double ans = 0.0;
        tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            double prob = (sum_f > 1e-12) ? (f[v] / sum_f) : (1.0 / cnt);
            if (prob <= 0.0) continue;
            uint32_t S2 = is_acyclic(D, S | (1u << v)) ? (S | (1u << v)) : S;
            ans += prob * solve(P | (1u << v), S2);
        }
        return dp[key] = ans;
    };
    return solve(0, 0);
}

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
    uint32_t S = 0;
    for (int v : pi) if (is_acyclic(D, S | (1u << v))) S |= (1u << v);
    return weight_of(closed_out(D, dag_kernel(D, S)), f);
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(999);

    for (int kind = 0; kind < 3; ++kind) {
        for (int n : {5, 6, 7, 8}) {
            double global_min = 1.0;
            Digraph bestD(n);
            vector<double> bestF(n, 1.0/n);
            int restarts = (n <= 6 ? 12 : (n == 7 ? 8 : 4));
            int steps = (n <= 6 ? 800 : (n == 7 ? 400 : 120));
            for (int rs = 0; rs < restarts; ++rs) {
                Digraph D(n);
                if (kind == 0) {
                    for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v)
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                } else if (kind == 1) {
                    for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) {
                        int r = rng() % 3;
                        if (r == 0) D.add_arc(u, v); else if (r == 1) D.add_arc(v, u);
                    }
                } else {
                    for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v)
                        if (u != v && (rng() & 1)) D.add_arc(u, v);
                }
                vector<double> f(n);
                double s = 0;
                for (int v = 0; v < n; ++v) { f[v] = (double)(rng() % 100 + 1); s += f[v]; }
                for (double& x : f) x /= s;

                double cur = exact_exp_maxacyc(D, f);
                if (cur < global_min) { global_min = cur; bestD = D; bestF = f; }

                for (int st = 0; st < steps; ++st) {
                    Digraph D2 = D;
                    vector<double> f2 = f;
                    if (rng() % 3 == 0) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        if (kind == 0) {
                            if (D2.has_arc(u, v)) { D2.out[u] &= ~(1u<<v); D2.in[v] &= ~(1u<<u); D2.add_arc(v, u); }
                            else { D2.out[v] &= ~(1u<<u); D2.in[u] &= ~(1u<<v); D2.add_arc(u, v); }
                        } else if (kind == 1) {
                            int r = rng() % 3;
                            D2.out[u] &= ~(1u<<v); D2.in[v] &= ~(1u<<u);
                            D2.out[v] &= ~(1u<<u); D2.in[u] &= ~(1u<<v);
                            if (r == 0) D2.add_arc(u, v); else if (r == 1) D2.add_arc(v, u);
                        } else {
                            if (D2.has_arc(u, v)) { D2.out[u] &= ~(1u<<v); D2.in[v] &= ~(1u<<u); }
                            else D2.add_arc(u, v);
                        }
                    } else {
                        int v = rng() % n;
                        int m = rng() % 4;
                        if (m == 0) f2[v] = 0.0;
                        else if (m == 1) f2[v] *= 2.0;
                        else if (m == 2) f2[v] *= 0.5;
                        else f2[v] = (double)(rng() % 100 + 1) / 100.0;
                        double s2 = 0; for (double x : f2) s2 += x;
                        if (s2 < 1e-9) continue;
                        for (double& x : f2) x /= s2;
                    }
                    double nxt = exact_exp_maxacyc(D2, f2);
                    double temp = 0.03 * (1.0 - (double)st / steps) + 1e-4;
                    if (nxt < cur || ((double)(rng()%10000)/10000.0) < exp((cur - nxt)/temp)) {
                        D = D2; f = f2; cur = nxt;
                        if (cur < global_min) { global_min = cur; bestD = D; bestF = f; }
                    }
                }
            }
            const char* kname = (kind == 0 ? "Tourn" : (kind == 1 ? "Orien" : "Gener"));
            cout << "ExpHighF-SA " << kname << " n=" << n << ": min E=" << global_min;
            if (global_min < 0.5 - 1e-6) cout << "  <--- REFUTED!";
            cout << "\n";
            if (global_min < 0.5 - 1e-6) {
                cout << "  Edges: ";
                for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v)
                    if (bestD.has_arc(u, v)) cout << u << "->" << v << " ";
                cout << "\n  f: ";
                for (double x : bestF) cout << x << " ";
                cout << "\n";
            }
        }
    }

    for (int kind = 0; kind < 2; ++kind) {
        double gmin = 1.0;
        for (int t = 0; t < 2000; ++t) {
            int n = 7 + (t % 3);
            Digraph D(n);
            if (kind == 0) {
                for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v)
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
            } else {
                double p = 0.3 + 0.6 * ((double)(rng()%1000)/1000.0);
                for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) {
                    double r = (double)(rng()%10000)/10000.0;
                    if (r < p/2) D.add_arc(u, v); else if (r < p) D.add_arc(v, u);
                }
            }
            vector<double> f(n, 0.0);
            double s = 0;
            for (int v = 0; v < n; ++v) { f[v] = (rng() % 3 == 0) ? 0.0 : (double)(rng()%20 + 1); s += f[v]; }
            if (s < 1e-9) { f[0] = 1.0; s = 1.0; }
            for (double& x : f) x /= s;
            double v = alg_source_locked(D, f);
            if (v < gmin) gmin = v;
        }
        cout << "SrcLock random " << (kind == 0 ? "Tourn" : "Orien") << " n=7..9 (2000): min=" << gmin << "\n";
    }
    return 0;
}
