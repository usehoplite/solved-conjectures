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
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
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
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((D.in[v] & rem) == 0) sources |= (1u << v);
        }
        K |= sources;
        uint32_t dom = sources;
        tmp = sources;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; dom |= D.out[v]; }
        rem &= ~dom;
    }
    return K;
}

uint32_t closed_out(const Digraph& D, uint32_t K) {
    uint32_t res = K, tmp = K;
    while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; res |= D.out[v]; }
    return res;
}

double weight_of(uint32_t mask, const vector<double>& f) {
    double s = 0;
    while (mask) { int v = __builtin_ctz(mask); mask &= mask - 1; s += f[v]; }
    return s;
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
    mt19937 rng(424242);

    // Attack SrcLock on Tournaments and Oriented graphs (n=7,8,9,10)
    for (int kind = 0; kind < 2; ++kind) {
        for (int n : {7, 8, 9, 10}) {
            double gmin = 1.0;
            Digraph bestD(n);
            vector<double> bestF(n, 1.0/n);
            for (int rs = 0; rs < 15; ++rs) {
                Digraph D(n);
                if (kind == 0) {
                    for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v)
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                } else {
                    for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) {
                        int r = rng() % 3;
                        if (r == 0) D.add_arc(u, v); else if (r == 1) D.add_arc(v, u);
                    }
                }
                vector<double> f(n); double s = 0;
                for (int v = 0; v < n; ++v) { f[v] = (double)(rng()%100+1); s += f[v]; }
                for (double& x : f) x /= s;
                double cur = alg_source_locked(D, f);
                if (cur < gmin) { gmin = cur; bestD = D; bestF = f; }
                for (int st = 0; st < 2000; ++st) {
                    Digraph D2 = D; vector<double> f2 = f;
                    if (rng() % 2 == 0) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        if (kind == 0) {
                            if (D2.has_arc(u, v)) { D2.out[u] &= ~(1u<<v); D2.in[v] &= ~(1u<<u); D2.add_arc(v, u); }
                            else { D2.out[v] &= ~(1u<<u); D2.in[u] &= ~(1u<<v); D2.add_arc(u, v); }
                        } else {
                            int r = rng() % 3;
                            D2.out[u] &= ~(1u<<v); D2.in[v] &= ~(1u<<u);
                            D2.out[v] &= ~(1u<<u); D2.in[u] &= ~(1u<<v);
                            if (r == 0) D2.add_arc(u, v); else if (r == 1) D2.add_arc(v, u);
                        }
                    } else {
                        int v = rng() % n;
                        int m = rng() % 4;
                        if (m == 0) f2[v] = 0.0;
                        else if (m == 1) f2[v] *= 2.0;
                        else if (m == 2) f2[v] *= 0.5;
                        else f2[v] = (double)(rng()%100+1)/100.0;
                        double s2 = 0; for (double x : f2) s2 += x;
                        if (s2 < 1e-9) continue;
                        for (double& x : f2) x /= s2;
                    }
                    double nxt = alg_source_locked(D2, f2);
                    double temp = 0.05 * (1.0 - (double)st / 2000.0) + 1e-4;
                    if (nxt < cur || ((double)(rng()%10000)/10000.0) < exp((cur - nxt)/temp)) {
                        D = D2; f = f2; cur = nxt;
                        if (cur < gmin) { gmin = cur; bestD = D; bestF = f; }
                    }
                }
            }
            cout << "SrcLock-SA " << (kind == 0 ? "Tourn" : "Orien") << " n=" << n << ": min=" << gmin;
            if (gmin < 0.5 - 1e-6) cout << "  <--- REFUTED!";
            cout << "\n";
        }
    }
    return 0;
}
