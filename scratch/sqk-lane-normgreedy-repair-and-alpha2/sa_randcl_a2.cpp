#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void set_arc(int u, int v, bool on) {
        if (u == v) return;
        if (on) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); }
        else { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    uint64_t nplus_closed(uint64_t S) const {
        uint64_t r = S;
        for (uint64_t m = S; m; m &= m - 1) r |= out[__builtin_ctzll(m)];
        return r;
    }
    bool has_indep3() const {
        uint64_t full = (1ULL << n) - 1;
        vector<uint64_t> M(n);
        for (int i = 0; i < n; i++) M[i] = full ^ (1ULL << i) ^ out[i] ^ in[i];
        for (int i = 0; i < n; i++) {
            uint64_t mi = M[i] & ~((1ULL << (i + 1)) - 1);
            for (uint64_t m = mi; m; m &= m - 1) {
                int j = __builtin_ctzll(m);
                if ((mi & M[j]) & ~((1ULL << (j + 1)) - 1)) return true;
            }
        }
        return false;
    }
    bool is_sc() const {
        uint64_t full = (1ULL << n) - 1;
        for (int s = 0; s < n; s++) {
            uint64_t vis = 1ULL << s, q = 1ULL << s;
            while (q) {
                int u = __builtin_ctzll(q); q &= q - 1;
                uint64_t nxt = out[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != full) return false;
        }
        return true;
    }
};

double weight_of(uint64_t mask, const vector<double>& w) {
    double s = 0;
    for (uint64_t m = mask; m; m &= m - 1) s += w[__builtin_ctzll(m)];
    return s;
}

double eval_randcl(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    double W = weight_of(full, w);
    if (W <= 0) return 1.0;
    unordered_map<uint64_t, unordered_map<uint64_t, double>> memo;
    function<const unordered_map<uint64_t, double>&(uint64_t)> dist = [&](uint64_t mask) -> const unordered_map<uint64_t, double>& {
        auto it = memo.find(mask);
        if (it != memo.end()) return it->second;
        unordered_map<uint64_t, double> res;
        if (mask == 0) { res[0] = 1.0; return memo[mask] = std::move(res); }
        double Wm = weight_of(mask, w);
        if (Wm <= 1e-15) {
            int v = __builtin_ctzll(mask);
            const auto& sub = dist(mask & ~((1ULL << v) | D.out[v]));
            for (auto& [qp, p] : sub) res[(qp & D.in[v]) ? qp : (qp | (1ULL << v))] += p;
            return memo[mask] = std::move(res);
        }
        for (uint64_t m = mask; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            if (w[v] <= 0) continue;
            double pv = w[v] / Wm;
            const auto& sub = dist(mask & ~((1ULL << v) | D.out[v]));
            for (auto& [qp, p] : sub) res[(qp & D.in[v]) ? qp : (qp | (1ULL << v))] += pv * p;
        }
        return memo[mask] = std::move(res);
    };
    double exp_cov = 0;
    for (auto& [q, p] : dist(full)) exp_cov += p * weight_of(D.nplus_closed(q), w);
    return exp_cov / W;
}

int main() {
    mt19937_64 rng(98765);
    for (int n : {6, 7, 8, 9}) {
        double best = 1e9;
        Digraph bestD; vector<double> bestW;
        for (int restart = 0; restart < 3; restart++) {
            Digraph D(n);
            uniform_real_distribution<double> U(0, 1);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (U(rng) < 0.5) D.set_arc(i, j, true);
                    else D.set_arc(j, i, true);
            vector<double> w(n, 1.0);
            double cur = eval_randcl(D, w);
            int steps = (n <= 8) ? 20000 : 8000;
            for (int step = 0; step < steps; step++) {
                double temp = 0.05 * pow(0.005, (double)step / steps);
                Digraph D2 = D; vector<double> w2 = w;
                if (rng() % 2 == 0) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int r = rng() % 4;
                    if (r == 0) { D2.set_arc(u, v, true); D2.set_arc(v, u, false); }
                    else if (r == 1) { D2.set_arc(u, v, false); D2.set_arc(v, u, true); }
                    else if (r == 2) { D2.set_arc(u, v, false); D2.set_arc(v, u, false); }
                    else { D2.set_arc(u, v, true); D2.set_arc(v, u, true); }
                    if (D2.has_indep3()) continue;
                } else {
                    int u = rng() % n;
                    int r = rng() % 4;
                    if (r == 0) w2[u] = min(10000.0, w2[u] * 2.0 + 1);
                    else if (r == 1) w2[u] = max(0.0, floor(w2[u] / 2.0));
                    else if (r == 2) w2[u] = 0.0;
                    else w2[u] = 1 + (rng() % 500);
                    double W2 = 0; for (double x : w2) W2 += x;
                    if (W2 <= 0) continue;
                }
                double v2 = eval_randcl(D2, w2);
                if (v2 < cur || U(rng) < exp((cur - v2) / temp)) {
                    D = D2; w = w2; cur = v2;
                    if (v2 < best) { best = v2; bestD = D2; bestW = w2; }
                }
            }
        }
        cout << "SA RandCL alpha<=2 (arb) n=" << n << " best=" << fixed << setprecision(6) << best << " sc=" << bestD.is_sc() << "\n";
        if (best < 0.5) {
            cout << "  BREAK WITNESS (n=" << n << ", val=" << best << "):\n  w=";
            for (double x : bestW) cout << (long long)x << " ";
            cout << "\n  arcs:";
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (bestD.has_arc(i, j)) cout << " " << i << "->" << j;
            cout << "\n";
        }
    }
    return 0;
}
