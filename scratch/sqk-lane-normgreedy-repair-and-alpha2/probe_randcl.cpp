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
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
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

// Exact expectation of RandCL(D, w) with memoization on mask (for n <= 12)
double eval_randcl(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    double W = weight_of(full, w);
    unordered_map<uint64_t, unordered_map<uint64_t, double>> memo;

    function<const unordered_map<uint64_t, double>&(uint64_t)> dist = [&](uint64_t mask) -> const unordered_map<uint64_t, double>& {
        auto it = memo.find(mask);
        if (it != memo.end()) return it->second;
        unordered_map<uint64_t, double> res;
        if (mask == 0) {
            res[0] = 1.0;
            return memo[mask] = std::move(res);
        }
        double Wm = weight_of(mask, w);
        if (Wm <= 1e-15) {
            // pick deterministic vertex (e.g. lowest bit)
            int v = __builtin_ctzll(mask);
            uint64_t rem = mask & ~((1ULL << v) | D.out[v]);
            const auto& sub = dist(rem);
            for (auto& [qp, p] : sub) {
                uint64_t q = (qp & D.in[v]) ? qp : (qp | (1ULL << v));
                res[q] += p;
            }
            return memo[mask] = std::move(res);
        }
        for (uint64_t m = mask; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            if (w[v] <= 0) continue;
            double pv = w[v] / Wm;
            uint64_t rem = mask & ~((1ULL << v) | D.out[v]);
            const auto& sub = dist(rem);
            for (auto& [qp, p] : sub) {
                uint64_t q = (qp & D.in[v]) ? qp : (qp | (1ULL << v));
                res[q] += pv * p;
            }
        }
        return memo[mask] = std::move(res);
    };

    const auto& final_dist = dist(full);
    double exp_cov = 0;
    for (auto& [q, p] : final_dist) {
        exp_cov += p * weight_of(D.nplus_closed(q), w);
    }
    return exp_cov / W;
}

int main() {
    mt19937_64 rng(42);
    // 1. Random test across alpha=1, 2, general
    for (int mode : {1, 2, 3}) {
        double min_val = 1e9;
        int tested = 0, fails = 0;
        Digraph wD; vector<double> wW;
        for (int n = 4; n <= 8; n++) {
            for (int t = 0; t < 500; t++) {
                Digraph D(n);
                double pe = (mode == 1) ? 1.0 : (mode == 2 ? 0.78 : 0.45);
                uniform_real_distribution<double> U(0, 1);
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if (U(rng) < pe) {
                            if (U(rng) < 0.5) D.set_arc(i, j, true);
                            else D.set_arc(j, i, true);
                        }
                if (!D.is_source_free()) continue;
                if (mode == 2 && D.has_indep3()) continue;
                for (int wt = 0; wt < 3; wt++) {
                    vector<double> w(n);
                    for (int i = 0; i < n; i++)
                        w[i] = (wt == 0) ? 1.0 : ((rng() % 3 == 0) ? 0.0 : pow(10.0, (int)(rng() % 4)));
                    double W = 0; for (double x : w) W += x;
                    if (W == 0) continue;
                    double val = eval_randcl(D, w);
                    tested++;
                    if (val < 0.5 - 1e-12) fails++;
                    if (val < min_val) { min_val = val; wD = D; wW = w; }
                }
            }
        }
        cout << "RandCL mode=" << mode << " (1=tourn,2=a<=2,3=gen): tested=" << tested
             << " fails<0.5=" << fails << " min_val=" << fixed << setprecision(6) << min_val << "\n";
        if (min_val < 0.5) {
            cout << "  WITNESS (n=" << wD.n << ", sc=" << wD.is_sc() << "): w=";
            for (double x : wW) cout << (long long)x << " ";
            cout << "\n  arcs:";
            for (int i = 0; i < wD.n; i++) for (int j = 0; j < wD.n; j++) if (wD.has_arc(i, j)) cout << " " << i << "->" << j;
            cout << "\n";
        }
    }
    return 0;
}
