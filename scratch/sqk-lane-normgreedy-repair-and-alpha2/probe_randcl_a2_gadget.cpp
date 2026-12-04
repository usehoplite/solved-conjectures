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
    // Construct tournament gadget:
    // Vertex 0 (hub, weight a) beats S = {1..k} (a transitive tournament or regular tournament, weight 1 each)
    // Vertex k+1 (killer, weight 0) beats 0, and S beats k+1!
    // Wait: if S beats k+1 and 0 beats S and k+1 beats 0:
    // When 0 is picked, D - N^+[0] = {k+1}, Q' = {k+1}, k+1->0 => Q = {k+1}, which covers ONLY {k+1, 0} (misses all of S)!
    for (int k : {3, 5, 7, 9}) {
        int n = k + 2;
        Digraph D(n);
        // S = {1..k}: make S a regular tournament (i -> (i+d) for d=1..(k-1)/2)
        for (int i = 0; i < k; i++)
            for (int d = 1; d <= (k - 1) / 2; d++)
                D.set_arc(1 + i, 1 + (i + d) % k, true);
        // 0 beats S
        for (int i = 1; i <= k; i++) D.set_arc(0, i, true);
        // S beats k+1
        for (int i = 1; i <= k; i++) D.set_arc(i, k + 1, true);
        // k+1 beats 0
        D.set_arc(k + 1, 0, true);
        double best = 1e9;
        double besta = 0;
        for (double a : {0.5, 1.0, 2.0, 3.0, 5.0, 10.0, 20.0}) {
            vector<double> w(n, 1.0);
            w[0] = a; w[k + 1] = 0.0;
            double val = eval_randcl(D, w);
            if (val < best) { best = val; besta = a; }
        }
        cout << "Tournament gadget n=" << n << " (k=" << k << "): best_a=" << besta << " RandCL=" << fixed << setprecision(6) << best << "\n";
    }
    return 0;
}
