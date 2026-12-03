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

// EXACT computation of E_{Exp(f)}[f(N^+[Q(pi)])] via recursion with memoization on (rem_mask)!
// WAIT A SECOND!
// Does Q(pi) depend ONLY on rem_mask?
// YES!! Look at the recursive definition of Q(pi):
//   Given remaining set R:
//   Pick v in R with probability f(v) / f(R).
//   Recursively get Q' = Q(R \ N^+[v]).
//   Return Q' if v in N^+(Q'), else Q' U {v}!
// Wait: the distribution of Q(R) depends ONLY on R (it's a distribution over QKs of D[R])!
// For n <= 10, we can compute the EXACT expected value E[f(N^+[Q(R)])] by propagating distributions or Monte Carlo,
// and for n <= 7 we can compute the EXACT distribution of Q(R) over all QKs of D[R]!

map<uint32_t, double> exact_dist_rec(const Digraph& D, const vector<double>& f, uint32_t R,
                                     unordered_map<uint32_t, map<uint32_t, double>>& memo) {
    if (R == 0) return {{0u, 1.0}};
    auto it = memo.find(R);
    if (it != memo.end()) return it->second;
    double sum_f = 0.0;
    uint32_t tmp = R;
    while (tmp) { sum_f += f[__builtin_ctz(tmp)]; tmp &= tmp - 1; }
    map<uint32_t, double> dist;
    if (sum_f < 1e-15) {
        // Uniform fallback for zero-weight vertices
        int cnt = __builtin_popcount(R);
        tmp = R;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            uint32_t nextR = R & ~((1u << v) | D.out[v]);
            auto sub = exact_dist_rec(D, f, nextR, memo);
            for (auto& [qh, prob] : sub) {
                uint32_t q = (D.out_nb(qh) & (1u << v)) ? qh : (qh | (1u << v));
                dist[q] += prob / cnt;
            }
        }
    } else {
        tmp = R;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (f[v] <= 1e-15) continue;
            double pv = f[v] / sum_f;
            uint32_t nextR = R & ~((1u << v) | D.out[v]);
            auto sub = exact_dist_rec(D, f, nextR, memo);
            for (auto& [qh, prob] : sub) {
                uint32_t q = (D.out_nb(qh) & (1u << v)) ? qh : (qh | (1u << v));
                dist[q] += pv * prob;
            }
        }
    }
    return memo[R] = dist;
}

double exact_Ef(const Digraph& D, const vector<double>& f) {
    unordered_map<uint32_t, map<uint32_t, double>> memo;
    auto dist = exact_dist_rec(D, f, (1u << D.n) - 1, memo);
    double ans = 0.0;
    for (auto& [Q, prob] : dist) {
        uint32_t cov = Q | D.out_nb(Q);
        double s = 0.0;
        while (cov) { s += f[__builtin_ctz(cov)]; cov &= cov - 1; }
        ans += prob * s;
    }
    return ans;
}

double qlqk_rhs(const vector<double>& f) {
    double s2 = 0.0;
    for (double x : f) s2 += x * x;
    return 0.5 + 0.5 * s2;
}

// Optimize f on a fixed digraph D via coordinate/simplex search to minimize exact_Ef(D, f)
pair<double, vector<double>> minimize_Ef(const Digraph& D, mt19937& rng, int restarts = 10) {
    int n = D.n;
    double best_val = 1e9;
    vector<double> best_f(n, 1.0 / n);

    for (int r = 0; r < restarts; r++) {
        vector<double> f(n);
        if (r == 0) fill(f.begin(), f.end(), 1.0 / n);
        else {
            double s = 0;
            normal_distribution<double> N(0, 1.5);
            for (int i = 0; i < n; i++) { f[i] = exp(N(rng)); s += f[i]; }
            for (int i = 0; i < n; i++) f[i] /= s;
        }
        double cur = exact_Ef(D, f);
        double step = 0.25;
        for (int it = 0; it < 60; it++) {
            bool improved = false;
            for (int i = 0; i < n; i++) {
                for (int dir : {-1, 1}) {
                    vector<double> nf = f;
                    nf[i] = max(1e-6, nf[i] + dir * step);
                    double s = 0; for (double x : nf) s += x;
                    for (double& x : nf) x /= s;
                    double val = exact_Ef(D, nf);
                    if (val < cur - 1e-9) {
                        cur = val; f = nf; improved = true;
                    }
                }
            }
            if (!improved) step *= 0.5;
            if (step < 1e-4) break;
        }
        if (cur < best_val) { best_val = cur; best_f = f; }
    }
    return {best_val, best_f};
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(12345);

    // 1. Test specific small digraphs with weight optimization!
    // C3, C4, C5, T4, T5, Paley_7, plus random digraphs n=4..8
    auto make_circ = [](int n, vector<int> S) {
        Digraph D(n);
        for (int i = 0; i < n; i++) for (int s : S) D.add_arc(i, (i + s) % n);
        return D;
    };

    vector<pair<string, Digraph>> named = {
        {"C3", make_circ(3, {1})},
        {"C5", make_circ(5, {1})},
        {"CyclicT_5", make_circ(5, {1, 2})},
        {"Paley_7", make_circ(7, {1, 2, 4})},
    };
    for (auto& [name, D] : named) {
        auto [val, f] = minimize_Ef(D, rng, 15);
        cout << setw(12) << name << " min E_f=" << val << "  (QLQK rhs=" << qlqk_rhs(f) << ") f=[";
        for (int i = 0; i < D.n; i++) cout << (i ? "," : "") << setprecision(3) << f[i];
        cout << setprecision(6) << "]" << endl;
    }

    // 2. Exhaustive search over ALL non-isomorphic-ish / all 4-vertex digraphs (n=4, 12 arcs -> 4096) with random weights!
    cout << "\n=== Testing all 4096 digraphs on n=4 (with 5 skewed weights each) ===" << endl;
    double min4 = 1.0, min4_gap = 1.0;
    uint32_t worst_mask4 = 0;
    vector<double> worst_f4;
    vector<pair<int,int>> arcs4;
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (i != j) arcs4.push_back({i, j});
    for (uint32_t mask = 0; mask < (1u << 12); mask++) {
        Digraph D(4);
        for (int e = 0; e < 12; e++) if ((mask >> e) & 1) D.add_arc(arcs4[e].first, arcs4[e].second);
        for (int t = 0; t < 5; t++) {
            vector<double> f(4);
            double s = 0;
            for (int i = 0; i < 4; i++) { f[i] = exp(normal_distribution<double>(0, 2.0)(rng)); s += f[i]; }
            for (int i = 0; i < 4; i++) f[i] /= s;
            double v = exact_Ef(D, f);
            double g = v - qlqk_rhs(f);
            if (v < min4) { min4 = v; worst_mask4 = mask; worst_f4 = f; }
            if (g < min4_gap) min4_gap = g;
        }
    }
    cout << "n=4 all 4096: min E_f=" << min4 << "  min(E_f - QLQK_rhs)=" << min4_gap << endl;

    // 3. Adversarial search on n=5, 6, 7, 8 (both oriented and general digraphs with 2-cycles!)
    cout << "\n=== Adversarial weight optimization on random digraphs n=5..8 ===" << endl;
    for (int n = 5; n <= 8; n++) {
        double best_v = 1.0, best_gap = 1.0;
        Digraph best_D(n);
        vector<double> best_f(n);
        int trials = (n <= 6) ? 150 : 60;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            double p = 0.25 + 0.65 * (t % 8) / 8.0;
            bool allow_2cyc = (t % 3 == 0);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if (allow_2cyc) {
                        if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(i, j);
                        if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(j, i);
                    } else {
                        if (uniform_real_distribution<double>(0,1)(rng) < p) {
                            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                    }
                }
            auto [val, f] = minimize_Ef(D, rng, 4);
            double gap = val - qlqk_rhs(f);
            if (val < best_v) { best_v = val; best_D = D; best_f = f; }
            if (gap < best_gap) best_gap = gap;
        }
        cout << "n=" << n << ": min E_f=" << best_v << "  min(E_f - QLQK_rhs)=" << best_gap << endl;
        if (best_v < 0.55) {
            cout << "  Worst D arcs: ";
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if ((best_D.out[i] >> j) & 1) cout << i << "->" << j << " ";
            cout << "\n  Worst f: ";
            for (double x : best_f) cout << x << " ";
            cout << endl;
        }
    }

    return 0;
}
