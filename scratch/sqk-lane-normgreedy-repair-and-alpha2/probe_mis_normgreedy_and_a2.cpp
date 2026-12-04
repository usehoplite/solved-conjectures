#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    uint64_t reach2(uint64_t S) const {
        uint64_t r = S, n1 = 0;
        for (uint64_t m = S; m; m &= m - 1) n1 |= out[__builtin_ctzll(m)];
        r |= n1;
        for (uint64_t m = n1; m; m &= m - 1) r |= out[__builtin_ctzll(m)];
        return r;
    }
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
    int alpha() const {
        int best = 0;
        function<void(int, uint64_t, int)> dfs = [&](int u, uint64_t avail, int cur) {
            if (cur + __builtin_popcountll(avail) <= best) return;
            if (avail == 0) { best = max(best, cur); return; }
            int v = __builtin_ctzll(avail);
            uint64_t rest = avail & ~(1ULL << v);
            dfs(v + 1, rest & ~out[v] & ~in[v], cur + 1);
            dfs(v + 1, rest, cur);
        };
        dfs(0, (1ULL << n) - 1, 0);
        return best;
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

vector<uint64_t> all_qks_sub(const Digraph& D, uint64_t mask) {
    vector<uint64_t> res;
    function<void(uint64_t, uint64_t)> dfs = [&](uint64_t cur, uint64_t avail) {
        if (avail == 0) {
            if ((D.reach2(cur) & mask) == mask) res.push_back(cur);
            return;
        }
        int v = __builtin_ctzll(avail);
        uint64_t rest = avail & ~(1ULL << v);
        dfs(cur | (1ULL << v), rest & ~D.out[v] & ~D.in[v]);
        dfs(cur, rest);
    };
    dfs(0, mask);
    return res;
}

// Repair MIS I into a QK via CL-repair (with maximal completion at each step)
uint64_t cl_repair_mis(const Digraph& D, uint64_t I, const vector<double>& w, bool& cycled) {
    uint64_t full = (1ULL << D.n) - 1;
    uint64_t Q = I;
    unordered_set<uint64_t> seen;
    cycled = false;
    while (true) {
        uint64_t B = full & ~D.reach2(Q);
        if (B == 0) return Q;
        if (seen.count(Q)) { cycled = true; return 0; }
        seen.insert(Q);
        auto qbs = all_qks_sub(D, B);
        uint64_t bestQ = 0; double bestW = -1;
        for (uint64_t qb : qbs) {
            uint64_t cand = qb | (Q & ~D.nplus_closed(qb));
            // extend cand to MIS if possible (adds >=0 weight)
            uint64_t adj = cand;
            for (uint64_t m = cand; m; m &= m - 1) {
                int u = __builtin_ctzll(m);
                adj |= D.out[u] | D.in[u];
            }
            uint64_t rem = full & ~adj;
            while (rem) {
                // pick highest weight vertex in rem
                int bestv = -1; double bw = -1;
                for (uint64_t m = rem; m; m &= m - 1) {
                    int v = __builtin_ctzll(m);
                    if (w[v] > bw) { bw = w[v]; bestv = v; }
                }
                cand |= (1ULL << bestv);
                rem &= ~(1ULL << bestv) & ~D.out[bestv] & ~D.in[bestv];
            }
            double val = weight_of(D.nplus_closed(cand), w);
            if (val > bestW) { bestW = val; bestQ = cand; }
        }
        Q = bestQ;
    }
}

int main() {
    mt19937_64 rng(777);
    for (int target_alpha : {2, 3, 99}) {
        double min_val = 1e9;
        int tested = 0, fails = 0, cycs = 0;
        Digraph wD; vector<double> wW;
        for (int n = 4; n <= 9; n++) {
            int trials = (n <= 7) ? 1500 : 600;
            for (int t = 0; t < trials; t++) {
                double pe = (target_alpha == 2) ? 0.76 : (target_alpha == 3 ? 0.55 : 0.42);
                double pd = (t % 3 == 0) ? 0.15 : 0.0;
                Digraph D(n);
                uniform_real_distribution<double> U(0, 1);
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if (U(rng) < pe) {
                            if (U(rng) < pd) { D.add_arc(i, j); D.add_arc(j, i); }
                            else if (U(rng) < 0.5) D.add_arc(i, j);
                            else D.add_arc(j, i);
                        }
                if (!D.is_source_free()) continue;
                int a = D.alpha();
                if (target_alpha == 2 && a > 2) continue;
                if (target_alpha == 3 && a != 3) continue;
                if (target_alpha == 99 && a < 3) continue;

                // Strictly positive weights w > 0 so NormGreedy ALWAYS produces a MIS!
                for (int wt = 0; wt < 4; wt++) {
                    vector<double> w(n);
                    for (int i = 0; i < n; i++) {
                        if (wt == 0) w[i] = 1.0;
                        else if (wt == 1) w[i] = (rng() % 2) ? 1000.0 : 1.0;
                        else if (wt == 2) w[i] = pow(10.0, (int)(rng() % 4));
                        else w[i] = 1 + (rng() % 50);
                    }
                    double W = 0; for (double x : w) W += x;
                    uint64_t full = (1ULL << n) - 1;
                    unordered_map<uint64_t, double> dist;
                    function<void(uint64_t, uint64_t, double)> rec = [&](uint64_t curI, uint64_t avail, double prob) {
                        if (avail == 0) { dist[curI] += prob; return; }
                        double Wa = weight_of(avail, w);
                        for (uint64_t m = avail; m; m &= m - 1) {
                            int v = __builtin_ctzll(m);
                            rec(curI | (1ULL << v), avail & ~(1ULL << v) & ~D.out[v] & ~D.in[v], prob * w[v] / Wa);
                        }
                    };
                    rec(0, full, 1.0);

                    double exp_val = 0;
                    bool any_cyc = false;
                    for (auto& [I, p] : dist) {
                        bool cyc = false;
                        uint64_t Q = cl_repair_mis(D, I, w, cyc);
                        if (cyc) { any_cyc = true; break; }
                        exp_val += p * weight_of(D.nplus_closed(Q), w) / W;
                    }
                    tested++;
                    if (any_cyc) { cycs++; continue; }
                    if (exp_val < 0.5 - 1e-12) fails++;
                    if (exp_val < min_val) { min_val = exp_val; wD = D; wW = w; }
                }
            }
        }
        cout << "=== STRICTLY POSITIVE w>0 MIS-NormGreedy + CL-Repair, target_alpha=" << target_alpha << " ===\n";
        cout << "tested=" << tested << " cycs=" << cycs << " fails<0.5=" << fails << " min_val=" << fixed << setprecision(6) << min_val << "\n";
        if (min_val < 0.5) {
            cout << "  WORST (n=" << wD.n << ", alpha=" << wD.alpha() << ", sc=" << wD.is_sc() << "): w=";
            for (double x : wW) cout << x << " ";
            cout << "\n  arcs:";
            for (int i = 0; i < wD.n; i++) for (int j = 0; j < wD.n; j++) if (wD.out[i] & (1ULL<<j)) cout << " " << i << "->" << j;
            cout << "\n";
        }
    }
    return 0;
}
