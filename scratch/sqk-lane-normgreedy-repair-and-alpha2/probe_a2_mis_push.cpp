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

vector<uint64_t> all_qks_sub_a2(const Digraph& D, uint64_t mask) {
    vector<uint64_t> res;
    int n = D.n;
    for (uint64_t m1 = mask; m1; m1 &= m1 - 1) {
        int i = __builtin_ctzll(m1);
        uint64_t s1 = 1ULL << i;
        if ((D.reach2(s1) & mask) == mask) res.push_back(s1);
        uint64_t nonadj = mask & ~((1ULL << (i + 1)) - 1) & ~D.out[i] & ~D.in[i];
        for (uint64_t m2 = nonadj; m2; m2 &= m2 - 1) {
            int j = __builtin_ctzll(m2);
            uint64_t s2 = s1 | (1ULL << j);
            if ((D.reach2(s2) & mask) == mask) res.push_back(s2);
        }
    }
    return res;
}

// MIS-NormGreedy + CL-repair on alpha<=2 (strictly positive w > 0)
pair<double, bool> eval_a2_mis_repair(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    double W = 0; for (double x : w) W += x;
    unordered_map<uint64_t, double> dist;
    for (int i = 0; i < n; i++) {
        uint64_t mi = full ^ (1ULL << i) ^ D.out[i] ^ D.in[i];
        if (mi == 0) {
            dist[1ULL << i] += w[i] / W;
        } else {
            double Mi = weight_of(mi, w);
            for (uint64_t m = mi; m; m &= m - 1) {
                int j = __builtin_ctzll(m);
                dist[(1ULL << i) | (1ULL << j)] += (w[i] / W) * (w[j] / Mi);
            }
        }
    }
    double exp_val = 0;
    for (auto& [I, p] : dist) {
        uint64_t Q = I;
        unordered_set<uint64_t> seen;
        while (true) {
            uint64_t B = full & ~D.reach2(Q);
            if (B == 0) break;
            if (seen.count(Q)) return {1.0, true};
            seen.insert(Q);
            auto qbs = all_qks_sub_a2(D, B);
            uint64_t bestQ = 0; double bestW = -1;
            for (uint64_t qb : qbs) {
                uint64_t cand = qb | (Q & ~D.nplus_closed(qb));
                // extend to MIS if size 1
                if (__builtin_popcountll(cand) == 1) {
                    int u = __builtin_ctzll(cand);
                    uint64_t rem = full ^ (1ULL << u) ^ D.out[u] ^ D.in[u];
                    if (rem) {
                        int bestv = -1; double bw = -1;
                        for (uint64_t m = rem; m; m &= m - 1) {
                            int v = __builtin_ctzll(m);
                            if (w[v] > bw) { bw = w[v]; bestv = v; }
                        }
                        cand |= (1ULL << bestv);
                    }
                }
                double val = weight_of(D.nplus_closed(cand), w);
                if (val > bestW) { bestW = val; bestQ = cand; }
            }
            Q = bestQ;
        }
        exp_val += p * weight_of(D.nplus_closed(Q), w) / W;
    }
    return {exp_val, false};
}

int main() {
    mt19937_64 rng(2026);
    for (int n : {7, 8, 9, 10}) {
        double best_all = 1e9;
        Digraph bestD; vector<double> bestW;
        int cycs = 0;
        for (int restart = 0; restart < 4; restart++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.set_arc(i, (i + 1) % n, true);
            uniform_real_distribution<double> U(0, 1);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (!D.has_arc(i, j) && !D.has_arc(j, i)) {
                        if (U(rng) < 0.5) D.set_arc(i, j, true);
                        else D.set_arc(j, i, true);
                    }
            vector<double> w(n, 1.0);
            auto [cur, cyc0] = eval_a2_mis_repair(D, w);
            int steps = 25000;
            for (int step = 0; step < steps; step++) {
                double temp = 0.06 * pow(0.005, (double)step / steps);
                Digraph D2 = D; vector<double> w2 = w;
                if (rng() % 2 == 0) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int r = rng() % 3;
                    if (r == 0) { D2.set_arc(u, v, true); D2.set_arc(v, u, false); }
                    else if (r == 1) { D2.set_arc(u, v, false); D2.set_arc(v, u, true); }
                    else { D2.set_arc(u, v, false); D2.set_arc(v, u, false); }
                    if (D2.has_indep3() || !D2.is_sc()) continue;
                } else {
                    int u = rng() % n;
                    int r = rng() % 4;
                    if (r == 0) w2[u] = min(100000.0, w2[u] * 3.0);
                    else if (r == 1) w2[u] = max(1.0, floor(w2[u] / 3.0));
                    else if (r == 2) w2[u] = 1.0;
                    else w2[u] = 1 + (rng() % 10000);
                }
                auto [v2, c2] = eval_a2_mis_repair(D2, w2);
                if (c2) { cycs++; continue; }
                if (v2 < cur || U(rng) < exp((cur - v2) / temp)) {
                    D = D2; w = w2; cur = v2;
                    if (v2 < best_all) { best_all = v2; bestD = D2; bestW = w2; }
                }
            }
        }
        cout << "SC alpha<=2 MIS-NormGreedy+CL-Repair n=" << n << " min_exp=" << fixed << setprecision(6) << best_all << " cycs=" << cycs << "\n";
        if (best_all < 0.5) {
            cout << "  BREAK WITNESS (n=" << n << ", val=" << best_all << "):\n  w=";
            for (double x : bestW) cout << (long long)x << " ";
            cout << "\n  arcs:";
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (bestD.has_arc(i, j)) cout << " " << i << "->" << j;
            cout << "\n";
        }
    }
    return 0;
}
