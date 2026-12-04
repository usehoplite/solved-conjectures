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

// MIS-NormGreedy + CL-repair (strictly positive w > 0)
// Returns (exp_cov / W, max_qk / W, Fw / W, had_cycle)
tuple<double, double, double, bool> eval_mis_repair(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    double W = 0, S2 = 0;
    for (double x : w) { W += x; S2 += x * x; }
    double Fw = W / 2.0 + S2 / (2.0 * W);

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
        uint64_t Q = I;
        unordered_set<uint64_t> seen;
        while (true) {
            uint64_t B = full & ~D.reach2(Q);
            if (B == 0) break;
            if (seen.count(Q)) { any_cyc = true; break; }
            seen.insert(Q);
            auto qbs = all_qks_sub(D, B);
            uint64_t bestQ = 0; double bestW = -1;
            for (uint64_t qb : qbs) {
                uint64_t cand = qb | (Q & ~D.nplus_closed(qb));
                // extend to MIS
                uint64_t adj = cand;
                for (uint64_t m = cand; m; m &= m - 1) {
                    int u = __builtin_ctzll(m);
                    adj |= D.out[u] | D.in[u];
                }
                uint64_t rem = full & ~adj;
                while (rem) {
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
        if (any_cyc) return {1.0, 1.0, Fw / W, true};
        exp_val += p * weight_of(D.nplus_closed(Q), w) / W;
    }
    double maxq = 0;
    for (uint64_t q : all_qks_sub(D, full)) {
        maxq = max(maxq, weight_of(D.nplus_closed(q), w) / W);
    }
    return {exp_val, maxq, Fw / W, false};
}

void run_sa_mis(int n, bool require_a2, bool oriented_only, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    Digraph D(n);
    // Start with a strongly connected digraph (Hamilton cycle + random chords)
    for (int i = 0; i < n; i++) D.set_arc(i, (i + 1) % n, true);
    uniform_real_distribution<double> U(0, 1);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (!D.has_arc(i, j) && !D.has_arc(j, i)) {
                if (require_a2 || U(rng) < 0.45) {
                    if (U(rng) < 0.5) D.set_arc(i, j, true);
                    else D.set_arc(j, i, true);
                }
            }
    vector<double> w(n, 1.0);
    auto [cur_val, cur_maxq, cur_F, cur_cyc] = eval_mis_repair(D, w);
    double best_val = cur_val;
    Digraph bestD = D; vector<double> bestW = w;
    int cyc_hits = 0;

    for (int step = 0; step < steps; step++) {
        double temp = 0.08 * pow(0.01, (double)step / steps);
        Digraph D2 = D;
        vector<double> w2 = w;
        if (rng() % 2 == 0) {
            // mutate arc
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            int mode = rng() % 3;
            if (oriented_only) {
                if (mode == 0) { D2.set_arc(u, v, true); D2.set_arc(v, u, false); }
                else if (mode == 1) { D2.set_arc(u, v, false); D2.set_arc(v, u, true); }
                else { D2.set_arc(u, v, false); D2.set_arc(v, u, false); }
            } else {
                D2.set_arc(u, v, !D2.has_arc(u, v));
            }
            if (!D2.is_source_free()) continue;
            if (require_a2 && D2.has_indep3()) continue;
        } else {
            // mutate weight (strictly positive in [1, 10000])
            int u = rng() % n;
            int r = rng() % 4;
            if (r == 0) w2[u] = max(1.0, w2[u] * 2.0);
            else if (r == 1) w2[u] = max(1.0, floor(w2[u] / 2.0));
            else if (r == 2) w2[u] = 1.0;
            else w2[u] = 1 + (rng() % 1000);
            if (w2[u] > 10000.0) w2[u] = 10000.0;
        }
        auto [val2, mq2, F2, cyc2] = eval_mis_repair(D2, w2);
        if (cyc2) { cyc_hits++; continue; }
        if (val2 < cur_val || U(rng) < exp((cur_val - val2) / temp)) {
            D = D2; w = w2; cur_val = val2;
            if (val2 < best_val) {
                best_val = val2; bestD = D2; bestW = w2;
            }
        }
    }
    cout << "SA n=" << n << " a2=" << require_a2 << " ori=" << oriented_only
         << " best_exp=" << fixed << setprecision(6) << best_val
         << " cyc_hits=" << cyc_hits << " sc=" << bestD.is_sc() << "\n";
    if (best_val < 0.5) {
        cout << "  BREAK WITNESS (n=" << n << ", val=" << best_val << "):\n  w=";
        for (double x : bestW) cout << (long long)x << " ";
        cout << "\n  arcs:";
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (bestD.has_arc(i, j)) cout << " " << i << "->" << j;
        cout << "\n";
    }
}

// Attack B: SA on SC alpha<=2 minimizing (max_qk - F(w)) / W
void run_sa_a2_F(int n, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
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
    auto eval_F = [&](const Digraph& G, const vector<double>& wt) -> double {
        uint64_t full = (1ULL << n) - 1;
        vector<uint64_t> B(n), M(n);
        for (int i = 0; i < n; i++) {
            B[i] = full & ~G.reach2(1ULL << i);
            M[i] = full ^ (1ULL << i) ^ G.out[i] ^ G.in[i];
        }
        double W = 0, S2 = 0;
        for (double x : wt) { W += x; S2 += x * x; }
        if (W <= 0) return 1.0;
        double Fw = W / 2.0 + S2 / (2.0 * W);
        double mq = 0;
        for (int i = 0; i < n; i++) {
            if (B[i] == 0) mq = max(mq, weight_of(G.nplus_closed(1ULL << i), wt));
            uint64_t mi = M[i] & ~((1ULL << (i + 1)) - 1);
            for (uint64_t m = mi; m; m &= m - 1) {
                int j = __builtin_ctzll(m);
                if ((B[i] & B[j]) == 0)
                    mq = max(mq, weight_of(G.nplus_closed((1ULL << i) | (1ULL << j)), wt));
            }
        }
        return (mq - Fw) / W;
    };
    double cur = eval_F(D, w), best = cur;
    Digraph bestD = D; vector<double> bestW = w;
    for (int step = 0; step < steps; step++) {
        double temp = 0.04 * pow(0.005, (double)step / steps);
        Digraph D2 = D; vector<double> w2 = w;
        if (rng() % 2 == 0) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            int r = rng() % 4;
            if (r == 0) { D2.set_arc(u, v, true); D2.set_arc(v, u, false); }
            else if (r == 1) { D2.set_arc(u, v, false); D2.set_arc(v, u, true); }
            else if (r == 2) { D2.set_arc(u, v, false); D2.set_arc(v, u, false); }
            else { D2.set_arc(u, v, true); D2.set_arc(v, u, true); }
            if (D2.has_indep3() || !D2.is_sc()) continue;
        } else {
            int u = rng() % n;
            int r = rng() % 4;
            if (r == 0) w2[u] = 0;
            else if (r == 1) w2[u] = 1 + (rng() % 20);
            else if (r == 2) w2[u] = min(1000.0, w2[u] + 1);
            else w2[u] = max(0.0, w2[u] - 1);
        }
        double val2 = eval_F(D2, w2);
        if (val2 < cur || U(rng) < exp((cur - val2) / temp)) {
            D = D2; w = w2; cur = val2;
            if (val2 < best) { best = val2; bestD = D2; bestW = w2; }
        }
    }
    cout << "SA_a2_F n=" << n << " min(maxq-F)/W=" << fixed << setprecision(6) << best << "\n";
    if (best < -1e-9) {
        cout << "  COUNTEREXAMPLE TO F(w) ON SC alpha<=2 (n=" << n << ", gap=" << best << "):\n  w=";
        for (double x : bestW) cout << (long long)x << " ";
        cout << "\n  arcs:";
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (bestD.has_arc(i, j)) cout << " " << i << "->" << j;
        cout << "\n";
    }
}

int main() {
    cout << "=== Attack A: Adversarial SA on MIS-NormGreedy + CL-Repair (w > 0) ===\n";
    for (int n : {6, 7, 8}) run_sa_mis(n, true, true, 12000, 100 + n);
    for (int n : {6, 7, 8}) run_sa_mis(n, true, false, 12000, 200 + n);
    for (int n : {6, 7, 8}) run_sa_mis(n, false, true, 12000, 300 + n);
    cout << "=== Attack B: Adversarial SA on SC alpha<=2 for max_Q w(N^+[Q]) >= F(w) ===\n";
    for (int n : {7, 8, 9, 10, 12}) run_sa_a2_F(n, 80000, 500 + n);
    return 0;
}
