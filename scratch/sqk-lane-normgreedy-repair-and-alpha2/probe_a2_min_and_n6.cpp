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

pair<double, bool> eval_mis_repair(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    double W = 0; for (double x : w) W += x;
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
    for (auto& [I, p] : dist) {
        uint64_t Q = I;
        unordered_set<uint64_t> seen;
        while (true) {
            uint64_t B = full & ~D.reach2(Q);
            if (B == 0) break;
            if (seen.count(Q)) return {1.0, true};
            seen.insert(Q);
            auto qbs = all_qks_sub(D, B);
            uint64_t bestQ = 0; double bestW = -1;
            for (uint64_t qb : qbs) {
                uint64_t cand = qb | (Q & ~D.nplus_closed(qb));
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
        exp_val += p * weight_of(D.nplus_closed(Q), w) / W;
    }
    return {exp_val, false};
}

int main() {
    mt19937_64 rng(4242);
    cout << "=== Part 1: Direct SA minimizing max_qk / W on H1-fail SC alpha<=2 ===\n";
    for (int n : {8, 10, 12, 16}) {
        double best_rat = 1e9, best_gap = 1e9;
        int h1_hits = 0;
        for (int restart = 0; restart < 4; restart++) {
            Digraph D(n);
            uniform_real_distribution<double> U(0, 1);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (U(rng) < 0.5) D.set_arc(i, j, true);
                    else D.set_arc(j, i, true);
            vector<double> w(n, 1.0);
            auto eval = [&](const Digraph& G, const vector<double>& wt) -> tuple<double, double, bool> {
                uint64_t full = (1ULL << n) - 1;
                vector<uint64_t> B(n), M(n);
                for (int i = 0; i < n; i++) {
                    B[i] = full & ~G.reach2(1ULL << i);
                    M[i] = full ^ (1ULL << i) ^ G.out[i] ^ G.in[i];
                }
                bool h1_fail = false;
                double W = 0, S2 = 0;
                for (double x : wt) { W += x; S2 += x * x; }
                if (W <= 0) return {1.0, 1.0, false};
                double Fw = W / 2.0 + S2 / (2.0 * W);
                double mq = 0;
                for (int i = 0; i < n; i++) {
                    if (B[i] == 0) mq = max(mq, weight_of(G.nplus_closed(1ULL << i), wt));
                    uint64_t mi = M[i] & ~((1ULL << (i + 1)) - 1);
                    for (uint64_t m = mi; m; m &= m - 1) {
                        int j = __builtin_ctzll(m);
                        if ((B[i] & B[j]) == 0)
                            mq = max(mq, weight_of(G.nplus_closed((1ULL << i) | (1ULL << j)), wt));
                        else h1_fail = true;
                    }
                }
                return {mq / W, (mq - Fw) / W, h1_fail};
            };
            auto [cr, cg, ch] = eval(D, w);
            int steps = (n <= 12) ? 40000 : 25000;
            for (int step = 0; step < steps; step++) {
                double temp = 0.04 * pow(0.005, (double)step / steps);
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
                    if (r == 0) w2[u] = 0;
                    else if (r == 1) w2[u] = max(0.0, w2[u] + (int)(rng() % 7) - 3);
                    else if (r == 2) w2[u] = min(1000.0, w2[u] * 2.0 + 1);
                    else w2[u] = 1 + (rng() % 50);
                }
                auto [r2, g2, h2] = eval(D2, w2);
                double o1 = cr + (ch ? 0.0 : 0.05);
                double o2 = r2 + (h2 ? 0.0 : 0.05);
                if (o2 < o1 || U(rng) < exp((o1 - o2) / temp)) {
                    D = D2; w = w2; cr = r2; cg = g2; ch = h2;
                    if (h2) {
                        h1_hits++;
                        best_rat = min(best_rat, r2);
                        best_gap = min(best_gap, g2);
                    }
                }
            }
        }
        cout << "n=" << n << " h1_hits=" << h1_hits << " min(maxq/W)=" << fixed << setprecision(6) << best_rat
             << " min(maxq-F)/W=" << best_gap << "\n";
    }

    cout << "=== Part 2: Check n=6 MIS-NormGreedy + CL-Repair (w > 0) ===\n";
    for (bool req_a2 : {true, false}) {
        double best = 1e9;
        Digraph bestD; vector<double> bestW;
        for (int restart = 0; restart < 5; restart++) {
            int n = 6;
            Digraph D(n);
            for (int i = 0; i < n; i++) D.set_arc(i, (i + 1) % n, true);
            uniform_real_distribution<double> U(0, 1);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (!D.has_arc(i, j) && !D.has_arc(j, i)) {
                        if (req_a2 || U(rng) < 0.5) {
                            if (U(rng) < 0.5) D.set_arc(i, j, true);
                            else D.set_arc(j, i, true);
                        }
                    }
            vector<double> w(n, 1.0);
            auto [cur, c0] = eval_mis_repair(D, w);
            for (int step = 0; step < 15000; step++) {
                double temp = 0.08 * pow(0.005, (double)step / 15000.0);
                Digraph D2 = D; vector<double> w2 = w;
                if (rng() % 2 == 0) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int r = rng() % 3;
                    if (r == 0) { D2.set_arc(u, v, true); D2.set_arc(v, u, false); }
                    else if (r == 1) { D2.set_arc(u, v, false); D2.set_arc(v, u, true); }
                    else { D2.set_arc(u, v, false); D2.set_arc(v, u, false); }
                    if (!D2.is_sc()) continue;
                    if (req_a2 && D2.has_indep3()) continue;
                } else {
                    int u = rng() % n;
                    int r = rng() % 4;
                    if (r == 0) w2[u] = min(100000.0, w2[u] * 3.0);
                    else if (r == 1) w2[u] = max(1.0, floor(w2[u] / 3.0));
                    else if (r == 2) w2[u] = 1.0;
                    else w2[u] = 1 + (rng() % 10000);
                }
                auto [v2, c2] = eval_mis_repair(D2, w2);
                if (c2) continue;
                if (v2 < cur || U(rng) < exp((cur - v2) / temp)) {
                    D = D2; w = w2; cur = v2;
                    if (v2 < best) { best = v2; bestD = D2; bestW = w2; }
                }
            }
        }
        cout << "n=6 req_a2=" << req_a2 << " best_exp=" << fixed << setprecision(6) << best << "\n";
        if (best < 0.5) {
            cout << "  n=6 BREAK WITNESS: w=";
            for (double x : bestW) cout << (long long)x << " ";
            cout << "\n  arcs:";
            for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) if (bestD.has_arc(i, j)) cout << " " << i << "->" << j;
            cout << "\n";
        }
    }
    return 0;
}
