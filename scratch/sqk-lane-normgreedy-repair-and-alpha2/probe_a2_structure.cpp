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

// Test candidate deterministic rules for alpha <= 2:
// Rule 1: Pick v maximizing w(N^+[v]) + w(N^+_{M(v)}[k(v)]), i.e. best {v, k(v)}. If not QK, what happens?
// Rule 2: Pick v in S_ok (1-QKs) vs 2-QKs? Wait: S_ok can be empty!
// Rule 3: Maximize (w(N^+[I]), |N^+[I]|) over ALL independent sets I. When is I* NOT a QK?
// Rule 4: For EVERY independent set I that is NOT a QK, does there exist a QK Q with w(N^+[Q]) >= w(N^+[I])? (No, that's just I* not QK!)
// Rule 5: For EVERY vertex v, define Q(v) to be the BEST QK in { {v} if 1-QK, {v, u} if 2-QK, or ... }
// Wait: what if we test: DOES THERE ALWAYS EXIST a QK Q with w(N^+[Q]) >= F(w) when w is STRICTLY POSITIVE?
// Let's run SA on SC alpha<=2 with STRICTLY POSITIVE w > 0 AND violating H1+H2, minimizing (max_q - F(w))/W AND minimizing max_q / W!

int main() {
    mt19937_64 rng(314159);
    for (int n : {7, 8, 9, 10, 12}) {
        double best_gap = 1e9, best_ratio = 1e9;
        Digraph bestD_gap, bestD_rat;
        vector<double> bestW_gap, bestW_rat;
        int h12_fail_count = 0;

        for (int restart = 0; restart < 5; restart++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.set_arc(i, (i + 1) % n, true);
            uniform_real_distribution<double> U(0, 1);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (!D.has_arc(i, j) && !D.has_arc(j, i)) {
                        if (U(rng) < 0.85) {
                            if (U(rng) < 0.5) D.set_arc(i, j, true);
                            else D.set_arc(j, i, true);
                        }
                    }
            if (D.has_indep3()) {
                // make it tournament first
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if (!D.has_arc(i, j) && !D.has_arc(j, i)) D.set_arc(i, j, true);
            }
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
                return {(mq - Fw) / W, mq / W, h1_fail};
            };

            auto [cur_gap, cur_rat, cur_h1] = eval(D, w);
            int steps = 40000;
            for (int step = 0; step < steps; step++) {
                double temp = 0.03 * pow(0.002, (double)step / steps);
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
                    if (r == 0) w2[u] = max(1.0, w2[u] + (int)(rng() % 5) - 2);
                    else if (r == 1) w2[u] = min(1000.0, w2[u] * 2.0);
                    else if (r == 2) w2[u] = max(1.0, floor(w2[u] / 2.0));
                    else w2[u] = 1 + (rng() % 30);
                }
                auto [g2, r2, h2] = eval(D2, w2);
                // Optimize g2, with small bonus for h2=true
                double obj1 = cur_gap + (cur_h1 ? 0.0 : 0.05);
                double obj2 = g2 + (h2 ? 0.0 : 0.05);
                if (obj2 < obj1 || U(rng) < exp((obj1 - obj2) / temp)) {
                    D = D2; w = w2; cur_gap = g2; cur_rat = r2; cur_h1 = h2;
                    if (h2) {
                        h12_fail_count++;
                        if (g2 < best_gap) { best_gap = g2; bestD_gap = D2; bestW_gap = w2; }
                        if (r2 < best_ratio) { best_ratio = r2; bestD_rat = D2; bestW_rat = w2; }
                    }
                }
            }
        }
        cout << "n=" << n << " (H1-fail SC alpha<=2, w>0): h1_hits=" << h12_fail_count
             << " min(maxq-F)/W=" << fixed << setprecision(6) << best_gap
             << " min(maxq/W)=" << best_ratio << "\n";
        if (best_gap < 0.02) {
            cout << "  TIGHTEST w=";
            for (double x : bestW_gap) cout << (long long)x << " ";
            cout << "\n  arcs:";
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (bestD_gap.has_arc(i, j)) cout << " " << i << "->" << j;
            cout << "\n";
        }
    }
    return 0;
}
