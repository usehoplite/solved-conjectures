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

// For alpha <= 2, enumerate all QKs (size 1 and 2) and all independent sets (size 1 and 2)
pair<vector<uint64_t>, vector<uint64_t>> get_qks_and_indep_a2(const Digraph& D) {
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    vector<uint64_t> B(n), M(n);
    for (int i = 0; i < n; i++) {
        B[i] = full & ~D.reach2(1ULL << i);
        M[i] = full ^ (1ULL << i) ^ D.out[i] ^ D.in[i];
    }
    vector<uint64_t> qks, indeps;
    for (int i = 0; i < n; i++) {
        indeps.push_back(1ULL << i);
        if (B[i] == 0) qks.push_back(1ULL << i);
        uint64_t mi = M[i] & ~((1ULL << (i + 1)) - 1);
        for (uint64_t m = mi; m; m &= m - 1) {
            int j = __builtin_ctzll(m);
            uint64_t s = (1ULL << i) | (1ULL << j);
            indeps.push_back(s);
            if ((B[i] & B[j]) == 0) qks.push_back(s);
        }
    }
    return {qks, indeps};
}

double weight_of(uint64_t mask, const vector<double>& w) {
    double s = 0;
    for (uint64_t m = mask; m; m &= m - 1) s += w[__builtin_ctzll(m)];
    return s;
}

// Check if max independent set I* is always a QK in alpha<=2?
void test_max_indep_vs_qk() {
    mt19937_64 rng(123);
    int total = 0, not_qk = 0, maxqk_lt_F = 0, maxqk_lt_half = 0;
    double min_gap_F = 1e9;
    int best_not_qk_n = 99;
    Digraph exD; vector<double> exW;

    for (int n = 4; n <= 10; n++) {
        for (int t = 0; t < 2000; t++) {
            Digraph D(n);
            double pe = 0.72 + 0.22 * ((t % 5) / 4.0);
            double pd = (t % 3 == 0) ? 0.15 : 0.0;
            uniform_real_distribution<double> U(0, 1);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (U(rng) < pe) {
                        if (U(rng) < pd) { D.add_arc(i, j); D.add_arc(j, i); }
                        else if (U(rng) < 0.5) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
            if (D.has_indep3() || !D.is_sc()) continue;
            auto [qks, indeps] = get_qks_and_indep_a2(D);
            for (int wt = 0; wt < 4; wt++) {
                vector<double> w(n);
                for (int i = 0; i < n; i++) w[i] = (wt == 0) ? 1.0 : (double)(rng() % 20);
                double W = 0, S2 = 0;
                for (double x : w) { W += x; S2 += x * x; }
                if (W == 0) continue;
                double Fw = W / 2.0 + S2 / (2.0 * W);

                double max_i = -1, max_q = -1;
                int max_ic = -1;
                uint64_t best_i = 0;
                for (uint64_t s : indeps) {
                    uint64_t np = D.nplus_closed(s);
                    double v = weight_of(np, w);
                    int c = __builtin_popcountll(np);
                    if (v > max_i + 1e-12 || (fabs(v - max_i) <= 1e-12 && c > max_ic)) {
                        max_i = v; max_ic = c; best_i = s;
                    }
                }
                for (uint64_t q : qks) {
                    max_q = max(max_q, weight_of(D.nplus_closed(q), w));
                }
                total++;
                if (max_q < max_i - 1e-12) {
                    not_qk++;
                    if (n < best_not_qk_n) { best_not_qk_n = n; exD = D; exW = w; }
                }
                double gap = (max_q - Fw) / W;
                min_gap_F = min(min_gap_F, gap);
                if (max_q < Fw - 1e-12) maxqk_lt_F++;
                if (max_q < W / 2.0 - 1e-12) maxqk_lt_half++;
            }
        }
    }
    cout << "=== alpha<=2 SC test ===\n";
    cout << "total=" << total << " I*_not_QK=" << not_qk
         << " maxqk<F=" << maxqk_lt_F << " maxqk<W/2=" << maxqk_lt_half
         << " min(maxqk-F)/W=" << fixed << setprecision(6) << min_gap_F << "\n";
    if (best_not_qk_n < 99) {
        cout << "Smallest I* not QK at n=" << best_not_qk_n << "\n";
    }
}

// Exhaustive search at n=4, 5 for NormGreedy + CL-Repair < 1/2
void test_n5_min_witness() {
    mt19937_64 rng(999);
    for (int n : {4, 5}) {
        double min_a2 = 1e9, min_a3 = 1e9;
        Digraph wD2, wD3; vector<double> wW2, wW3;
        for (int t = 0; t < 15000; t++) {
            Digraph D(n);
            double pe = (t % 2 == 0) ? 0.72 : 0.45;
            double pd = (t % 4 == 0) ? 0.15 : 0.0;
            uniform_real_distribution<double> U(0, 1);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (U(rng) < pe) {
                        if (U(rng) < pd) { D.add_arc(i, j); D.add_arc(j, i); }
                        else if (U(rng) < 0.5) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
            bool sf = true;
            for (int i = 0; i < n; i++) if (D.in[i] == 0) sf = false;
            if (!sf) continue;
            bool a2 = !D.has_indep3();

            uint64_t full = (1ULL << n) - 1;
            // enumerate all QKs
            vector<uint64_t> allq;
            for (uint64_t s = 1; s <= full; s++) {
                bool ind = true;
                for (uint64_t m = s; m; m &= m - 1) if (D.out[__builtin_ctzll(m)] & s) { ind = false; break; }
                if (ind && D.reach2(s) == full) allq.push_back(s);
            }

            vector<double> w(n);
            for (int i = 0; i < n; i++) w[i] = (rng() % 3 == 0) ? 0 : (1 << (rng() % 5));
            double W = 0; for (double x : w) W += x;
            if (W == 0) continue;

            unordered_map<uint64_t, double> dist;
            function<void(uint64_t, uint64_t, double)> rec = [&](uint64_t curI, uint64_t avail, double prob) {
                double Wa = weight_of(avail, w);
                if (Wa <= 1e-15) { dist[curI] += prob; return; }
                for (uint64_t m = avail; m; m &= m - 1) {
                    int v = __builtin_ctzll(m);
                    if (w[v] <= 0) continue;
                    rec(curI | (1ULL << v), avail & ~(1ULL << v) & ~D.out[v] & ~D.in[v], prob * w[v] / Wa);
                }
            };
            rec(0, full, 1.0);

            double ebest = 0;
            bool any_cyc = false;
            for (auto& [I, p] : dist) {
                uint64_t Q = I;
                unordered_set<uint64_t> seen;
                while (true) {
                    uint64_t B = full & ~D.reach2(Q);
                    if (B == 0) break;
                    if (seen.count(Q)) { any_cyc = true; break; }
                    seen.insert(Q);
                    uint64_t bestQ = 0; double bestW = -1;
                    for (uint64_t qb = 1; qb <= full; qb++) {
                        if ((qb & ~B) != 0) continue;
                        bool ind = true;
                        for (uint64_t m = qb; m; m &= m - 1) if (D.out[__builtin_ctzll(m)] & qb) { ind = false; break; }
                        if (!ind || (D.reach2(qb) & B) != B) continue;
                        uint64_t cand = qb | (Q & ~D.nplus_closed(qb));
                        double val = weight_of(D.nplus_closed(cand), w);
                        if (val > bestW) { bestW = val; bestQ = cand; }
                    }
                    Q = bestQ;
                }
                if (!any_cyc) ebest += p * weight_of(D.nplus_closed(Q), w) / W;
            }
            if (any_cyc) continue;
            if (a2 && ebest < min_a2) { min_a2 = ebest; wD2 = D; wW2 = w; }
            if (!a2 && ebest < min_a3) { min_a3 = ebest; wD3 = D; wW3 = w; }
        }
        cout << "n=" << n << " min_a2=" << min_a2 << " min_a3=" << min_a3 << "\n";
        if (min_a2 < 0.5) {
            cout << "  n=" << n << " a<=2 witness (sc=" << wD2.is_sc() << ", val=" << min_a2 << ") w=";
            for (double x : wW2) cout << x << " ";
            cout << " arcs:";
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (wD2.out[i] & (1ULL<<j)) cout << " " << i << "->" << j;
            cout << "\n";
        }
        if (min_a3 < 0.5) {
            cout << "  n=" << n << " a>=3 witness (sc=" << wD3.is_sc() << ", val=" << min_a3 << ") w=";
            for (double x : wW3) cout << x << " ";
            cout << " arcs:";
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (wD3.out[i] & (1ULL<<j)) cout << " " << i << "->" << j;
            cout << "\n";
        }
    }
}

int main() {
    test_max_indep_vs_qk();
    test_n5_min_witness();
    return 0;
}
