#include <bits/stdc++.h>
using namespace std;

// Test averaging inequalities on tournaments (n = 5..10):
// 1. w-weighted average: sum_v w(v) * best_lift(v) >= 0.5 * W^2 ?
// 2. uniform average: (1/n) sum_v best_lift(v) >= 0.5 * W ?
// 3. sum_{v in S} w(v) * best_lift(v) >= 0.5 * w(S) * W ?
// 4. For a king k* maximizing w(N+[k*]), does v in N+(k*) minimizing |H_v| or something work?
// 5. Does there ALWAYS exist v such that EVERY >=1/2-king of H_v lifts to >= 1/2? (Stronger: universal over Q' for THAT v!)

struct Digraph {
    int n;
    uint32_t out[16], in[16];
    Digraph(int n_ = 0) : n(n_) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void set_arc(int u, int v, bool val) {
        if (u == v) return;
        if (val) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

uint32_t get_kings(const Digraph& D, uint32_t H) {
    uint32_t kings = 0, tmp = H;
    while (tmp) {
        int u = __builtin_ctz(tmp); tmp &= tmp - 1;
        uint32_t o = D.out[u] & H;
        uint32_t r2 = o | (1u << u);
        uint32_t t2 = o;
        while (t2) { int v = __builtin_ctz(t2); t2 &= t2 - 1; r2 |= (D.out[v] & H); }
        if (r2 == H) kings |= (1u << u);
    }
    return kings;
}

inline int cov_w_int(const Digraph& D, uint32_t mask, int u, const vector<int>& w) {
    uint32_t c = (D.out[u] & mask) | (1u << u);
    int s = 0;
    while (c) { int x = __builtin_ctz(c); c &= c - 1; s += w[x]; }
    return s;
}

// Returns {best_lift, worst_lift} over >=1/2-kings of H_v
pair<double, double> pivot_lifts(const Digraph& D, int v, const vector<int>& w, int W) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t H = full & ~(D.out[v] | (1u << v));
    if (H == 0) return {1.0, 1.0};
    int WH = 0;
    for (int i = 0; i < D.n; ++i) if ((H >> i) & 1u) WH += w[i];
    uint32_t kings = get_kings(D, H);
    double best = -1.0, worst = 2.0;
    while (kings) {
        int q = __builtin_ctz(kings); kings &= kings - 1;
        if (cov_w_int(D, H, q, w) * 2 >= WH) {
            double cD = (double)cov_w_int(D, full, q, w) / W;
            best = max(best, cD);
            worst = min(worst, cD);
        }
    }
    return {best, worst};
}

double eval_prop(const Digraph& D, const vector<int>& w, int pid) {
    int n = D.n, W = 0;
    for (int x : w) W += x;
    if (W == 0) return 1.0;
    if (pid == 0) {
        // w-weighted average of best_lift(v)
        double s = 0;
        for (int v = 0; v < n; ++v) if (w[v] > 0) s += w[v] * pivot_lifts(D, v, w, W).first;
        return s / W;
    } else if (pid == 1) {
        // w-weighted average of worst_lift(v)
        double s = 0;
        for (int v = 0; v < n; ++v) if (w[v] > 0) s += w[v] * pivot_lifts(D, v, w, W).second;
        return s / W;
    } else if (pid == 2) {
        // max_v worst_lift(v) (Universal-over-Q' for BEST pivot v on tournaments!)
        double best = -1.0;
        for (int v = 0; v < n; ++v) best = max(best, pivot_lifts(D, v, w, W).second);
        return best;
    } else {
        // uniform average of best_lift(v)
        double s = 0;
        for (int v = 0; v < n; ++v) s += pivot_lifts(D, v, w, W).first;
        return s / n;
    }
}

int main() {
    mt19937_64 rng(2026120411ULL);
    vector<string> names = {
        "P0: w-avg of best_lift(v) >= 1/2",
        "P1: w-avg of worst_lift(v) >= 1/2",
        "P2: exists v where ALL >=1/2-kings of H_v lift >= 1/2 (Univ-over-Q' on tournaments!)",
        "P3: uniform avg of best_lift(v) >= 1/2"
    };
    for (int pid = 0; pid < 4; ++pid) {
        double gmin = 1.0;
        int evals = 0;
        bool broken = false;
        Digraph bestD; vector<int> bestW;
        for (int n : {5, 6, 7, 8, 9, 10}) {
            if (broken) break;
            for (int r = 0; r < 100 && !broken; ++r) {
                Digraph D(n);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() & 1) D.set_arc(i, j, true); else D.set_arc(j, i, true);
                vector<int> w(n);
                for (int i = 0; i < n; ++i) w[i] = (r % 2 == 0) ? (rng() % 10) : ((rng() % 3 == 0) ? (rng() % 15 + 1) : 0);
                int sw = 0; for (int x : w) sw += x; if (sw == 0) w[0] = 1;
                double cur = eval_prop(D, w, pid); evals++;
                if (cur < gmin) { gmin = cur; bestD = D; bestW = w; }
                if (gmin < 0.5 - 1e-9) { broken = true; break; }
                double temp = 0.03;
                for (int s = 0; s < 400; ++s) {
                    Digraph nD = D; vector<int> nw = w;
                    if (rng() & 1) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v) { bool h = nD.has_arc(u, v); nD.set_arc(u, v, !h); nD.set_arc(v, u, h); }
                    } else {
                        int u = rng() % n;
                        nw[u] = max(0, min(30, nw[u] + (int)(rng() % 7) - 3));
                        int sw2 = 0; for (int x : nw) sw2 += x; if (sw2 == 0) nw[u] = 1;
                    }
                    double nxt = eval_prop(nD, nw, pid); evals++;
                    if (nxt < cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt)/temp)) {
                        D = nD; w = nw; cur = nxt;
                        if (cur < gmin) {
                            gmin = cur; bestD = D; bestW = w;
                            if (gmin < 0.5 - 1e-9) { broken = true; break; }
                        }
                    }
                    temp *= 0.994;
                }
            }
        }
        cout << names[pid] << ": evals=" << evals << " gmin=" << fixed << setprecision(5) << gmin
             << (broken ? (" BROKEN n=" + to_string(bestD.n)) : " SURVIVED!") << "\n";
    }
    return 0;
}
