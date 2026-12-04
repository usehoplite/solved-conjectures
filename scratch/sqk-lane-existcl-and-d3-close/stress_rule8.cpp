#include <bits/stdc++.h>
using namespace std;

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

// In a semicomplete digraph, QKs of induced subdigraph H are exactly kings of H (singletons)!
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

inline double cov_w(const Digraph& D, uint32_t mask, int u, const vector<double>& w) {
    uint32_t c = (D.out[u] & mask) | (1u << u);
    double s = 0;
    while (c) { int x = __builtin_ctz(c); c &= c - 1; s += w[x]; }
    return s;
}

double pivot_best_lift_semi(const Digraph& D, int v, const vector<double>& w, double W) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t H = full & ~(D.out[v] | (1u << v));
    if (H == 0) return 1.0;
    double WH = 0;
    for (int i = 0; i < D.n; ++i) if ((H >> i) & 1u) WH += w[i];
    uint32_t kings = get_kings(D, H);
    double best = -1.0;
    while (kings) {
        int q = __builtin_ctz(kings); kings &= kings - 1;
        if (cov_w(D, H, q, w) + 1e-12 >= 0.5 * WH) {
            // In semicomplete D, every q in H has q->v
            double cD = cov_w(D, full, q, w) / W;
            if (cD > best) best = cD;
        }
    }
    return best;
}

// Test Rule 8 (max_{v in B} |N+[v] cap B|):
// mode 0 = any tie works, mode 1 = worst-case tie
double eval_rule8(const Digraph& D, const vector<double>& w, bool worst_tie) {
    int n = D.n;
    double W = 0; for (double x : w) W += x;
    if (W <= 1e-12) return 1.0;
    uint32_t full = (1u << n) - 1u;
    uint32_t B = 0;
    for (int v = 0; v < n; ++v) {
        if (cov_w(D, full, v, w) + 1e-12 < 0.5 * W) B |= (1u << v);
    }
    if (B == 0) return 1.0;
    int bestd = -1;
    for (int v = 0; v < n; ++v) if ((B >> v) & 1u) {
        int d = __builtin_popcount((D.out[v] | (1u << v)) & B);
        bestd = max(bestd, d);
    }
    double res = worst_tie ? 2.0 : -1.0;
    for (int v = 0; v < n; ++v) if ((B >> v) & 1u) {
        int d = __builtin_popcount((D.out[v] | (1u << v)) & B);
        if (d == bestd) {
            double lv = pivot_best_lift_semi(D, v, w, W);
            if (worst_tie) res = min(res, lv);
            else res = max(res, lv);
        }
    }
    return res;
}

int main() {
    mt19937_64 rng(777888999ULL);
    for (int digons = 0; digons <= 1; ++digons) {
        for (int worst_tie = 0; worst_tie <= 1; ++worst_tie) {
            double gmin = 1.0;
            Digraph bestD; vector<double> bestW;
            bool broken = false;
            int evals = 0;
            for (int n : {5, 6, 7, 8, 9, 10, 11, 12}) {
                if (broken) break;
                int restarts = (n <= 9 ? 150 : 80);
                for (int r = 0; r < restarts && !broken; ++r) {
                    Digraph D(n);
                    for (int i = 0; i < n; ++i)
                        for (int j = i + 1; j < n; ++j) {
                            if (digons && (rng() % 5 == 0)) { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                            else if (rng() & 1) { D.set_arc(i, j, true); }
                            else { D.set_arc(j, i, true); }
                        }
                    vector<double> w(n);
                    int wmode = r % 3;
                    for (int i = 0; i < n; ++i) {
                        if (wmode == 0) w[i] = rng() % 10;
                        else if (wmode == 1) w[i] = (i < n/2) ? (rng() % 10 + 1) : 0; // half zeros!
                        else w[i] = (rng() % 4 == 0) ? (rng() % 20 + 1) : 0; // very sparse
                    }
                    double sw = 0; for (double x : w) sw += x; if (sw == 0) w[0] = 1;
                    double cur = eval_rule8(D, w, worst_tie);
                    evals++;
                    if (cur < gmin) { gmin = cur; bestD = D; bestW = w; }
                    if (gmin < 0.5 - 1e-9) { broken = true; break; }
                    double temp = 0.03;
                    for (int s = 0; s < 500; ++s) {
                        Digraph nD = D; vector<double> nw = w;
                        if (rng() & 1) {
                            int u = rng() % n, v = rng() % n;
                            if (u != v) {
                                if (!digons) {
                                    bool h = nD.has_arc(u, v);
                                    nD.set_arc(u, v, !h); nD.set_arc(v, u, h);
                                } else {
                                    int st = (nD.has_arc(u,v)?1:0) + (nD.has_arc(v,u)?2:0);
                                    int nst = (st % 3) + 1; // 1, 2, or 3 (semicomplete!)
                                    nD.set_arc(u, v, nst & 1);
                                    nD.set_arc(v, u, (nst >> 1) & 1);
                                }
                            }
                        } else {
                            int u = rng() % n;
                            nw[u] = max(0.0, min(30.0, nw[u] + (int)(rng() % 7) - 3));
                            double sw2 = 0; for (double x : nw) sw2 += x; if (sw2 == 0) nw[u] = 1;
                        }
                        double nxt = eval_rule8(nD, nw, worst_tie);
                        evals++;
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
            cout << "digons=" << digons << " worst_tie=" << worst_tie
                 << " evals=" << evals << " gmin=" << fixed << setprecision(6) << gmin;
            if (broken) {
                cout << "  BROKEN at n=" << bestD.n << "\n  w=[";
                for (int i = 0; i < bestD.n; ++i) cout << (int)bestW[i] << (i+1<bestD.n?",":"");
                cout << "]\n  arcs: ";
                for (int i = 0; i < bestD.n; ++i)
                    for (int j = 0; j < bestD.n; ++j)
                        if (bestD.has_arc(i, j)) cout << "(" << i << "," << j << ") ";
                cout << "\n";
            } else cout << "  SURVIVED!\n";
        }
    }
    return 0;
}
