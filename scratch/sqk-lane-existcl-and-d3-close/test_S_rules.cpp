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

double pivot_best_lift_semi(const Digraph& D, int v, const vector<int>& w, int W) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t H = full & ~(D.out[v] | (1u << v));
    if (H == 0) return 1.0;
    int WH = 0;
    for (int i = 0; i < D.n; ++i) if ((H >> i) & 1u) WH += w[i];
    uint32_t kings = get_kings(D, H);
    double best = -1.0;
    while (kings) {
        int q = __builtin_ctz(kings); kings &= kings - 1;
        if (cov_w_int(D, H, q, w) * 2 >= WH) {
            double cD = (double)cov_w_int(D, full, q, w) / W;
            if (cD > best) best = cD;
        }
    }
    return best;
}

// Rules:
// 0: exists v in S that succeeds!
// 1: min_{v in S} w(N+[v] cap S) (best tie)
// 2: min_{v in S} |N+[v] cap S| (best tie)
// 3: min_{v in S} |N+[v] cap S| (worst tie)
// 4: min_{v in V} w(N+[v] cap S) (best tie)
// 5: min_{v in V} |N+[v] cap S| (best tie)
// 6: max_{v in S} w(N-(v) cap S) (best tie)
double eval_rule(const Digraph& D, const vector<int>& w, int rid) {
    int n = D.n, W = 0;
    for (int x : w) W += x;
    if (W == 0) return 1.0;
    uint32_t full = (1u << n) - 1u;
    uint32_t S = 0;
    for (int v = 0; v < n; ++v) if (cov_w_int(D, full, v, w) * 2 >= W) S |= (1u << v);
    if (S == 0) return 0.0;

    if (rid == 0) {
        double best = -1.0;
        for (int v = 0; v < n; ++v) if ((S >> v) & 1u) best = max(best, pivot_best_lift_semi(D, v, w, W));
        return best;
    }

    uint32_t pool = (rid == 4 || rid == 5) ? full : S;
    vector<int> key(n, 1e9);
    int bestk = 1e9;
    for (int v = 0; v < n; ++v) if ((pool >> v) & 1u) {
        if (rid == 1 || rid == 4) key[v] = cov_w_int(D, S, v, w);
        else if (rid == 2 || rid == 3 || rid == 5) key[v] = __builtin_popcount((D.out[v] | (1u << v)) & S);
        else if (rid == 6) {
            uint32_t nm = D.in[v] & S;
            int s = 0; while (nm) { int x = __builtin_ctz(nm); nm &= nm - 1; s += w[x]; }
            key[v] = -s;
        }
        bestk = min(bestk, key[v]);
    }
    bool worst_tie = (rid == 3);
    double res = worst_tie ? 2.0 : -1.0;
    for (int v = 0; v < n; ++v) if (((pool >> v) & 1u) && key[v] == bestk) {
        double lv = pivot_best_lift_semi(D, v, w, W);
        res = worst_tie ? min(res, lv) : max(res, lv);
    }
    return res;
}

int main() {
    mt19937_64 rng(555666777ULL);
    vector<string> names = {
        "S0: exists v in S",
        "S1: min_{v in S} w(N+[v] cap S) [best tie]",
        "S2: min_{v in S} |N+[v] cap S| [best tie]",
        "S3: min_{v in S} |N+[v] cap S| [worst tie]",
        "S4: min_{v in V} w(N+[v] cap S) [best tie]",
        "S5: min_{v in V} |N+[v] cap S| [best tie]",
        "S6: max_{v in S} w(N-(v) cap S) [best tie]"
    };
    for (int rid = 0; rid < (int)names.size(); ++rid) {
        double gmin = 1.0;
        Digraph bestD; vector<int> bestW;
        bool broken = false;
        int evals = 0;
        for (int n : {5, 6, 7, 8, 9, 10, 11}) {
            if (broken) break;
            for (int r = 0; r < 100 && !broken; ++r) {
                Digraph D(n);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() & 1) D.set_arc(i, j, true); else D.set_arc(j, i, true);
                vector<int> w(n);
                for (int i = 0; i < n; ++i) w[i] = (r % 2 == 0) ? (rng() % 10) : ((rng() % 3 == 0) ? (rng() % 15 + 1) : 0);
                int sw = 0; for (int x : w) sw += x; if (sw == 0) w[0] = 1;
                double cur = eval_rule(D, w, rid); evals++;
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
                    double nxt = eval_rule(nD, nw, rid); evals++;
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
        cout << names[rid] << ": evals=" << evals << " gmin=" << fixed << setprecision(5) << gmin
             << (broken ? (" BROKEN n=" + to_string(bestD.n)) : " SURVIVED!") << "\n";
    }
    return 0;
}
