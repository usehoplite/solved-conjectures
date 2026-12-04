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

double pivot_best_lift(const Digraph& D, int v, const vector<int>& w, int W) {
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
// 0: exists v in supp(w) that succeeds
// 1: exists v in N+[k*] (k* = max-cov king of D) that succeeds
// 2: v in N+(k*) minimizing w(N+[v] cap N+(k*)) - w(N+[v] cap C) (if C empty, v=k*)
// 3: v in N+(k*) maximizing w(N+[v] cap C) (if C empty, v=k*)
// 4: v in N+(k*) minimizing w(N+[v] cap N+(k*)) (if C empty, v=k*)
// 5: v in N+(k*) minimizing |N+[v] cap N+(k*)| (if C empty, v=k*)
// 6: v in N+(k*) maximizing |N+[v] cap C| (if C empty, v=k*)
// 7: exists v in N+(k*) such that k* ITSELF is a >=1/2-king of H_v! (if C empty, v=k*)
double eval_rule(const Digraph& D, const vector<int>& w, int rid) {
    int n = D.n, W = 0;
    for (int x : w) W += x;
    if (W == 0) return 1.0;
    uint32_t full = (1u << n) - 1u;

    if (rid == 0) {
        double best = -1.0;
        for (int v = 0; v < n; ++v) if (w[v] > 0) best = max(best, pivot_best_lift(D, v, w, W));
        return best;
    }

    // Find k* = king of D maximizing w(N+[k*])
    uint32_t kings = get_kings(D, full);
    int kstar = -1, bestc = -1;
    uint32_t tk = kings;
    while (tk) {
        int u = __builtin_ctz(tk); tk &= tk - 1;
        int c = cov_w_int(D, full, u, w);
        if (c > bestc) { bestc = c; kstar = u; }
    }
    uint32_t A = D.out[kstar];
    uint32_t C = full & ~(A | (1u << kstar));
    if (C == 0) return 1.0; // v = k* gives H_{k*} = empty

    if (rid == 1) {
        double best = pivot_best_lift(D, kstar, w, W);
        uint32_t t = A;
        while (t) { int v = __builtin_ctz(t); t &= t - 1; best = max(best, pivot_best_lift(D, v, w, W)); }
        return best;
    }

    if (rid == 7) {
        // Check if ANY v in A keeps k* as a >=1/2-king of H_v
        uint32_t t = A;
        while (t) {
            int v = __builtin_ctz(t); t &= t - 1;
            uint32_t H = full & ~(D.out[v] | (1u << v));
            int WH = 0;
            for (int i = 0; i < n; ++i) if ((H >> i) & 1u) WH += w[i];
            if (cov_w_int(D, H, kstar, w) * 2 >= WH) {
                uint32_t hk = get_kings(D, H);
                if ((hk >> kstar) & 1u) return (double)bestc / W;
            }
        }
        return 0.0;
    }

    int bestk = 1e9;
    vector<int> key(n, 1e9);
    uint32_t t = A;
    while (t) {
        int v = __builtin_ctz(t); t &= t - 1;
        uint32_t npv = D.out[v] | (1u << v);
        if (rid == 2) key[v] = cov_w_int(D, A, v, w) - cov_w_int(D, C, v, w);
        else if (rid == 3) key[v] = -cov_w_int(D, C, v, w);
        else if (rid == 4) key[v] = cov_w_int(D, A, v, w);
        else if (rid == 5) key[v] = __builtin_popcount(npv & A);
        else if (rid == 6) key[v] = -__builtin_popcount(npv & C);
        bestk = min(bestk, key[v]);
    }
    double best = -1.0;
    t = A;
    while (t) {
        int v = __builtin_ctz(t); t &= t - 1;
        if (key[v] == bestk) best = max(best, pivot_best_lift(D, v, w, W));
    }
    return best;
}

int main() {
    mt19937_64 rng(314159265ULL);
    vector<string> names = {
        "R0: exists v in supp(w)",
        "R1: exists v in N+[k*]",
        "R2: v in N+(k*) min w(N+[v] cap A) - w(N+[v] cap C)",
        "R3: v in N+(k*) max w(N+[v] cap C)",
        "R4: v in N+(k*) min w(N+[v] cap A)",
        "R5: v in N+(k*) min |N+[v] cap A|",
        "R6: v in N+(k*) max |N+[v] cap C|",
        "R7: exists v in N+(k*) where k* ITSELF is >=1/2-king of H_v"
    };
    for (int rid = 0; rid < (int)names.size(); ++rid) {
        double gmin = 1.0;
        Digraph bestD; vector<int> bestW;
        bool broken = false;
        int evals = 0;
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
