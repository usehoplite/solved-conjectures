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

double eval_univ_tourn(const Digraph& D, const vector<int>& w) {
    int n = D.n, W = 0;
    for (int x : w) W += x;
    if (W == 0) return 1.0;
    uint32_t full = (1u << n) - 1u;
    double best_v = -1.0;
    for (int v = 0; v < n; ++v) {
        uint32_t H = full & ~(D.out[v] | (1u << v));
        if (H == 0) return 1.0;
        int WH = 0;
        for (int i = 0; i < n; ++i) if ((H >> i) & 1u) WH += w[i];
        uint32_t kings = get_kings(D, H);
        double worst = 2.0;
        while (kings) {
            int q = __builtin_ctz(kings); kings &= kings - 1;
            if (cov_w_int(D, H, q, w) * 2 >= WH) {
                double cD = (double)cov_w_int(D, full, q, w) / W;
                worst = min(worst, cD);
            }
        }
        best_v = max(best_v, worst);
    }
    return best_v;
}

int main() {
    mt19937_64 rng(2026120433ULL);
    for (int n : {5, 6, 7, 8}) {
        double gmin = 1.0;
        Digraph bestD; vector<int> bestW;
        bool found = false;
        int restarts = (n <= 7 ? 300 : 150);
        for (int r = 0; r < restarts && !found; ++r) {
            Digraph D(n);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) D.set_arc(i, j, true); else D.set_arc(j, i, true);
            vector<int> w(n);
            for (int i = 0; i < n; ++i) w[i] = (r % 2 == 0) ? (rng() % 10) : ((rng() % 3 == 0) ? (rng() % 10 + 1) : 0);
            int sw = 0; for (int x : w) sw += x; if (sw == 0) w[0] = 1;
            double cur = eval_univ_tourn(D, w);
            if (cur < gmin) { gmin = cur; bestD = D; bestW = w; }
            if (gmin < 0.5 - 1e-9) { found = true; break; }
            double temp = 0.03;
            for (int s = 0; s < 500; ++s) {
                Digraph nD = D; vector<int> nw = w;
                if (rng() & 1) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v) { bool h = nD.has_arc(u, v); nD.set_arc(u, v, !h); nD.set_arc(v, u, h); }
                } else {
                    int u = rng() % n;
                    nw[u] = max(0, min(20, nw[u] + (int)(rng() % 7) - 3));
                    int sw2 = 0; for (int x : nw) sw2 += x; if (sw2 == 0) nw[u] = 1;
                }
                double nxt = eval_univ_tourn(nD, nw);
                if (nxt < cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt)/temp)) {
                    D = nD; w = nw; cur = nxt;
                    if (cur < gmin) {
                        gmin = cur; bestD = D; bestW = w;
                        if (gmin < 0.5 - 1e-9) { found = true; break; }
                    }
                }
                temp *= 0.994;
            }
        }
        cout << "n=" << n << ": gmin=" << fixed << setprecision(6) << gmin << (found ? " FOUND!" : " not found") << "\n";
        if (found) {
            cout << "  w = ["; for (int i=0;i<n;++i) cout<<bestW[i]<<(i+1<n?",":""); cout << "]\n  arcs = [";
            bool first = true;
            for (int i=0;i<n;++i) for (int j=0;j<n;++j) if (bestD.has_arc(i,j)) {
                if (!first) cout << ","; first = false;
                cout << "(" << i << "," << j << ")";
            }
            cout << "]\n";
            break;
        }
    }
    return 0;
}
