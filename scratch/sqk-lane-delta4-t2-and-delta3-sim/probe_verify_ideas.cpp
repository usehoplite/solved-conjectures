#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>
#include <iomanip>

using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

// Check max_w Phi_loc(w) on oriented source-free delta^+ >= 2, Delta^- <= 4
// specifically when a_1(w) = 1 (i.e. w not in N^+(S(w)))!
double max_phi_loc_a1(const Digraph& D) {
    int n = D.n;
    vector<uint64_t> R(n, 0);
    for (int s = 0; s < n; ++s) {
        uint64_t forb = D.in[s] | (1ULL << s);
        for (int v = 0; v < n; ++v) {
            if ((forb >> v) & 1ULL) continue;
            uint64_t Npv = D.out[v] | (1ULL << v);
            if ((D.in[s] & ~Npv) == 0) R[s] |= (1ULL << v);
        }
    }
    double mx = -1e9;
    for (int w = 0; w < n; ++w) {
        // Check a_1(w) == 1: no s in N^-(w) has w in R[s]
        bool a1_is_1 = true;
        uint64_t in_w = D.in[w];
        uint64_t U = 0;
        double inc = 0.0;
        while (in_w) {
            int s = __builtin_ctzll(in_w); in_w &= in_w - 1;
            if ((R[s] >> w) & 1ULL) a1_is_1 = false;
            U |= R[s];
            int ds_in = __builtin_popcountll(D.in[s]);
            int rs = __builtin_popcountll(R[s]);
            int ds_out = __builtin_popcountll(D.out[s]);
            if (rs > ds_in) inc += (double)(rs - ds_in) / ds_out;
        }
        if (!a1_is_1) continue;
        int dw_in = __builtin_popcountll(D.in[w]);
        int rw = __builtin_popcountll(R[w]);
        int fw = __builtin_popcountll(U & ~(D.in[w] | (1ULL << w)));
        double fin = min(0, rw - dw_in) - fw + inc;
        mx = max(mx, fin);
    }
    return mx;
}

uint64_t dag_out_kernel(const Digraph& D, uint64_t M) {
    uint64_t K = 0, rem = M;
    while (rem) {
        uint64_t srcs = 0, t = rem;
        while (t) {
            int u = __builtin_ctzll(t); t &= t - 1;
            if ((D.in[u] & rem) == 0) srcs |= (1ULL << u);
        }
        K |= srcs;
        uint64_t del = srcs;
        t = srcs;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; del |= D.out[u]; }
        rem &= ~del;
    }
    return K;
}

int main() {
    mt19937 rng(2026);
    // 1. Test max_phi_loc_a1 on delta^+ >= 2, Delta^- <= 4 (d^- >= 1!)
    double gmax = -1e9;
    for (int n : {8, 10, 12, 16, 20}) {
        for (int rep = 0; rep < 25; ++rep) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) { D.add_arc(i, (i+1)%n); D.add_arc(i, (i+2)%n); }
            double cur = max_phi_loc_a1(D);
            gmax = max(gmax, cur);
            double temp = 1.0;
            for (int st = 0; st < 2000; ++st) {
                temp *= 0.998;
                int mv = rng() % 3, u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph cand = D; bool ch = false;
                if (mv == 0 && !cand.has_arc(u, v) && !cand.has_arc(v, u) && __builtin_popcountll(cand.in[v]) < 4) { cand.add_arc(u, v); ch = true; }
                else if (mv == 1 && cand.has_arc(u, v) && __builtin_popcountll(cand.out[u]) > 2 && __builtin_popcountll(cand.in[v]) > 1) { cand.rem_arc(u, v); ch = true; }
                else if (mv == 2 && cand.has_arc(u, v) && __builtin_popcountll(cand.in[v]) > 1) {
                    int w = rng() % n;
                    if (w != u && w != v && !cand.has_arc(u, w) && !cand.has_arc(w, u) && __builtin_popcountll(cand.in[w]) < 4) {
                        cand.rem_arc(u, v); cand.add_arc(u, w); ch = true;
                    }
                }
                if (!ch) continue;
                double nxt = max_phi_loc_a1(cand);
                if (nxt >= cur || exp((nxt - cur) / max(temp, 1e-3)) > (double)rng() / rng.max()) {
                    D = cand; cur = nxt; gmax = max(gmax, cur);
                }
            }
        }
    }
    cout << "Part 1 (delta^+>=2, Delta^-<=4, a1=1): global max Phi_loc = " << fixed << setprecision(4) << gmax << "\n";

    // 2. Test |Q1| + |Q2| <= n for Universal OKP 1-Cover Q1 (for A1) and Q2 (for A2) on 2-acyclic sf digraphs!
    int tot = 0, fail_sz = 0, max_diff = -1e9;
    for (int tr = 0; tr < 3000; ++tr) {
        int n = 5 + (tr % 11);
        int k = 1 + rng() % (n - 1);
        Digraph D(n);
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j) if (rng() % 2) D.add_arc(i, j);
        for (int i = k; i < n; ++i)
            for (int j = i + 1; j < n; ++j) if (rng() % 2) D.add_arc(i, j);
        for (int i = 0; i < k; ++i)
            for (int j = k; j < n; ++j) {
                int r = rng() % 3;
                if (r == 0) D.add_arc(i, j);
                else if (r == 1) D.add_arc(j, i);
            }
        bool sf = true;
        for (int v = 0; v < n; ++v) if (D.in[v] == 0) sf = false;
        if (!sf) continue;
        uint64_t full = (1ULL << n) - 1;
        uint64_t A1 = (1ULL << k) - 1, A2 = full ^ A1;
        auto okp_1cov = [&](uint64_t C) {
            uint64_t NpC = C;
            for (int u = 0; u < n; ++u) if ((C >> u) & 1ULL) NpC |= D.out[u];
            uint64_t W = full & ~NpC;
            uint64_t QW = dag_out_kernel(D, W);
            uint64_t NpQW = 0;
            for (int u = 0; u < n; ++u) if ((QW >> u) & 1ULL) NpQW |= D.out[u];
            uint64_t K = dag_out_kernel(D, C & ~NpQW);
            return QW | K;
        };
        uint64_t Q1 = okp_1cov(A1), Q2 = okp_1cov(A2);
        int diff = __builtin_popcountll(Q1) + __builtin_popcountll(Q2) - n;
        tot++;
        max_diff = max(max_diff, diff);
        if (diff > 0) fail_sz++;
    }
    cout << "Part 2 (2-acyclic sf, n=5..15): |Q1|+|Q2|>n fails = " << fail_sz << "/" << tot
         << ", max(|Q1|+|Q2|-n) = " << max_diff << "\n";
    return 0;
}
