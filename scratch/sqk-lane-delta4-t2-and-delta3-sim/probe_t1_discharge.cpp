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

// Compute max_w final(w) where:
//   R(s) = {v : s in S(v)} = {v not in N^-[s] : N^-(s) <= N^+[v]}
//   F(w) = (U_{s in N^-(w)} R(s)) \ N^-[w]
//   final(w) = min(0, |R(w)| - d^-(w)) - |F(w)| + sum_{s in N^-(w)} max(0, |R(s)| - d^-(s)) / d^+(s)
double max_local_discharge(const Digraph& D, int& worst_w, double& worst_sum) {
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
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
    worst_w = -1;
    worst_sum = 0;
    for (int w = 0; w < n; ++w) {
        int dw_in = __builtin_popcountll(D.in[w]);
        int rw = __builtin_popcountll(R[w]);
        uint64_t U = 0;
        double inc = 0.0;
        uint64_t in_w = D.in[w];
        while (in_w) {
            int s = __builtin_ctzll(in_w); in_w &= in_w - 1;
            U |= R[s];
            int ds_in = __builtin_popcountll(D.in[s]);
            int rs = __builtin_popcountll(R[s]);
            int ds_out = __builtin_popcountll(D.out[s]);
            if (rs > ds_in) inc += (double)(rs - ds_in) / ds_out;
        }
        uint64_t Fw = U & ~(D.in[w] | (1ULL << w));
        int fw = __builtin_popcountll(Fw);
        double fin = min(0, rw - dw_in) - fw + inc;
        worst_sum += (rw - dw_in - fw);
        if (fin > mx) { mx = fin; worst_w = w; }
    }
    return mx;
}

int main() {
    mt19937 rng(2026);
    double global_max_fin = -1e9;
    double global_max_sum = -1e9;
    int pos_fin_hits = 0;
    Digraph ex_D;
    int ex_w = -1;

    for (int n : {6, 8, 10, 12, 15, 18, 24}) {
        for (int rep = 0; rep < 20; ++rep) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            for (int e = 0; e < 3 * n; ++e) {
                int u = rng() % n, v = rng() % n;
                if (u == v || D.has_arc(u, v) || D.has_arc(v, u) || __builtin_popcountll(D.in[v]) >= 4) continue;
                D.add_arc(u, v);
            }
            int ww; double ws;
            double cur = max_local_discharge(D, ww, ws);
            double temp = 1.0;
            for (int st = 0; st < 1500; ++st) {
                temp *= 0.998;
                int mv = rng() % 3;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph cand = D;
                bool ch = false;
                if (mv == 0 && !cand.has_arc(u, v) && !cand.has_arc(v, u) && __builtin_popcountll(cand.in[v]) < 4) {
                    cand.add_arc(u, v); ch = true;
                } else if (mv == 1 && cand.has_arc(u, v) && __builtin_popcountll(cand.out[u]) > 1 && __builtin_popcountll(cand.in[v]) > 1) {
                    cand.rem_arc(u, v); ch = true;
                } else if (mv == 2 && cand.has_arc(u, v) && __builtin_popcountll(cand.in[v]) > 1) {
                    int w = rng() % n;
                    if (w != u && w != v && !cand.has_arc(u, w) && !cand.has_arc(w, u) && __builtin_popcountll(cand.in[w]) < 4) {
                        cand.rem_arc(u, v); cand.add_arc(u, w); ch = true;
                    }
                }
                if (!ch) continue;
                int nww; double nws;
                double nxt = max_local_discharge(cand, nww, nws);
                if (nxt >= cur || exp((nxt - cur) / max(temp, 1e-3)) > (double)rng() / rng.max()) {
                    D = cand; cur = nxt; ww = nww; ws = nws;
                    if (ws > global_max_sum) global_max_sum = ws;
                    if (cur > global_max_fin) {
                        global_max_fin = cur;
                        ex_D = D; ex_w = ww;
                    }
                    if (cur > 1e-9) pos_fin_hits++;
                }
            }
        }
    }
    cout << fixed << setprecision(4)
         << "global_max_fin = " << global_max_fin << " (pos_hits=" << pos_fin_hits << ")"
         << ", global_max_sum = " << global_max_sum << "\n";
    if (global_max_fin > 1e-9) {
        cout << "Example with fin > 0 at n=" << ex_D.n << ", w=" << ex_w
             << " (d-=" << __builtin_popcountll(ex_D.in[ex_w]) << "):\n";
        int n = ex_D.n;
        vector<uint64_t> R(n, 0);
        for (int s = 0; s < n; ++s) {
            uint64_t forb = ex_D.in[s] | (1ULL << s);
            for (int v = 0; v < n; ++v) {
                if ((forb >> v) & 1ULL) continue;
                uint64_t Npv = ex_D.out[v] | (1ULL << v);
                if ((ex_D.in[s] & ~Npv) == 0) R[s] |= (1ULL << v);
            }
        }
        uint64_t U = 0;
        for (int s = 0; s < n; ++s) if (ex_D.has_arc(s, ex_w)) {
            U |= R[s];
            cout << "  in-nb s=" << s << ": d-=" << __builtin_popcountll(ex_D.in[s])
                 << ", d+=" << __builtin_popcountll(ex_D.out[s])
                 << ", |R(s)|=" << __builtin_popcountll(R[s]) << "\n";
        }
        uint64_t Fw = U & ~(ex_D.in[ex_w] | (1ULL << ex_w));
        cout << "  w: d-=" << __builtin_popcountll(ex_D.in[ex_w])
             << ", |R(w)|=" << __builtin_popcountll(R[ex_w])
             << ", |U|=" << __builtin_popcountll(U)
             << ", |F(w)|=" << __builtin_popcountll(Fw) << "\n";
    }
    return 0;
}
