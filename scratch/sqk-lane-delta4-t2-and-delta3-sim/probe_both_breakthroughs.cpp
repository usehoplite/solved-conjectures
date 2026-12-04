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

// Part 1: Local discharging for delta^- >= 2, Delta^- <= 4
double max_local_discharge(const Digraph& D) {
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
        int fw = __builtin_popcountll(U & ~(D.in[w] | (1ULL << w)));
        double fin = min(0, rw - dw_in) - fw + inc;
        mx = max(mx, fin);
    }
    return mx;
}

// Part 2: Check if D[mask] has an out-kernel (independent set K <= mask with mask <= N^+[K])
bool has_out_kernel(const Digraph& D, uint64_t mask) {
    int n = D.n;
    vector<int> verts;
    for (int v = 0; v < n; ++v) if ((mask >> v) & 1ULL) verts.push_back(v);
    int m = (int)verts.size();
    auto dfs = [&](auto&& self, int idx, uint64_t K, uint64_t forb, uint64_t cov1) -> bool {
        if (cov1 == mask) return true;
        // Prune: check if remaining non-forbidden vertices can cover mask \ cov1
        uint64_t rem = mask & ~forb;
        uint64_t can = cov1;
        for (int i = idx; i < m; ++i) {
            int u = verts[i];
            if ((rem >> u) & 1ULL) can |= ((1ULL << u) | D.out[u]) & mask;
        }
        if (can != mask) return false;
        for (int i = idx; i < m; ++i) {
            int u = verts[i];
            if ((forb >> u) & 1ULL) continue;
            if (self(self, i + 1, K | (1ULL << u), forb | D.out[u] | D.in[u] | (1ULL << u),
                     cov1 | (((1ULL << u) | D.out[u]) & mask))) return true;
        }
        return false;
    };
    return dfs(dfs, 0, 0, 0, 0);
}

void enum_qks(const Digraph& D, vector<uint64_t>& qks) {
    qks.clear();
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    vector<uint64_t> adj_mask(n, 0), reach2(n, 0);
    for (int u = 0; u < n; ++u) {
        adj_mask[u] = D.out[u] | D.in[u] | (1ULL << u);
        uint64_t r1 = D.out[u] | (1ULL << u);
        uint64_t r2 = r1;
        for (int v = 0; v < n; ++v) if ((r1 >> v) & 1) r2 |= D.out[v];
        reach2[u] = r2;
    }
    auto dfs = [&](auto&& self, int start, uint64_t Q, uint64_t forb, uint64_t cov2) -> void {
        if (cov2 == full) qks.push_back(Q);
        uint64_t uncov = full & ~cov2;
        if (uncov) {
            uint64_t rem = (~forb) & full & ~((1ULL << start) - 1);
            uint64_t can = 0;
            for (int u = start; u < n; ++u) if ((rem >> u) & 1) can |= reach2[u];
            if ((uncov & can) != uncov) return;
        }
        for (int u = start; u < n; ++u) {
            if ((forb >> u) & 1) continue;
            self(self, u + 1, Q | (1ULL << u), forb | adj_mask[u], cov2 | reach2[u]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
}

int main() {
    mt19937 rng(2026);
    // 1. Test local discharging on delta^- >= 2, Delta^- <= 4
    double global_max_fin = -1e9;
    for (int n : {7, 9, 12, 15, 18}) {
        for (int rep = 0; rep < 20; ++rep) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) { D.add_arc(i, (i+1)%n); D.add_arc(i, (i+2)%n); }
            double cur = max_local_discharge(D);
            global_max_fin = max(global_max_fin, cur);
            double temp = 1.0;
            for (int st = 0; st < 1500; ++st) {
                temp *= 0.998;
                int mv = rng() % 3, u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph cand = D; bool ch = false;
                if (mv == 0 && !cand.has_arc(u, v) && !cand.has_arc(v, u) && __builtin_popcountll(cand.in[v]) < 4) { cand.add_arc(u, v); ch = true; }
                else if (mv == 1 && cand.has_arc(u, v) && __builtin_popcountll(cand.out[u]) > 1 && __builtin_popcountll(cand.in[v]) > 2) { cand.rem_arc(u, v); ch = true; }
                else if (mv == 2 && cand.has_arc(u, v) && __builtin_popcountll(cand.in[v]) > 2) {
                    int w = rng() % n;
                    if (w != u && w != v && !cand.has_arc(u, w) && !cand.has_arc(w, u) && __builtin_popcountll(cand.in[w]) < 4) {
                        cand.rem_arc(u, v); cand.add_arc(u, w); ch = true;
                    }
                }
                if (!ch) continue;
                double nxt = max_local_discharge(cand);
                if (nxt >= cur || exp((nxt - cur) / max(temp, 1e-3)) > (double)rng() / rng.max()) {
                    D = cand; cur = nxt;
                    global_max_fin = max(global_max_fin, cur);
                }
            }
        }
    }
    cout << "Part 1 (delta^->=2, Delta^-<=4): global_max_fin = " << fixed << setprecision(4) << global_max_fin << "\n";

    // 2. Test: Does every 2-acyclic source-free digraph have a QK Q1 s.t. D - Q1 has an out-kernel?
    int fail_2a = 0, tot_2a = 0;
    for (int tr = 0; tr < 300; ++tr) {
        int n = 6 + (tr % 8);
        int k = 1 + rng() % (n - 1);
        Digraph D(n);
        // Random 2-acyclic: A0 = {0..k-1} (only i->j for i<j), A1 = {k..n-1} (only i->j for i<j), plus random cross arcs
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
        vector<uint64_t> qks;
        enum_qks(D, qks);
        uint64_t full = (1ULL << n) - 1;
        bool ok = false;
        for (uint64_t Q : qks) {
            if (has_out_kernel(D, full & ~Q)) { ok = true; break; }
        }
        tot_2a++;
        if (!ok) fail_2a++;
    }
    cout << "Part 2 (random 2-acyclic sf, n=6..13): QK-with-OK-complement fails = " << fail_2a << "/" << tot_2a << "\n";

    // 3. Test C_9(1,4,6) for QK-with-OK-complement
    {
        Digraph D(9);
        for (int u = 0; u < 9; ++u) for (int d : {1, 4, 6}) D.add_arc(u, (u + d) % 9);
        vector<uint64_t> qks;
        enum_qks(D, qks);
        uint64_t full = (1ULL << 9) - 1;
        int ok_cnt = 0;
        for (uint64_t Q : qks) if (has_out_kernel(D, full & ~Q)) ok_cnt++;
        cout << "C_9(1,4,6): QK-with-OK-complement count = " << ok_cnt << "/" << qks.size() << "\n";
    }
    return 0;
}
