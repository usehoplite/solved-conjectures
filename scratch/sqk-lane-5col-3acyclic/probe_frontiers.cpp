#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    int col[20];
    uint32_t full;
    Digraph(int n_ = 0) : n(n_), full((1u << n_) - 1u) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(col, 0, sizeof(col));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline uint32_t closed_out(uint32_t S) const {
        uint32_t r = S, m = S;
        while (m) { int v = __builtin_ctz(m); r |= out[v]; m &= m - 1; }
        return r;
    }
    // Check if D[mask] has an out-kernel
    bool has_out_kernel(uint32_t mask) const {
        if (mask == 0) return true;
        int verts[20], k = 0;
        for (int i = 0; i < n; i++) if ((mask >> i) & 1u) verts[k++] = i;
        bool found = false;
        auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
            if (found) return;
            if (idx == k) {
                if ((closed_out(cur) & mask) == mask) found = true;
                return;
            }
            int v = verts[idx];
            if (!((forbid >> v) & 1u))
                self(self, idx + 1, cur | (1u << v), forbid | out[v] | in[v] | (1u << v));
            if (!found) self(self, idx + 1, cur, forbid);
        };
        dfs(dfs, 0, 0, 0);
        return found;
    }
    // Check if D[mask] is OKP (every induced subdigraph has an out-kernel)
    // Wait: for small |mask| <= 12, we can DP over all submasks!
    // Actually faster: compute is_okp[sub] for all submasks of full when n <= 12!
};

// Check max weight of an OKP subset of D (for n <= 14) using minimax over OKP subsets!
// Wait: we want to know if there exists w in Delta(V) such that EVERY OKP subset A has w(A) < 1/2!
// Equivalently: fractional chromatic number into OKP sets > 2!
// Let's compute ALL maximal OKP subsets of D (for n <= 13) and run minimax_cover!
pair<double, vector<double>> minimax_cover(int n, const vector<uint32_t>& covs, int iters = 300) {
    vector<uint32_t> uniq = covs;
    sort(uniq.begin(), uniq.end());
    uniq.erase(unique(uniq.begin(), uniq.end()), uniq.end());
    int m = (int)uniq.size();
    vector<double> w(n, 1.0 / n), best_w = w;
    double best_val = 1.0;
    for (int t = 1; t <= iters; t++) {
        double mx = -1.0; int best_j = 0;
        for (int j = 0; j < m; j++) {
            double s = 0.0; uint32_t mask = uniq[j];
            while (mask) { int v = __builtin_ctz(mask); s += w[v]; mask &= mask - 1; }
            if (s > mx) { mx = s; best_j = j; }
        }
        if (mx < best_val) { best_val = mx; best_w = w; }
        double eta = 2.0 / sqrt((double)t);
        uint32_t mask = uniq[best_j];
        double sum_w = 0.0;
        for (int i = 0; i < n; i++) {
            if ((mask >> i) & 1u) w[i] *= exp(-eta);
            sum_w += w[i];
        }
        for (int i = 0; i < n; i++) w[i] /= sum_w;
    }
    return {best_val, best_w};
}

double min_max_okp_weight(const Digraph& D) {
    int n = D.n;
    int N = 1 << n;
    vector<uint8_t> okp(N, 0);
    okp[0] = 1;
    for (int mask = 1; mask < N; mask++) {
        // First check all proper submasks obtained by removing 1 bit
        bool sub_ok = true;
        int m = mask;
        while (m) {
            int b = m & -m;
            if (!okp[mask ^ b]) { sub_ok = false; break; }
            m ^= b;
        }
        if (!sub_ok) continue;
        if (D.has_out_kernel(mask)) okp[mask] = 1;
    }
    // Collect maximal OKP subsets
    vector<uint32_t> max_okp;
    for (int mask = 1; mask < N; mask++) {
        if (!okp[mask]) continue;
        bool is_max = true;
        for (int i = 0; i < n; i++) {
            if (!((mask >> i) & 1) && okp[mask | (1 << i)]) { is_max = false; break; }
        }
        if (is_max) max_okp.push_back(mask);
    }
    return minimax_cover(n, max_okp, 300).first;
}

int main() {
    mt19937 rng(314159);

    cout << "=== 1. Testing min_w max_{A OKP} w(A) on 5-colorable oriented digraphs (n=8..12) ===\n";
    for (int n : {8, 9, 10, 11, 12}) {
        double best = 1.0;
        Digraph best_D(n);
        for (int trial = 0; trial < 20; trial++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) D.col[i] = i % 5;
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if (D.col[u] == D.col[v]) continue;
                    int r = rng() % 3;
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                }
            double cur = min_max_okp_weight(D);
            for (int s = 0; s < 200; s++) {
                Digraph cand = D;
                int u = rng() % n, v = rng() % n;
                if (u == v || cand.col[u] == cand.col[v]) continue;
                cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                int op = rng() % 3;
                if (op == 0) cand.add_arc(u, v);
                else if (op == 1) cand.add_arc(v, u);
                double nv = min_max_okp_weight(cand);
                double temp = 0.03 * (1.0 - (double)s / 200.0) + 0.002;
                if (nv <= cur || exp((cur - nv) / temp) > (double)rng() / rng.max()) {
                    D = cand; cur = nv;
                    if (cur < best) { best = cur; best_D = D; }
                }
            }
        }
        cout << "5-col n=" << n << " min max-OKP-weight=" << fixed << setprecision(4) << best << "\n" << flush;
        if (best < 0.495) {
            cout << "  !!! FOUND 5-COL WITH MAX OKP WEIGHT < 1/2 !!!\n  arcs:";
            for (int u = 0; u < n; u++)
                for (int v = 0; v < n; v++)
                    if ((best_D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
            cout << "\n" << flush;
        }
    }
    return 0;
}
