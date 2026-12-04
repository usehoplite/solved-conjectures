#include <bits/stdc++.h>
using namespace std;

// Adversarial SA to find a king-free alpha<=2 digraph (n=5..16) with NO pair Q1, Q2 in Q(D) covering V!
struct Digraph {
    int n;
    uint32_t out[32], in[32], adj[32];
    void init(int n_) {
        n = n_;
        for (int i = 0; i < n; i++) out[i] = in[i] = adj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    bool is_alpha2() const {
        for (int i = 0; i < n; i++) {
            uint32_t non_i = ((1u << n) - 1) & ~adj[i] & ~(1u << i);
            uint32_t m = non_i & ~((1u << (i + 1)) - 1);
            while (m) {
                int j = __builtin_ctz(m); m &= m - 1;
                if (non_i & ~adj[j] & ~((1u << (j + 1)) - 1)) return false;
            }
        }
        return true;
    }
    uint32_t npp(int u) const {
        uint32_t r = out[u] | (1u << u), o = out[u];
        while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= out[v]; }
        return r;
    }
};

// Returns (num_kings, max_2qk_cover_size)
pair<int, int> eval_2cover(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t np[32], npl[32];
    int kings = 0;
    for (int u = 0; u < n; u++) {
        np[u] = D.npp(u);
        npl[u] = D.out[u] | (1u << u);
        if (np[u] == all) kings++;
    }
    vector<uint32_t> qks;
    for (int u = 0; u < n; u++) {
        if (np[u] == all) qks.push_back(npl[u]);
        uint32_t m = (all & ~D.adj[u]) & ~((1u << (u + 1)) - 1);
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((np[u] | np[v]) == all) qks.push_back(npl[u] | npl[v]);
        }
    }
    int best = 0;
    for (size_t i = 0; i < qks.size(); i++) {
        for (size_t j = i; j < qks.size(); j++) {
            int c = __builtin_popcount(qks[i] | qks[j]);
            if (c > best) best = c;
            if (best == n) return {kings, n};
        }
    }
    return {kings, best};
}

int main() {
    mt19937_64 rng(20261204);
    int found = 0;
    for (int trial = 0; trial < 300; trial++) {
        int n = 6 + (trial % 11); // n = 6..16
        bool digons = (trial % 2 == 1);
        Digraph D; D.init(n);
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            int r = rng() % (digons ? 3 : 2);
            if (r == 0) D.add_arc(i, j);
            else if (r == 1) D.add_arc(j, i);
            else { D.add_arc(i, j); D.add_arc(j, i); }
        }
        for (int k = 0; k < n * 4; k++) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            Digraph D2 = D;
            D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
            D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
            D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
            if (D2.is_alpha2()) D = D2;
        }
        auto [k0, c0] = eval_2cover(D);
        double cur_obj = 3.0 * k0 + c0; // minimize kings first, then max_2qk_cover_size
        for (int step = 0; step < 3000; step++) {
            double temp = 1.5 * pow(0.01, (double)step / 3000.0);
            Digraph D2 = D;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            int state = rng() % (digons ? 4 : 3);
            D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
            D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
            D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
            if (state == 1) D2.add_arc(u, v);
            else if (state == 2) D2.add_arc(v, u);
            else if (state == 3) { D2.add_arc(u, v); D2.add_arc(v, u); }
            if (!D2.is_alpha2()) continue;
            auto [k2, c2] = eval_2cover(D2);
            double nxt_obj = 3.0 * k2 + c2;
            if (nxt_obj <= cur_obj || ((double)rng() / rng.max()) < exp((cur_obj - nxt_obj) / temp)) {
                D = D2; k0 = k2; c0 = c2; cur_obj = nxt_obj;
            }
            if (k0 == 0 && c0 < n) {
                found++;
                cout << "FOUND KING-FREE ALPHA=2 WITHOUT 2-QK COVER! n=" << n << " digons=" << digons << " max_2cov=" << c0 << "/" << n << "\n";
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << ":";
                    for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                    cout << "\n";
                }
                break;
            }
        }
        if (found >= 2) break;
    }
    cout << "Done: found=" << found << "\n";
    return 0;
}
