#include <bits/stdc++.h>
using namespace std;

inline uint64_t compute_kings(int n, const uint64_t* adj, uint64_t M) {
    uint64_t kings = 0;
    uint64_t tmp = M;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint64_t reach = (1ULL << u) | (adj[u] & M);
        uint64_t out1 = adj[u] & M;
        while (out1) {
            int y = __builtin_ctzll(out1);
            out1 &= out1 - 1;
            reach |= (adj[y] & M);
        }
        if ((reach & M) == M) kings |= (1ULL << u);
    }
    return kings;
}

// Test purely combinatorial question first:
// Given a tournament T of size n and a non-empty subset G (say |G| = gsz),
// can we have for EVERY v in V(T): N^-(v) != empty AND King(T[N^-(v)]) cap G == empty?
// Wait: WITHOUT weight constraints, ANY subset G of size 1 with a 3-cycle of killers?
// Wait: if G = {0}, and 0 is NOT a sink, can 0 NEVER be a king of H_v for ANY v in N^+(0)?
// Let's test BOTH: (A) purely combinatorial (no weight constraint, just G non-empty),
// and (B) weighted (G = K_{1/2}(T, w)).
void test_combinatorial_no_weight(int n, int gsz) {
    mt19937_64 rng(12345 + n * 100 + gsz);
    uint64_t G = (1ULL << gsz) - 1ULL;
    uint64_t all_mask = (1ULL << n) - 1ULL;
    int best_succ = n + 1;
    vector<uint64_t> badj(n);

    for (int r = 0; r < 20; ++r) {
        vector<uint64_t> adj(n, 0);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (rng() & 1) adj[i] |= (1ULL << j);
                else adj[j] |= (1ULL << i);
        auto eval = [&]() {
            int succ = 0;
            for (int v = 0; v < n; ++v) {
                uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
                if (Hv == 0) { succ++; continue; }
                uint64_t K = compute_kings(n, adj.data(), Hv);
                if (K & G) succ++;
            }
            return succ;
        };
        int cur = eval();
        if (cur < best_succ) { best_succ = cur; badj = adj; }
        for (int it = 0; it < 10000 && best_succ > 0; ++it) {
            double temp = 1.0 * pow(0.01, (double)it / 10000.0);
            int u = rng() % n, v = rng() % (n - 1);
            if (v >= u) v++;
            adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            int nxt = eval();
            if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp(-(nxt-cur)/temp)) {
                cur = nxt;
                if (cur < best_succ) { best_succ = cur; badj = adj; }
            } else {
                adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            }
        }
        if (best_succ == 0) break;
    }
    cout << "[Pure Comb, no weights] n=" << n << " |G|=" << gsz << " min_succ=" << best_succ << endl;
}

// Now inspect the n=15 core=7 weighted SA run and print WHICH vertices succeed!
void inspect_n15_core7() {
    int n = 15, core = 7;
    mt19937_64 rng(7001);
    uint64_t all_mask = (1ULL << n) - 1ULL;
    vector<double> w(n, 0.0);
    for (int i = 0; i < core; ++i) w[i] = 1.0;

    int best_succ = n + 1;
    vector<uint64_t> badj(n);
    auto score = [&](const uint64_t* adj, int& succ_out) {
        vector<double> cov(n);
        for (int i = 0; i < n; ++i) {
            double c = w[i]; uint64_t m = adj[i];
            while (m) { int j = __builtin_ctzll(m); m &= m - 1; c += w[j]; }
            cov[i] = c / 7.0;
        }
        int succ = 0;
        double excess = 0.0;
        for (int v = 0; v < n; ++v) {
            uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
            double b = 0;
            if (Hv == 0) b = cov[v];
            else {
                uint64_t K = compute_kings(n, adj, Hv);
                while (K) { int u = __builtin_ctzll(K); K &= K - 1; if (cov[u] > b) b = cov[u]; }
            }
            if (b >= 0.5 - 1e-12) { succ++; excess += (b - 0.5); }
        }
        succ_out = succ;
        return (double)succ + 0.5 * excess;
    };

    for (int r = 0; r < 12; ++r) {
        vector<uint64_t> adj(n, 0);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (rng() & 1) adj[i] |= (1ULL << j);
                else adj[j] |= (1ULL << i);
        int cs; double cv = score(adj.data(), cs);
        if (cs < best_succ) { best_succ = cs; badj = adj; }
        for (int it = 0; it < 15000; ++it) {
            double temp = 1.5 * pow(0.02, (double)it / 15000.0);
            int u = rng() % n, v = rng() % (n - 1);
            if (v >= u) v++;
            adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            int ns; double nv = score(adj.data(), ns);
            if (nv <= cv || uniform_real_distribution<double>(0,1)(rng) < exp(-(nv-cv)/temp)) {
                cv = nv; cs = ns;
                if (cs < best_succ) { best_succ = cs; badj = adj; }
            } else {
                adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            }
        }
    }
    cout << "=== Inspecting n=15 core=7 best_succ=" << best_succ << " ===" << endl;
    for (int v = 0; v < n; ++v) {
        double c = w[v]; uint64_t m = badj[v];
        while (m) { int j = __builtin_ctzll(m); m &= m - 1; c += w[j]; }
        uint64_t Hv = all_mask & ~((1ULL << v) | badj[v]);
        uint64_t K = Hv ? compute_kings(n, badj.data(), Hv) : (1ULL << v);
        double bl = 0;
        uint64_t tmp = K;
        while (tmp) {
            int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
            double cu = w[u]; uint64_t mu = badj[u];
            while (mu) { int j = __builtin_ctzll(mu); mu &= mu - 1; cu += w[j]; }
            bl = max(bl, cu / 7.0);
        }
        if (bl >= 0.5 - 1e-12 || c >= 3.5) {
            cout << "  v=" << v << " w=" << w[v] << " cov=" << c << "/7"
                 << " |Hv|=" << __builtin_popcountll(Hv)
                 << " bl=" << bl << (bl >= 0.5 ? " [SUCC]" : " [FAIL]") << endl;
        }
    }
}

int main() {
    test_combinatorial_no_weight(6, 1);
    test_combinatorial_no_weight(8, 1);
    test_combinatorial_no_weight(10, 2);
    test_combinatorial_no_weight(12, 3);
    test_combinatorial_no_weight(15, 5);
    inspect_n15_core7();
    return 0;
}
