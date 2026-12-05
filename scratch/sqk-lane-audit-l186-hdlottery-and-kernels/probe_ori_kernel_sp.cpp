#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
};

static bool is_sc(const Digraph& g) {
    uint32_t full = (1u << g.n) - 1u;
    uint32_t vis = 1u, q = 1u;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nx = g.out[u] & ~vis; vis |= nx; q |= nx; }
    if (vis != full) return false;
    vis = 1u; q = 1u;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nx = g.in[u] & ~vis; vis |= nx; q |= nx; }
    return vis == full;
}

static void find_all_qks(const Digraph& g, vector<uint32_t>& qks, vector<uint32_t>& nplus) {
    qks.clear(); nplus.clear();
    int n = g.n;
    uint32_t full = (1u << n) - 1u;
    auto dfs = [&](auto& self, int idx, uint32_t cur, uint32_t forb, uint32_t o1) -> void {
        if (idx == n) {
            if (!cur) return;
            uint32_t reach = cur | o1, r = o1;
            while (r) { int u = __builtin_ctz(r); r &= r - 1; reach |= g.out[u]; }
            if (reach == full) { qks.push_back(cur); nplus.push_back(o1); }
            return;
        }
        self(self, idx + 1, cur, forb, o1);
        if (!((forb >> idx) & 1u)) {
            self(self, idx + 1, cur | (1u << idx), forb | g.out[idx] | g.in[idx] | (1u << idx), o1 | g.out[idx]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
}

static bool has_strong_p(int n, const vector<uint32_t>& qks, const vector<uint32_t>& nplus) {
    uint32_t full = (1u << n) - 1u;
    int m = (int)qks.size();
    for (int i = 0; i < m; ++i) {
        uint32_t c1 = qks[i] | nplus[i];
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0 && (c1 | qks[j] | nplus[j]) == full) return true;
        }
    }
    return false;
}

static bool has_disj_qk_pair(const vector<uint32_t>& qks) {
    int m = (int)qks.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0) return true;
    return false;
}

int main() {
    mt19937_64 rng(191186ULL);
    vector<uint32_t> qks, nplus;
    int qr7[3] = {1, 2, 4};

    // Test ORIENTED kernel-bearing SC digraphs with H = P7 and |K| in {2, 3, 4, 5, 6, 7}
    // and ALSO arbitrary digons with H = P7 and |K| in {2..7}
    for (int ori = 1; ori >= 0; --ori) {
        cout << "=== H = P7, oriented=" << ori << " ===\n";
        for (int ksz = 2; ksz <= 7; ++ksz) {
            int n = 7 + ksz;
            int tested = 0, no_disj_k = 0, non_sp = 0, no_disj_pair = 0;
            int trials = 15000;
            for (int tr = 0; tr < trials; ++tr) {
                Digraph g{};
                g.n = n;
                for (int u = 0; u < 7; ++u)
                    for (int d : qr7) {
                        int v = (u + d) % 7;
                        g.out[u] |= (1u << v); g.in[v] |= (1u << u);
                    }
                // Ensure K is out-kernel of D
                for (int u = 0; u < 7; ++u) {
                    int k = 7 + (int)(rng() % ksz);
                    g.out[k] |= (1u << u); g.in[u] |= (1u << k);
                }
                // Ensure every k in K has >=1 in-neighbor in H (sparse!)
                for (int k = 7; k < n; ++k) {
                    int u = (int)(rng() % 7);
                    if (ori && ((g.out[k] >> u) & 1u)) {
                        for (int t = 0; t < 10; ++t) {
                            int u2 = (int)(rng() % 7);
                            if (!((g.out[k] >> u2) & 1u)) { u = u2; break; }
                        }
                    }
                    if (!ori || !((g.out[k] >> u) & 1u)) {
                        g.out[u] |= (1u << k); g.in[k] |= (1u << u);
                    }
                }
                // Sparse extra arcs
                double pKH = (rng() % 100) / 300.0;
                double pHK = (rng() % 100) / 500.0;
                for (int k = 7; k < n; ++k) {
                    for (int u = 0; u < 7; ++u) {
                        if (!((g.out[k] >> u) & 1u) && (!ori || !((g.out[u] >> k) & 1u))) {
                            if ((rng() % 10000) / 10000.0 < pKH) { g.out[k] |= (1u << u); g.in[u] |= (1u << k); }
                        }
                        if (!((g.out[u] >> k) & 1u) && (!ori || !((g.out[k] >> u) & 1u))) {
                            if ((rng() % 10000) / 10000.0 < pHK) { g.out[u] |= (1u << k); g.in[k] |= (1u << u); }
                        }
                    }
                }
                if (!is_sc(g)) continue;
                uint32_t kmask = ((1u << n) - 1u) ^ ((1u << 7) - 1u);
                uint32_t kreach = kmask;
                for (int k = 7; k < n; ++k) kreach |= g.out[k];
                if (kreach != ((1u << n) - 1u)) continue;
                tested++;
                find_all_qks(g, qks, nplus);
                bool has_disj_k = false;
                for (uint32_t q : qks) if ((q & kmask) == 0) { has_disj_k = true; break; }
                if (!has_disj_k) {
                    no_disj_k++;
                    if (!has_strong_p(n, qks, nplus)) {
                        non_sp++;
                        if (!has_disj_qk_pair(qks)) no_disj_pair++;
                        if (non_sp == 1) {
                            cout << "  FOUND NON-SP (ori=" << ori << ", n=" << n << ", |K|=" << ksz
                                 << ", |QKs|=" << qks.size() << ", has_disj_pair=" << has_disj_qk_pair(qks) << ")\n";
                            cout << "  arcs=[";
                            bool f = true;
                            for (int u = 0; u < n; ++u)
                                for (int v = 0; v < n; ++v)
                                    if ((g.out[u] >> v) & 1u) { if (!f) cout << ","; cout << "(" << u << "," << v << ")"; f = false; }
                            cout << "]\n";
                        }
                    }
                }
            }
            cout << "  |K|=" << ksz << " tested=" << tested << " no_disj_K=" << no_disj_k
                 << " non_SP=" << non_sp << " no_disj_pair=" << no_disj_pair << "\n";
        }
    }
    return 0;
}
