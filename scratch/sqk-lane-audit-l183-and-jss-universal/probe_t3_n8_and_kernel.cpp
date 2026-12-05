#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint16_t out[16];
    uint16_t in[16];
};

static inline bool is_sc(const Digraph& d) {
    uint16_t full = (1u << d.n) - 1;
    uint16_t vis = 1, fr = 1;
    while (fr) {
        uint16_t nxt = 0, f = fr;
        while (f) { int u = __builtin_ctz(f); f &= f - 1; nxt |= d.out[u]; }
        fr = nxt & (~vis) & full;
        vis |= fr;
    }
    if (vis != full) return false;
    vis = 1; fr = 1;
    while (fr) {
        uint16_t nxt = 0, f = fr;
        while (f) { int u = __builtin_ctz(f); f &= f - 1; nxt |= d.in[u]; }
        fr = nxt & (~vis) & full;
        vis |= fr;
    }
    return vis == full;
}

struct QK {
    uint16_t mask;
    uint16_t cov1;
};

static vector<QK> get_qks(const Digraph& d) {
    uint16_t full = (1u << d.n) - 1;
    uint16_t n2[16];
    for (int i = 0; i < d.n; ++i) {
        uint16_t m = d.out[i] | (1u << i);
        for (uint16_t o = d.out[i]; o; o &= o - 1) m |= d.out[__builtin_ctz(o)];
        n2[i] = m;
    }
    vector<QK> res;
    auto dfs = [&](auto&& self, int idx, uint16_t cur, uint16_t forb, uint16_t cov1, uint16_t cov2) -> void {
        if (idx == d.n) {
            if (cur && cov2 == full) res.push_back({cur, cov1});
            return;
        }
        self(self, idx + 1, cur, forb, cov1, cov2);
        if (!((forb >> idx) & 1u)) {
            self(self, idx + 1, cur | (1u << idx), forb | d.out[idx] | d.in[idx] | (1u << idx),
                 cov1 | d.out[idx] | (1u << idx), cov2 | n2[idx]);
        }
    };
    dfs(dfs, 0, 0, 0, 0, 0);
    return res;
}

static bool has_strong_p(const Digraph& d, const vector<QK>& qks) {
    uint16_t full = (1u << d.n) - 1;
    int m = (int)qks.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i].mask & qks[j].mask) == 0 && ((qks[i].cov1 | qks[j].cov1) == full))
                return true;
    return false;
}

static double jss_mwu(const Digraph& d, const vector<QK>& qks, int iters = 500) {
    int n = d.n, m = (int)qks.size();
    if (m == 0) return 0.0;
    vector<double> wP(n, 1.0), wM(n, 1.0), ca(n, 0.0), oa(n, 0.0);
    double eta = 0.2;
    for (int t = 1; t <= iters; ++t) {
        double bv = -1e18; int bi = 0;
        for (int i = 0; i < m; ++i) {
            double val = 0;
            for (int v = 0; v < n; ++v) {
                if ((qks[i].cov1 >> v) & 1u) val += wP[v];
                if (!((qks[i].mask >> v) & 1u)) val += wM[v];
            }
            if (val > bv) { bv = val; bi = i; }
        }
        for (int v = 0; v < n; ++v) {
            double inc = ((qks[bi].cov1 >> v) & 1u) ? 1.0 : 0.0;
            double avd = ((qks[bi].mask >> v) & 1u) ? 0.0 : 1.0;
            ca[v] += inc; oa[v] += avd;
            wP[v] *= (inc > 0.5) ? (1.0 - eta) : (1.0 + eta);
            wM[v] *= (avd > 0.5) ? (1.0 - eta) : (1.0 + eta);
        }
        double s = 0;
        for (int v = 0; v < n; ++v) s += wP[v] + wM[v];
        for (int v = 0; v < n; ++v) { wP[v] /= s; wM[v] /= s; }
    }
    double mn = 1.0;
    for (int v = 0; v < n; ++v) mn = min({mn, ca[v] / iters, oa[v] / iters});
    return mn;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    mt19937 rng(2026);

    // PART A: n=8 oriented Delta^- <= 3 SC digraphs (random + dense + near-3-regular)
    long long n8_d3_sc = 0, n8_d3_sp = 0, n8_d3_nonsp = 0, n8_d3_jss_fail = 0;
    double n8_d3_min_jss = 1.0;
    vector<Digraph> non_sp_d3_samples;

    for (int trial = 0; trial < 200000; ++trial) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration<double>(now - t0).count() > 10.0) break;

        Digraph d{};
        d.n = 8;
        int ind[8] = {0};
        // Build random oriented digraph with d^-(v) <= 3
        // Pick 28 pairs in random order
        int pairs[28];
        for (int i = 0; i < 28; ++i) pairs[i] = i;
        for (int i = 27; i > 0; --i) swap(pairs[i], pairs[rng() % (i + 1)]);
        int target_m = 12 + (trial % 13); // 12..24 arcs (max possible with d^-<=3 is 24!)
        int added = 0;
        for (int idx = 0; idx < 28 && added < target_m; ++idx) {
            int p = pairs[idx];
            // decode pair (u, v) with u < v
            int u = 0, rem = p;
            while (rem >= 7 - u) { rem -= (7 - u); ++u; }
            int v = u + 1 + rem;
            bool dir = (rng() & 1);
            int a = dir ? u : v, b = dir ? v : u;
            if (ind[b] < 3) {
                d.out[a] |= (1u << b); d.in[b] |= (1u << a); ind[b]++; added++;
            } else if (ind[a] < 3) {
                d.out[b] |= (1u << a); d.in[a] |= (1u << b); ind[a]++; added++;
            }
        }
        if (!is_sc(d)) continue;
        ++n8_d3_sc;
        auto qks = get_qks(d);
        if (has_strong_p(d, qks)) {
            ++n8_d3_sp;
        } else {
            ++n8_d3_nonsp;
            double val = jss_mwu(d, qks, 600);
            if (val < n8_d3_min_jss) n8_d3_min_jss = val;
            if (val < 0.495) ++n8_d3_jss_fail;
            if (non_sp_d3_samples.size() < 3) non_sp_d3_samples.push_back(d);
        }
    }
    cout << "n=8 ori Delta^-<=3 SC: tested=" << n8_d3_sc
         << " StrongP=" << n8_d3_sp << " nonStrongP=" << n8_d3_nonsp
         << " jss_fail=" << n8_d3_jss_fail << " min_jss=" << n8_d3_min_jss << "\n";
    for (size_t i = 0; i < non_sp_d3_samples.size(); ++i) {
        cout << "  non-SP n=8 Delta^-<=3 sample " << i << " out=[";
        for (int v = 0; v < 8; ++v) cout << non_sp_d3_samples[i].out[v] << (v < 7 ? "," : "]\n");
    }

    // PART B: SA search for ANY kernel-bearing SC digraph (n=7..12) failing Strong P!
    auto t1 = chrono::steady_clock::now();
    long long kb_sc = 0, kb_nonsp = 0, kb_jss_fail = 0;
    Digraph kb_nonsp_ex{};
    uint16_t kb_nonsp_K = 0;

    for (int trial = 0; trial < 200000; ++trial) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration<double>(now - t1).count() > 10.0) break;

        int n = 7 + (trial % 6); // 7..12
        int ksz = 2 + (rng() % (n - 4)); // 2..n-3
        bool digons = (trial % 3 == 0);
        Digraph d{};
        d.n = n;
        uint16_t K = (1u << ksz) - 1;
        // Make H = D - K dense (tournament-like) so alpha(H) is small!
        for (int u = ksz; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (rng() & 1) { d.out[u] |= (1u << v); d.in[v] |= (1u << u); }
                else { d.out[v] |= (1u << u); d.in[u] |= (1u << v); }
            }
        }
        // Minimal arcs from K to H so K is an out-kernel
        for (int v = ksz; v < n; ++v) {
            int k = rng() % ksz;
            d.out[k] |= (1u << v); d.in[v] |= (1u << k);
        }
        // Minimal arcs from H to K so K is source-free
        for (int k = 0; k < ksz; ++k) {
            int v = ksz + (rng() % (n - ksz));
            if (!digons && ((d.out[k] >> v) & 1u)) {
                bool ok = false;
                for (int t = 0; t < n - ksz; ++t) {
                    int v2 = ksz + ((v - ksz + t) % (n - ksz));
                    if (!((d.out[k] >> v2) & 1u)) { v = v2; ok = true; break; }
                }
                if (!ok) continue;
            }
            d.out[v] |= (1u << k); d.in[k] |= (1u << v);
        }
        // Extra sparse arcs between K and H
        int extra = rng() % (n - ksz);
        for (int e = 0; e < extra; ++e) {
            int k = rng() % ksz, v = ksz + (rng() % (n - ksz));
            if (rng() & 1) {
                if (digons || !((d.out[v] >> k) & 1u)) { d.out[k] |= (1u << v); d.in[v] |= (1u << k); }
            } else {
                if (digons || !((d.out[k] >> v) & 1u)) { d.out[v] |= (1u << k); d.in[k] |= (1u << v); }
            }
        }
        if (!is_sc(d)) continue;
        ++kb_sc;
        auto qks = get_qks(d);
        if (!has_strong_p(d, qks)) {
            ++kb_nonsp;
            if (kb_nonsp == 1) { kb_nonsp_ex = d; kb_nonsp_K = K; }
            if (jss_mwu(d, qks, 600) < 0.495) ++kb_jss_fail;
        }
    }
    cout << "Kernel-bearing SC (n=7..12, dense H): tested=" << kb_sc
         << " nonStrongP=" << kb_nonsp << " jss_fail=" << kb_jss_fail << "\n";
    if (kb_nonsp > 0) {
        cout << "  First kernel-bearing non-SP: n=" << kb_nonsp_ex.n << " K=" << kb_nonsp_K << " out=[";
        for (int v = 0; v < kb_nonsp_ex.n; ++v) cout << kb_nonsp_ex.out[v] << (v + 1 < kb_nonsp_ex.n ? "," : "]\n");
    }
    return 0;
}
