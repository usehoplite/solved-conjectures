#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <iomanip>
#include <numeric>

using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out_mask, in_mask;
    Digraph(int n_ = 0) : n(n_), out_mask(n_, 0), in_mask(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out_mask[u] |= (1ULL << v);
        in_mask[v] |= (1ULL << u);
    }
};

// Chvatal-Lovasz QK for permutation perm:
// Process perm forward to get stack of pivots (deleting N^+[v]), then unwind backward adding v iff v not in N^+(Q)
uint64_t cl_qk(const Digraph& D, const vector<int>& perm) {
    int n = D.n;
    uint64_t alive = (1ULL << n) - 1;
    vector<int> pivots;
    pivots.reserve(n);
    for (int v : perm) {
        if (!((alive >> v) & 1ULL)) continue;
        pivots.push_back(v);
        alive &= ~((1ULL << v) | D.out_mask[v]);
    }
    uint64_t Q = 0, cov1 = 0;
    for (int i = (int)pivots.size() - 1; i >= 0; --i) {
        int v = pivots[i];
        if (!((cov1 >> v) & 1ULL)) {
            Q |= (1ULL << v);
            cov1 |= (1ULL << v) | D.out_mask[v];
        }
    }
    return Q;
}

// Estimate E[|Q|]/n and min_v Pr[v in N^+[Q]] under uniform random permutation CL
pair<double, double> eval_rand_cl(const Digraph& D, int samples, mt19937& rng) {
    int n = D.n;
    vector<int> perm(n);
    iota(perm.begin(), perm.end(), 0);
    vector<int> cov_cnt(n, 0);
    long long tot_sz = 0;
    for (int s = 0; s < samples; ++s) {
        shuffle(perm.begin(), perm.end(), rng);
        uint64_t Q = cl_qk(D, perm);
        tot_sz += __builtin_popcountll(Q);
        uint64_t cov1 = Q;
        for (int u = 0; u < n; ++u) if ((Q >> u) & 1ULL) cov1 |= D.out_mask[u];
        for (int v = 0; v < n; ++v) if ((cov1 >> v) & 1ULL) cov_cnt[v]++;
    }
    double e_frac = (double)tot_sz / (samples * n);
    double min_cov = 1.0;
    for (int v = 0; v < n; ++v) min_cov = min(min_cov, (double)cov_cnt[v] / samples);
    return {e_frac, min_cov};
}

int main() {
    mt19937 rng(2026);
    // Test on Paley_7, C_9(1,4,6), P7->C3, C_3, C_5, and 200 random oriented sink-free Delta^-<=3 (n=6..18)
    auto test_one = [&](const string& name, const Digraph& D) {
        auto [ef, mc] = eval_rand_cl(D, 20000, rng);
        cout << name << " (n=" << D.n << "): E[|Q|]/n=" << fixed << setprecision(4) << ef
             << ", min Pr[N^+[Q]]=" << mc << (ef <= 0.5 && mc >= 0.5 ? "  [SIM OK]" : "  [FAIL]") << "\n";
    };
    {
        Digraph D(7);
        for (int u = 0; u < 7; ++u) for (int d : {1, 2, 4}) D.add_arc(u, (u + d) % 7);
        test_one("Paley_7", D);
    }
    {
        Digraph D(9);
        for (int u = 0; u < 9; ++u) for (int d : {1, 4, 6}) D.add_arc(u, (u + d) % 9);
        test_one("C_9(1,4,6)", D);
    }
    {
        Digraph D(10);
        for (int u = 0; u < 7; ++u) for (int d : {1, 2, 4}) D.add_arc(u, (u + d) % 7);
        D.add_arc(7, 8); D.add_arc(8, 9); D.add_arc(9, 7);
        D.add_arc(0, 7); D.add_arc(1, 7); D.add_arc(2, 8); D.add_arc(3, 8); D.add_arc(4, 9); D.add_arc(5, 9);
        test_one("P7 -> C3", D);
    }
    {
        Digraph D(3); D.add_arc(0,1); D.add_arc(1,2); D.add_arc(2,0);
        test_one("C_3", D);
    }
    {
        Digraph D(5); for (int i = 0; i < 5; ++i) D.add_arc(i, (i+1)%5);
        test_one("C_5", D);
    }
    // Also test a long cycle with leaves (oriented sink-free Delta^-<=3)
    {
        // C_3[I_2] + 1 partner leaf per hub (Delta^- = 3, n = 12)
        Digraph D(12);
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 2; ++j) {
                int h = i * 2 + j, ni = (i + 1) % 3, partner = i * 2 + (1 - j);
                D.add_arc(h, ni * 2); D.add_arc(h, ni * 2 + 1);
                int lf = 6 + h;
                D.add_arc(h, lf); D.add_arc(lf, partner);
            }
        test_one("C3[I2]+1p (D-=3)", D);
    }

    int fail_ef = 0, fail_mc = 0, total = 0;
    double worst_ef = 0.0, worst_mc = 1.0;
    for (int tr = 0; tr < 200; ++tr) {
        int n = 6 + (tr % 12);
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        for (int e = 0; e < 3 * n; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u == v || (((D.out_mask[u] | D.in_mask[u]) >> v) & 1) || __builtin_popcountll(D.in_mask[v]) >= 3) continue;
            D.add_arc(u, v);
        }
        auto [ef, mc] = eval_rand_cl(D, 4000, rng);
        total++;
        worst_ef = max(worst_ef, ef);
        worst_mc = min(worst_mc, mc);
        if (ef > 0.505) fail_ef++;
        if (mc < 0.495) fail_mc++;
    }
    cout << "200 random ori sf sink-free Delta^-<=3 (n=6..17): "
         << "fail_ef=" << fail_ef << " (max E[|Q|]/n=" << worst_ef << "), "
         << "fail_mc=" << fail_mc << " (min Pr[N^+[Q]]=" << worst_mc << ")\n";
    return 0;
}
