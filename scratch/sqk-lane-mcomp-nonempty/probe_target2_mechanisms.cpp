#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], all_mask;
    void init(int N) {
        n = N; all_mask = (N == 32) ? ~0u : ((1u << N) - 1u);
        for (int i = 0; i < N; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

inline uint32_t np_set(const Digraph &D, uint32_t S) {
    uint32_t r = S, x = S;
    while (x) { int v = __builtin_ctz(x); x &= x - 1; r |= D.out[v]; }
    return r;
}

inline uint32_t npp_set(const Digraph &D, uint32_t S) {
    uint32_t r = S, o1 = 0, x = S;
    while (x) { int v = __builtin_ctz(x); x &= x - 1; o1 |= D.out[v]; }
    r |= o1;
    while (o1) { int v = __builtin_ctz(o1); o1 &= o1 - 1; r |= D.out[v]; }
    return r;
}

inline bool is_qk_induced(const Digraph &D, uint32_t sub, uint32_t S) {
    uint32_t cov = S, x = S;
    while (x) {
        int v = __builtin_ctz(x); x &= x - 1;
        uint32_t o1 = D.out[v] & sub; cov |= o1;
        uint32_t y = o1;
        while (y) { int w = __builtin_ctz(y); y &= y - 1; cov |= (D.out[w] & sub); }
    }
    return (cov & sub) == sub;
}

inline double weight_of(uint32_t mask, const double *w) {
    double s = 0.0;
    while (mask) { int v = __builtin_ctz(mask); mask &= mask - 1; s += w[v]; }
    return s;
}

bool has_alpha_le_2(const Digraph &D) {
    uint32_t nonadj[32];
    for (int i = 0; i < D.n; ++i) nonadj[i] = D.all_mask & ~((1u << i) | D.out[i] | D.in[i]);
    for (int i = 0; i < D.n; ++i) {
        uint32_t m = nonadj[i] & ~((1u << (i + 1)) - 1u);
        while (m) {
            int j = __builtin_ctz(m); m &= m - 1;
            if (nonadj[i] & nonadj[j] & ~((1u << (j + 1)) - 1u)) return false;
        }
    }
    return true;
}

// Test if Universal CL-lift on R(u) works for a given u on alpha<=2
// Returns worst lifted weight among all Q' in Q(D[R(u)]) with w(N+_{R(u)}[Q']) >= w(R(u))/2
double worst_cl_lift_u(const Digraph &D, int u, const double *w) {
    uint32_t R = D.all_mask & ~((1u << u) | D.out[u]);
    if (R == 0) return weight_of((1u << u) | D.out[u], w);
    double wR = weight_of(R, w);
    double worst = 1.0;
    for (int a = 0; a < D.n; ++a) {
        if (!((R >> a) & 1u)) continue;
        if (is_qk_induced(D, R, 1u << a)) {
            uint32_t Qp = 1u << a;
            if (weight_of(np_set(D, Qp) & R, w) >= 0.5 * wR - 1e-12) {
                uint32_t Q = (Qp & D.in[u]) ? Qp : (Qp | (1u << u));
                worst = min(worst, weight_of(np_set(D, Q), w));
            }
        }
        uint32_t Ma = R & ~((1u << a) | D.out[a] | D.in[a]);
        uint32_t m = Ma & ~((1u << (a + 1)) - 1u);
        while (m) {
            int b = __builtin_ctz(m); m &= m - 1;
            uint32_t Qp = (1u << a) | (1u << b);
            if (is_qk_induced(D, R, Qp)) {
                if (weight_of(np_set(D, Qp) & R, w) >= 0.5 * wR - 1e-12) {
                    uint32_t Q = (Qp & D.in[u]) ? Qp : (Qp | (1u << u));
                    worst = min(worst, weight_of(np_set(D, Q), w));
                }
            }
        }
    }
    return worst;
}

int main() {
    mt19937_64 rng(202612047ULL);
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };

    // 1. Test Universal CL-lift on R(u) (both u_min_out and ANY u) on weighted alpha<=2 (incl. tournaments!)
    cout << "=== 1. Adversarial test of Universal CL-lift on R(u) for alpha(D)<=2 ===\n";
    for (int n : {5, 6, 7, 8, 9, 10}) {
        double min_any_u = 1.0, min_umin = 1.0;
        int fails_any_u = 0, fails_umin = 0;
        for (int t = 0; t < 10000; ++t) {
            Digraph D; D.init(n);
            int split = n / 2;
            double p = (t % 3 == 0) ? 1.0 : (0.3 + 0.5 * rand_real()); // include tournaments!
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    bool same = (i < split) == (j < split);
                    if (same || rand_real() < p) {
                        if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                    }
                }
            double w[32], wsum = 0.0;
            for (int i = 0; i < n; ++i) { w[i] = -log(max(1e-9, rand_real())); wsum += w[i]; }
            for (int i = 0; i < n; ++i) w[i] /= wsum;

            int umin = 0; double best_m = 1e9;
            double best_any = 0.0;
            for (int u = 0; u < n; ++u) {
                double m = weight_of(D.out[u], w) - w[u];
                if (m < best_m) { best_m = m; umin = u; }
                best_any = max(best_any, worst_cl_lift_u(D, u, w));
            }
            double vu = worst_cl_lift_u(D, umin, w);
            if (vu < min_umin) min_umin = vu;
            if (vu < 0.5 - 1e-9) fails_umin++;
            if (best_any < min_any_u) min_any_u = best_any;
            if (best_any < 0.5 - 1e-9) fails_any_u++;
        }
        cout << "n=" << setw(2) << n << " u_min_out: fails=" << setw(4) << fails_umin
             << " (min=" << fixed << setprecision(4) << min_umin << ") | ANY u: fails="
             << setw(4) << fails_any_u << " (min=" << min_any_u << ")\n";
    }

    // 2. Test 2-KP both_not_mcomp across 50,000 random 2-acyclic digraphs (n=6..16)
    cout << "\n=== 2. Stress test 2-KP M-Completion (K2 U K1' vs tK1 U tK2') ===\n";
    int both_empty = 0, both_fail_mc = 0;
    for (int t = 0; t < 50000; ++t) {
        int n = 6 + (t % 11);
        int k = n / 2;
        Digraph D; D.init(n);
        double p_in = 0.2 + 0.6 * rand_real();
        double p_cr = 0.2 + 0.6 * rand_real();
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j)
                if (rand_real() < p_in) D.add_arc(i, j);
        for (int i = k; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (rand_real() < p_in) D.add_arc(i, j);
        for (int i = 0; i < k; ++i)
            for (int j = k; j < n; ++j) {
                double r = rand_real();
                if (r < p_cr * 0.45) D.add_arc(i, j);
                else if (r < p_cr * 0.9) D.add_arc(j, i);
                else if (r < p_cr) { D.add_arc(i, j); D.add_arc(j, i); }
            }
        uint32_t A1 = (1u << k) - 1u;
        uint32_t A2 = D.all_mask & ~A1;
        auto find_ok_acyc = [&](uint32_t sub) -> uint32_t {
            uint32_t K = 0, rem = sub;
            while (rem) {
                // lowest bit in topological order (since i < j for intra arcs!)
                int v = __builtin_ctz(rem);
                K |= (1u << v);
                rem &= ~((1u << v) | D.out[v]);
            }
            return K;
        };
        auto run_dir = [&](uint32_t X, uint32_t Y, uint32_t &K2_out) -> uint32_t {
            uint32_t K1 = find_ok_acyc(X);
            uint32_t R2 = Y & ~np_set(D, K1);
            uint32_t K2 = find_ok_acyc(R2);
            K2_out = K2;
            uint32_t npK2 = np_set(D, K2);
            return K1 & ~npK2; // K1'
        };
        uint32_t K2 = 0, tK1 = 0;
        uint32_t K1p = run_dir(A1, A2, K2);
        uint32_t tK2p = run_dir(A2, A1, tK1);
        if (K1p == 0 && tK2p == 0) {
            both_empty++;
            auto ok_mc = [&](uint32_t Q) -> bool {
                if (__builtin_popcount(Q) == 1) return true;
                uint32_t x = Q;
                while (x) {
                    int u = __builtin_ctz(x); x &= x - 1;
                    uint32_t Mu = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
                    if (is_qk_induced(D, Mu, Q & ~(1u << u))) return true;
                }
                return false;
            };
            if (!ok_mc(K2) && !ok_mc(tK1)) {
                both_fail_mc++;
                if (both_fail_mc == 1) {
                    cout << "FOUND 2-KP BOTH FAIL MC! n=" << n << " K2=" << K2 << " tK1=" << tK1 << "\n";
                }
            }
        }
    }
    cout << "50,000 2-KP trials: both_empty=" << both_empty << ", both_fail_mc=" << both_fail_mc << "\n";
    return 0;
}
