#include <bits/stdc++.h>
using namespace std;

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
    uint32_t Npp_closed(int u) const {
        uint32_t r = out[u] | (1u << u);
        uint32_t o = out[u];
        while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= out[v]; }
        return r;
    }
    uint32_t M(int u) const { return ((1u << n) - 1) & ~adj[u] & ~(1u << u); }
};

struct Claims {
    // For u = argmax (Phi(u), |N^+[u]| + 0.5|M(u)|):
    bool s1_argphi_has_valid_qk;
    double s2_argphi_best_qk_cov;
    double s2_argphi_phi;
    // For u = argmax (w(N^+[u]), |N^+[u]|):
    bool s3_argnpl_has_valid_qk;
    double s3_argnpl_best_qk_cov;
    // For ANY u with Phi(u) >= 0.5:
    double flex_phi_best;
    // Does EVERY u with M(u) != empty OR king? Check how many u are in SOME QK
    int num_u_in_some_qk;
};

Claims check_claims(const Digraph& D, const vector<double>& w) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t npp[32], npl[32], Mset[32];
    for (int u = 0; u < n; u++) {
        npp[u] = D.Npp_closed(u);
        npl[u] = D.out[u] | (1u << u);
        Mset[u] = D.M(u);
    }
    auto weight = [&](uint32_t mask) {
        double s = 0;
        while (mask) { s += w[__builtin_ctz(mask)]; mask &= mask - 1; }
        return s;
    };

    double max_phi = -1, max_npl = -1;
    int arg_phi = -1, arg_phi_cnt = -1;
    int arg_npl = -1, arg_npl_cnt = -1;
    double phi_v[32], best_qk_u[32];
    bool has_qk_u[32];
    Claims c{false, 0, 0, false, 0, 0, 0};

    for (int u = 0; u < n; u++) {
        uint32_t mu = Mset[u];
        phi_v[u] = weight(npl[u]) + 0.5 * weight(mu);
        int pcnt = 2 * __builtin_popcount(npl[u]) + __builtin_popcount(mu);
        if (phi_v[u] > max_phi + 1e-12 || (fabs(phi_v[u] - max_phi) <= 1e-12 && pcnt > arg_phi_cnt)) {
            max_phi = phi_v[u]; arg_phi = u; arg_phi_cnt = pcnt;
        }
        double wn = weight(npl[u]);
        int ncnt = __builtin_popcount(npl[u]);
        if (wn > max_npl + 1e-12 || (fabs(wn - max_npl) <= 1e-12 && ncnt > arg_npl_cnt)) {
            max_npl = wn; arg_npl = u; arg_npl_cnt = ncnt;
        }

        has_qk_u[u] = false;
        best_qk_u[u] = 0;
        if (npp[u] == all) {
            has_qk_u[u] = true;
            best_qk_u[u] = max(best_qk_u[u], wn);
        }
        uint32_t m = mu;
        while (m) {
            int x = __builtin_ctz(m); m &= m - 1;
            if ((npp[u] | npp[x]) == all) {
                has_qk_u[u] = true;
                best_qk_u[u] = max(best_qk_u[u], weight(npl[u] | npl[x]));
            }
        }
        if (has_qk_u[u]) c.num_u_in_some_qk++;
        if (phi_v[u] >= 0.5 - 1e-12) c.flex_phi_best = max(c.flex_phi_best, best_qk_u[u]);
    }
    c.s1_argphi_has_valid_qk = has_qk_u[arg_phi];
    c.s2_argphi_best_qk_cov = best_qk_u[arg_phi];
    c.s2_argphi_phi = phi_v[arg_phi];
    c.s3_argnpl_has_valid_qk = has_qk_u[arg_npl];
    c.s3_argnpl_best_qk_cov = best_qk_u[arg_npl];
    return c;
}

int main() {
    // 1. Exhaustive n=5 oriented alpha<=2 with uniform w
    int pairs[10][2], idx = 0;
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) { pairs[idx][0] = i; pairs[idx][1] = j; idx++; }
    vector<double> unif(5, 0.2);
    int tot = 0, fail_s1 = 0, fail_s2_half = 0, fail_s2_phi = 0, fail_s3_qk = 0, fail_s3_half = 0;
    for (int code = 0; code < 59049; code++) {
        Digraph D; D.init(5);
        int tmp = code;
        for (int p = 0; p < 10; p++) {
            int s = tmp % 3; tmp /= 3;
            if (s == 1) D.add_arc(pairs[p][0], pairs[p][1]);
            else if (s == 2) D.add_arc(pairs[p][1], pairs[p][0]);
        }
        if (!D.is_alpha2()) continue;
        tot++;
        auto c = check_claims(D, unif);
        if (!c.s1_argphi_has_valid_qk) fail_s1++;
        if (c.s2_argphi_best_qk_cov < 0.5 - 1e-12) fail_s2_half++;
        if (c.s2_argphi_best_qk_cov < c.s2_argphi_phi - 1e-12) fail_s2_phi++;
        if (!c.s3_argnpl_has_valid_qk) fail_s3_qk++;
        if (c.s3_argnpl_best_qk_cov < 0.5 - 1e-12) fail_s3_half++;
    }
    cout << "Exhaustive n=5 oriented (unif w): tot=" << tot
         << " fail_s1(argphi_qk)=" << fail_s1
         << " fail_s2(argphi<1/2)=" << fail_s2_half
         << " fail_s2(argphi<phi)=" << fail_s2_phi
         << " fail_s3(argnpl_qk)=" << fail_s3_qk
         << " fail_s3(argnpl<1/2)=" << fail_s3_half << "\n";

    // 2. Random + SA test on n=5..14 (oriented & digons, rational w) for S1, S2 (<1/2), S3 (<1/2)
    mt19937_64 rng(999);
    int r_fail_s1 = 0, r_fail_s2 = 0, r_fail_s3 = 0;
    for (int t = 0; t < 20000; t++) {
        int nn = 5 + (t % 10);
        bool digons = (t % 2 == 1);
        Digraph D; D.init(nn);
        for (int i = 0; i < nn; i++) for (int j = i + 1; j < nn; j++) {
            int r = rng() % (digons ? 3 : 2);
            if (r == 0) D.add_arc(i, j);
            else if (r == 1) D.add_arc(j, i);
            else { D.add_arc(i, j); D.add_arc(j, i); }
        }
        for (int k = 0; k < nn * 3; k++) {
            int u = rng() % nn, v = rng() % nn;
            if (u == v) continue;
            Digraph D2 = D;
            D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
            D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
            D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
            if (D2.is_alpha2()) D = D2;
        }
        vector<double> w(nn);
        double sw = 0;
        for (int i = 0; i < nn; i++) { w[i] = (rng() % 10 == 0) ? 0.0 : ((rng() % 100) + 1); sw += w[i]; }
        if (sw < 1e-9) { w[0] = 1.0; sw = 1.0; }
        for (int i = 0; i < nn; i++) w[i] /= sw;
        auto c = check_claims(D, w);
        if (!c.s1_argphi_has_valid_qk) r_fail_s1++;
        if (c.s2_argphi_best_qk_cov < 0.5 - 1e-12) r_fail_s2++;
        if (c.s3_argnpl_best_qk_cov < 0.5 - 1e-12) r_fail_s3++;
    }
    cout << "Random 20k (n=5..14, ori+digons, w>=0): fail_s1=" << r_fail_s1
         << " fail_s2(<1/2)=" << r_fail_s2 << " fail_s3(argnpl<1/2)=" << r_fail_s3 << "\n";
    return 0;
}
