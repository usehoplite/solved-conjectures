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

static bool is_sc(const Digraph& d) {
    uint32_t full = (1u << d.n) - 1;
    uint32_t vis = 1, fr = 1;
    while (fr) {
        uint32_t nxt = 0, f = fr;
        while (f) { int u = __builtin_ctz(f); f &= f - 1; nxt |= d.out[u]; }
        fr = nxt & (~vis) & full;
        vis |= fr;
    }
    if (vis != full) return false;
    vis = 1; fr = 1;
    while (fr) {
        uint32_t nxt = 0, f = fr;
        while (f) { int u = __builtin_ctz(f); f &= f - 1; nxt |= d.in[u]; }
        fr = nxt & (~vis) & full;
        vis |= fr;
    }
    return vis == full;
}

static uint32_t cov1_of(const Digraph& d, uint32_t S) {
    uint32_t c = S;
    for (uint32_t t = S; t; t &= t - 1) c |= d.out[__builtin_ctz(t)];
    return c;
}

static bool is_qk(const Digraph& d, uint32_t S) {
    uint32_t full = (1u << d.n) - 1;
    uint32_t out_s = 0;
    for (uint32_t t = S; t; t &= t - 1) out_s |= d.out[__builtin_ctz(t)];
    if (out_s & S) return false;
    uint32_t cov2 = S | out_s;
    for (uint32_t t = out_s; t; t &= t - 1) cov2 |= d.out[__builtin_ctz(t)];
    return cov2 == full;
}

static uint32_t acyclic_kernel(const Digraph& d, uint32_t M) {
    uint32_t rem = M, K = 0;
    while (rem) {
        uint32_t srcs = 0;
        for (uint32_t t = rem; t; t &= t - 1) {
            int u = __builtin_ctz(t);
            if ((d.in[u] & rem) == 0) srcs |= (1u << u);
        }
        if (!srcs) { cerr << "ERROR: non-acyclic set!\n"; exit(1); }
        K |= srcs;
        uint32_t rm = srcs;
        for (uint32_t t = srcs; t; t &= t - 1) rm |= d.out[__builtin_ctz(t)];
        rem &= ~rm;
    }
    return K;
}

static uint32_t two_okp_qk(const Digraph& d, uint32_t M1, uint32_t M2) {
    uint32_t K1 = acyclic_kernel(d, M1);
    uint32_t c1 = cov1_of(d, K1);
    uint32_t K2 = acyclic_kernel(d, M2 & ~c1);
    uint32_t out2 = 0;
    for (uint32_t t = K2; t; t &= t - 1) out2 |= d.out[__builtin_ctz(t)];
    return (K1 & ~out2) | K2;
}

static uint32_t three_okp_backlift_qk(const Digraph& d, uint32_t A[3], int p0, int p1, int p2) {
    uint32_t K2 = acyclic_kernel(d, A[p2]);
    uint32_t R = ((1u << d.n) - 1) & ~cov1_of(d, K2);
    uint32_t QR = two_okp_qk(d, R & A[p0], R & A[p1]);
    uint32_t outR = 0;
    for (uint32_t t = QR; t; t &= t - 1) outR |= d.out[__builtin_ctz(t)];
    return QR | (K2 & ~outR);
}

static double jss_mwu_val(const Digraph& d, const vector<uint32_t>& qks, int iters = 600) {
    int n = d.n;
    int m = (int)qks.size();
    if (m == 0) return 0.0;
    vector<uint32_t> c1s(m);
    for (int i = 0; i < m; ++i) c1s[i] = cov1_of(d, qks[i]);
    vector<double> wP(n, 1.0), wM(n, 1.0);
    vector<double> cov_avg(n, 0.0), out_avg(n, 0.0);
    double eta = 0.2;
    for (int t = 1; t <= iters; ++t) {
        double best_val = -1e18;
        int best_i = 0;
        for (int i = 0; i < m; ++i) {
            double val = 0.0;
            for (int v = 0; v < n; ++v) {
                if ((c1s[i] >> v) & 1u) val += wP[v];
                if (!((qks[i] >> v) & 1u)) val += wM[v];
            }
            if (val > best_val) { best_val = val; best_i = i; }
        }
        for (int v = 0; v < n; ++v) {
            double inc = ((c1s[best_i] >> v) & 1u) ? 1.0 : 0.0;
            double avd = ((qks[best_i] >> v) & 1u) ? 0.0 : 1.0;
            cov_avg[v] += inc;
            out_avg[v] += avd;
            wP[v] *= (inc > 0.5) ? (1.0 - eta) : (1.0 + eta);
            wM[v] *= (avd > 0.5) ? (1.0 - eta) : (1.0 + eta);
        }
        double s = 0;
        for (int v = 0; v < n; ++v) s += wP[v] + wM[v];
        for (int v = 0; v < n; ++v) { wP[v] /= s; wM[v] /= s; }
    }
    double mn = 1.0;
    for (int v = 0; v < n; ++v) {
        mn = min(mn, cov_avg[v] / iters);
        mn = min(mn, out_avg[v] / iters);
    }
    return mn;
}

int main() {
    Digraph p7{};
    p7.n = 7;
    for (int i = 0; i < 7; ++i) {
        for (int s : {1, 2, 4}) {
            int j = (i + s) % 7;
            p7.out[i] |= (1u << j);
            p7.in[j] |= (1u << i);
        }
    }
    uint32_t Ap7[3] = { (1u<<0)|(1u<<1)|(1u<<2), (1u<<3)|(1u<<4)|(1u<<5), (1u<<6) };
    vector<uint32_t> p7_qks;
    int perm[3] = {0, 1, 2};
    cout << "P_7 6-perm backward-lift QKs:\n";
    do {
        uint32_t q = three_okp_backlift_qk(p7, Ap7, perm[0], perm[1], perm[2]);
        p7_qks.push_back(q);
        cout << "  perm(" << perm[0] << "," << perm[1] << "," << perm[2] << ") mask=" << q
             << " valid=" << is_qk(p7, q) << "\n";
    } while (next_permutation(perm, perm + 3));
    cout << "  P_7 JSS value on ONLY these 6 QKs = " << jss_mwu_val(p7, p7_qks) << "\n";

    mt19937 rng(777);
    int total = 0, all_valid = 0, jss_pass_6 = 0, sp_in_6 = 0;
    double min_val_6 = 1.0;
    for (int trial = 0; trial < 5000 && total < 1000; ++trial) {
        int n = 7 + (trial % 6);
        Digraph d{};
        d.n = n;
        uint32_t A[3] = {0, 0, 0};
        int col[16];
        for (int i = 0; i < n; ++i) { col[i] = i % 3; A[col[i]] |= (1u << i); }
        int p_pct = 35 + (rng() % 40);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (col[u] == col[v]) {
                    if ((int)(rng() % 100) < p_pct) { d.out[u] |= (1u << v); d.in[v] |= (1u << u); }
                } else {
                    int r = rng() % 100;
                    if (r < p_pct / 2) { d.out[u] |= (1u << v); d.in[v] |= (1u << u); }
                    else if (r < p_pct) { d.out[v] |= (1u << u); d.in[u] |= (1u << v); }
                }
            }
        }
        if (!is_sc(d)) continue;
        ++total;
        vector<uint32_t> q6;
        int p[3] = {0, 1, 2};
        bool ok = true;
        do {
            uint32_t q = three_okp_backlift_qk(d, A, p[0], p[1], p[2]);
            if (!is_qk(d, q)) ok = false;
            q6.push_back(q);
        } while (next_permutation(p, p + 3));
        if (ok) ++all_valid;
        double val = jss_mwu_val(d, q6, 300);
        if (val < min_val_6) min_val_6 = val;
        if (val >= 0.49) ++jss_pass_6;
        bool sp = false;
        uint32_t full = (1u << n) - 1;
        for (int i = 0; i < 6 && !sp; ++i)
            for (int j = i + 1; j < 6 && !sp; ++j)
                if ((q6[i] & q6[j]) == 0 && ((cov1_of(d, q6[i]) | cov1_of(d, q6[j])) == full)) sp = true;
        if (sp) ++sp_in_6;
    }
    cout << "3-acyclic 6-perm backlift: total=" << total
         << " all_valid=" << all_valid
         << " jss_pass_6=" << jss_pass_6
         << " sp_in_6=" << sp_in_6
         << " min_val_6=" << min_val_6 << "\n";

    Digraph kp7{};
    kp7.n = 14;
    for (int i = 0; i < 7; ++i) {
        for (int s : {1, 2, 4}) {
            int j = (i + s) % 7;
            kp7.out[i] |= (1u << j);
            kp7.in[j] |= (1u << i);
        }
        int k = 7 + i;
        kp7.out[i] |= (1u << k); kp7.in[k] |= (1u << i);
        int nxt = (i + 1) % 7;
        kp7.out[k] |= (1u << nxt); kp7.in[nxt] |= (1u << k);
    }
    uint32_t full14 = (1u << 14) - 1;
    uint32_t n2[14];
    for (int i = 0; i < 14; ++i) {
        uint32_t m = kp7.out[i] | (1u << i);
        for (uint32_t o = kp7.out[i]; o; o &= o - 1) m |= kp7.out[__builtin_ctz(o)];
        n2[i] = m;
    }
    vector<uint32_t> kp7_qks;
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forb, uint32_t cov2) -> void {
        if (idx == 14) {
            if (cur && cov2 == full14) kp7_qks.push_back(cur);
            return;
        }
        self(self, idx + 1, cur, forb, cov2);
        if (!((forb >> idx) & 1u)) {
            self(self, idx + 1, cur | (1u << idx), forb | kp7.out[idx] | kp7.in[idx] | (1u << idx), cov2 | n2[idx]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    uint32_t K14 = full14 ^ ((1u << 7) - 1);
    int disj_K = 0;
    bool sp14 = false;
    for (auto q : kp7_qks) if ((q & K14) == 0) ++disj_K;
    for (size_t i = 0; i < kp7_qks.size() && !sp14; ++i)
        for (size_t j = i + 1; j < kp7_qks.size() && !sp14; ++j)
            if ((kp7_qks[i] & kp7_qks[j]) == 0 && ((cov1_of(kp7, kp7_qks[i]) | cov1_of(kp7, kp7_qks[j])) == full14))
                sp14 = true;
    cout << "Adversarial P7+K7 (n=14, SC=" << is_sc(kp7) << "): |QKs|=" << kp7_qks.size()
         << " disj_from_K=" << disj_K << " StrongP=" << sp14
         << " JSS=" << jss_mwu_val(kp7, kp7_qks, 500) << "\n";
    return 0;
}
