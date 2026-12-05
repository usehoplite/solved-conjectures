#include <algorithm>
#include <chrono>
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

static bool is_source_free(const Digraph& d) {
    for (int i = 0; i < d.n; ++i)
        if (d.in[i] == 0) return false;
    return true;
}

static bool is_sc(const Digraph& d) {
    uint32_t full = (1u << d.n) - 1;
    uint32_t vis = 1, fr = 1;
    while (fr) {
        uint32_t nxt = 0, f = fr;
        while (f) {
            int u = __builtin_ctz(f);
            f &= f - 1;
            nxt |= d.out[u];
        }
        fr = nxt & (~vis) & full;
        vis |= fr;
    }
    if (vis != full) return false;
    vis = 1; fr = 1;
    while (fr) {
        uint32_t nxt = 0, f = fr;
        while (f) {
            int u = __builtin_ctz(f);
            f &= f - 1;
            nxt |= d.in[u];
        }
        fr = nxt & (~vis) & full;
        vis |= fr;
    }
    return vis == full;
}

struct QKInfo {
    uint32_t mask;
    uint32_t cov1;
};

static vector<QKInfo> all_qks(const Digraph& d) {
    uint32_t full = (1u << d.n) - 1;
    uint32_t n2[16];
    for (int i = 0; i < d.n; ++i) {
        uint32_t m = d.out[i] | (1u << i);
        uint32_t o = d.out[i];
        while (o) {
            int u = __builtin_ctz(o);
            o &= o - 1;
            m |= d.out[u];
        }
        n2[i] = m;
    }
    vector<QKInfo> res;
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid, uint32_t cov1, uint32_t cov2) -> void {
        if (idx == d.n) {
            if (cur != 0 && cov2 == full) {
                res.push_back({cur, cov1});
            }
            return;
        }
        self(self, idx + 1, cur, forbid, cov1, cov2);
        if (((forbid >> idx) & 1u) == 0) {
            uint32_t nforbid = forbid | d.out[idx] | d.in[idx] | (1u << idx);
            self(self, idx + 1, cur | (1u << idx), nforbid, cov1 | d.out[idx] | (1u << idx), cov2 | n2[idx]);
        }
    };
    dfs(dfs, 0, 0, 0, 0, 0);
    return res;
}

static bool has_strong_p(const Digraph& d, const vector<QKInfo>& qks) {
    uint32_t full = (1u << d.n) - 1;
    int m = (int)qks.size();
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i].mask & qks[j].mask) == 0 && ((qks[i].cov1 | qks[j].cov1) == full)) {
                return true;
            }
        }
    }
    return false;
}

static bool check_jss_mwu(const Digraph& d, const vector<QKInfo>& qks, int iters = 400) {
    int n = d.n;
    int m = (int)qks.size();
    if (m == 0) return false;
    vector<double> wP(n, 1.0), wM(n, 1.0);
    vector<double> cov_avg(n, 0.0), out_avg(n, 0.0);
    double eta = 0.25;
    for (int t = 1; t <= iters; ++t) {
        double best_val = -1e18;
        int best_i = 0;
        for (int i = 0; i < m; ++i) {
            double val = 0.0;
            uint32_t c1 = qks[i].cov1;
            uint32_t mk = qks[i].mask;
            for (int v = 0; v < n; ++v) {
                if ((c1 >> v) & 1u) val += wP[v];
                if (!((mk >> v) & 1u)) val += wM[v];
            }
            if (val > best_val) {
                best_val = val;
                best_i = i;
            }
        }
        uint32_t c1 = qks[best_i].cov1;
        uint32_t mk = qks[best_i].mask;
        double min_marg = 1.0;
        for (int v = 0; v < n; ++v) {
            double inc = ((c1 >> v) & 1u) ? 1.0 : 0.0;
            double avd = ((mk >> v) & 1u) ? 0.0 : 1.0;
            cov_avg[v] += inc;
            out_avg[v] += avd;
            if (cov_avg[v] / t < min_marg) min_marg = cov_avg[v] / t;
            if (out_avg[v] / t < min_marg) min_marg = out_avg[v] / t;
            wP[v] *= (inc > 0.5) ? (1.0 - eta) : (1.0 + eta);
            wM[v] *= (avd > 0.5) ? (1.0 - eta) : (1.0 + eta);
        }
        double s = 0;
        for (int v = 0; v < n; ++v) s += wP[v] + wM[v];
        for (int v = 0; v < n; ++v) { wP[v] /= s; wM[v] /= s; }
        if (min_marg >= 0.5 - 1e-9 && t >= 10) return true;
    }
    double min_marg = 1.0;
    for (int v = 0; v < n; ++v) {
        min_marg = min(min_marg, cov_avg[v] / iters);
        min_marg = min(min_marg, out_avg[v] / iters);
    }
    return min_marg >= 0.495;
}

static uint32_t acyclic_kernel(const Digraph& d, uint32_t M) {
    uint32_t rem = M;
    uint32_t K = 0;
    while (rem) {
        uint32_t srcs = 0;
        uint32_t tmp = rem;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((d.in[u] & rem) == 0) srcs |= (1u << u);
        }
        K |= srcs;
        uint32_t rm = srcs;
        tmp = srcs;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            rm |= d.out[u];
        }
        rem &= ~rm;
    }
    return K;
}

static bool is_qk(const Digraph& d, uint32_t S) {
    uint32_t full = (1u << d.n) - 1;
    uint32_t out_s = 0;
    uint32_t tmp = S;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        out_s |= d.out[u];
    }
    if (out_s & S) return false;
    uint32_t cov1 = S | out_s;
    uint32_t cov2 = cov1;
    tmp = out_s;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        cov2 |= d.out[u];
    }
    return cov2 == full;
}

int main() {
    mt19937 rng(42);

    cout << "=== PART 1: Kernel-bearing source-free digraphs ===\n";
    int k_total = 0, k_sc = 0, k_disj_from_K = 0, k_strong_p = 0, k_jss = 0;
    int k_no_disj_sc = 0, k_no_sp_sc = 0;
    for (int trial = 0; trial < 10000; ++trial) {
        int n = 6 + (trial % 7);
        int ksz = 1 + (rng() % (n - 2));
        bool allow_digons = (trial % 2 == 1);
        Digraph d{};
        d.n = n;
        uint32_t K = (1u << ksz) - 1;
        for (int v = ksz; v < n; ++v) {
            int k = rng() % ksz;
            d.out[k] |= (1u << v);
            d.in[v] |= (1u << k);
        }
        for (int k = 0; k < ksz; ++k) {
            int v = ksz + (rng() % (n - ksz));
            if (!allow_digons && ((d.out[k] >> v) & 1u)) {
                bool found = false;
                for (int t = 0; t < n - ksz; ++t) {
                    int v2 = ksz + ((v - ksz + t) % (n - ksz));
                    if (!((d.out[k] >> v2) & 1u)) { v = v2; found = true; break; }
                }
                if (!found) continue;
            }
            d.out[v] |= (1u << k);
            d.in[k] |= (1u << v);
        }
        int p_pct = 20 + (rng() % 50);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (u < ksz && v < ksz) continue;
                if (allow_digons) {
                    if ((int)(rng() % 100) < p_pct) { d.out[u] |= (1u << v); d.in[v] |= (1u << u); }
                    if ((int)(rng() % 100) < p_pct) { d.out[v] |= (1u << u); d.in[u] |= (1u << v); }
                } else {
                    if (((d.out[u] >> v) & 1u) || ((d.out[v] >> u) & 1u)) continue;
                    int r = rng() % 100;
                    if (r < p_pct / 2) { d.out[u] |= (1u << v); d.in[v] |= (1u << u); }
                    else if (r < p_pct) { d.out[v] |= (1u << u); d.in[u] |= (1u << v); }
                }
            }
        }
        if (!is_source_free(d)) continue;
        ++k_total;
        bool sc = is_sc(d);
        if (sc) ++k_sc;
        auto qks = all_qks(d);
        bool has_disj = false;
        for (auto& q : qks) {
            if ((q.mask & K) == 0) { has_disj = true; break; }
        }
        if (has_disj) ++k_disj_from_K;
        else if (sc) ++k_no_disj_sc;

        bool sp = has_strong_p(d, qks);
        if (sp) ++k_strong_p;
        else if (sc) ++k_no_sp_sc;

        if (sp || check_jss_mwu(d, qks)) ++k_jss;
    }
    cout << "total=" << k_total << " sc=" << k_sc
         << " disj_from_K=" << k_disj_from_K << " (sc_no_disj=" << k_no_disj_sc << ")"
         << " StrongP=" << k_strong_p << " (sc_no_SP=" << k_no_sp_sc << ")"
         << " JSS=" << k_jss << "\n";

    cout << "=== PART 2: 3-acyclic SC digraphs ===\n";
    int a3_total = 0, a3_sp = 0, a3_jss = 0;
    int shift3_valid_qks_all6 = 0;
    for (int trial = 0; trial < 4000 && a3_total < 1000; ++trial) {
        int n = 7 + (trial % 6);
        Digraph d{};
        d.n = n;
        uint32_t A[3] = {0, 0, 0};
        int col[16];
        for (int i = 0; i < n; ++i) {
            col[i] = i % 3;
            A[col[i]] |= (1u << i);
        }
        int p_pct = 35 + (rng() % 40);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (col[u] == col[v]) {
                    if ((int)(rng() % 100) < p_pct) {
                        d.out[u] |= (1u << v);
                        d.in[v] |= (1u << u);
                    }
                } else {
                    int r = rng() % 100;
                    if (r < p_pct / 2) { d.out[u] |= (1u << v); d.in[v] |= (1u << u); }
                    else if (r < p_pct) { d.out[v] |= (1u << u); d.in[u] |= (1u << v); }
                }
            }
        }
        if (!is_sc(d)) continue;
        ++a3_total;
        auto qks = all_qks(d);
        bool sp = has_strong_p(d, qks);
        if (sp) ++a3_sp;
        if (sp || check_jss_mwu(d, qks)) ++a3_jss;

        int perm[3] = {0, 1, 2};
        bool all6_qk = true;
        do {
            uint32_t K0 = acyclic_kernel(d, A[perm[0]]);
            uint32_t cov0 = K0;
            for (uint32_t t = K0; t; t &= t - 1) cov0 |= d.out[__builtin_ctz(t)];
            uint32_t K1 = acyclic_kernel(d, A[perm[1]] & ~cov0);
            uint32_t out1 = 0;
            for (uint32_t t = K1; t; t &= t - 1) out1 |= d.out[__builtin_ctz(t)];
            uint32_t Q01 = (K0 & ~out1) | K1;
            uint32_t cov01 = Q01;
            for (uint32_t t = Q01; t; t &= t - 1) cov01 |= d.out[__builtin_ctz(t)];
            uint32_t cov01_2 = cov01;
            for (uint32_t t = cov01; t; t &= t - 1) cov01_2 |= d.out[__builtin_ctz(t)];
            uint32_t K2 = acyclic_kernel(d, A[perm[2]] & ~cov01_2);
            uint32_t out2 = 0;
            for (uint32_t t = K2; t; t &= t - 1) out2 |= d.out[__builtin_ctz(t)];
            uint32_t Q012 = (Q01 & ~out2) | K2;
            if (!is_qk(d, Q012)) all6_qk = false;
        } while (next_permutation(perm, perm + 3));
        if (all6_qk) ++shift3_valid_qks_all6;
    }
    cout << "3-acyclic SC total=" << a3_total << " StrongP=" << a3_sp
         << " JSS=" << a3_jss << " shift3_all6_valid_qk=" << shift3_valid_qks_all6 << "\n";
    return 0;
}
