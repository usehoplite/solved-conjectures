#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using u32 = uint32_t;

struct Digraph {
    int n = 0;
    u32 out[32] = {};
    u32 in[32] = {};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < 32; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    inline u32 all_mask() const { return (n == 32) ? ~0u : ((1u << n) - 1u); }
    bool is_indom_free() const {
        for (int u = 0; u < n; ++u) {
            u32 ou = out[u], iu = in[u];
            while (ou) {
                int v = __builtin_ctz(ou);
                ou &= ou - 1;
                if ((iu & ~in[v]) == 0) return false;
            }
        }
        return true;
    }
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in[v] == 0) return false;
        return true;
    }
    int indom_count() const {
        int c = 0;
        for (int u = 0; u < n; ++u) {
            u32 ou = out[u], iu = in[u];
            while (ou) {
                int v = __builtin_ctz(ou);
                ou &= ou - 1;
                if ((iu & ~in[v]) == 0) c++;
            }
        }
        return c;
    }
    int source_count() const {
        int c = 0;
        for (int v = 0; v < n; ++v) if (in[v] == 0) c++;
        return c;
    }
};

// Enumerate ALL quasi-kernels (including non-minimal ones!)
void enum_all_qks(const Digraph& D, std::vector<u32>& qks) {
    qks.clear();
    u32 all_m = D.all_mask();
    u32 npp[32];
    for (int i = 0; i < D.n; ++i) {
        u32 r = (1u << i) | D.out[i];
        u32 o = D.out[i];
        while (o) {
            int y = __builtin_ctz(o);
            o &= o - 1;
            r |= D.out[y];
        }
        npp[i] = r;
    }
    auto dfs = [&](auto&& self, int idx, u32 cur, u32 forbid, u32 dom2) -> void {
        if (idx == D.n) {
            if (dom2 == all_m) qks.push_back(cur);
            return;
        }
        // Prune: even if we add all remaining non-forbidden vertices
        u32 rem = ((~0u << idx) & all_m) & ~forbid;
        u32 pot = dom2;
        u32 r = rem;
        while (r) {
            int v = __builtin_ctz(r);
            r &= r - 1;
            pot |= npp[v];
        }
        if (pot != all_m) return;

        if (!((forbid >> idx) & 1u)) {
            u32 nf = forbid | (1u << idx) | D.out[idx] | D.in[idx];
            self(self, idx + 1, cur | (1u << idx), nf, dom2 | npp[idx]);
        }
        self(self, idx + 1, cur, forbid | (1u << idx), dom2);
    };
    dfs(dfs, 0, 0, 0, 0);
}

// Compute approximate t(0) via multiplicative weights
double approx_t0(const Digraph& D, const std::vector<u32>& qks, int& q1cov_cnt) {
    u32 n0p = (1u << 0) | D.out[0];
    u32 m0 = D.all_mask() & ~(n0p | D.in[0]);
    std::vector<u32> covs;
    q1cov_cnt = 0;
    for (u32 q : qks) {
        u32 c1 = q;
        u32 tmp = q;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            c1 |= D.out[u];
        }
        if (c1 & 1u) {
            covs.push_back(c1);
            if ((n0p & ~c1) == 0) q1cov_cnt++;
        }
    }
    if (covs.empty()) return 0.0;
    std::vector<int> targets;
    std::vector<double> mult;
    for (int v = 1; v < D.n; ++v) {
        if ((D.out[0] >> v) & 1u) { targets.push_back(v); mult.push_back(1.0); }
        else if ((m0 >> v) & 1u) { targets.push_back(v); mult.push_back(2.0); }
    }
    if (targets.empty()) return 1.0;
    int m = targets.size();
    std::vector<double> w(m, 1.0 / m);
    double best_ub = 1e9;
    for (int it = 0; it < 60; ++it) {
        int best_k = 0;
        double best_v = -1.0;
        for (int k = 0; k < (int)covs.size(); ++k) {
            double val = 0.0;
            for (int i = 0; i < m; ++i) {
                if ((covs[k] >> targets[i]) & 1u) val += w[i] * mult[i];
            }
            if (val > best_v) { best_v = val; best_k = k; }
        }
        if (best_v < best_ub) best_ub = best_v;
        double eta = 0.3 / std::sqrt(it + 1.0);
        double sumw = 0.0;
        for (int i = 0; i < m; ++i) {
            double g = ((covs[best_k] >> targets[i]) & 1u) ? mult[i] : 0.0;
            w[i] *= std::exp(-eta * g);
            sumw += w[i];
        }
        for (int i = 0; i < m; ++i) w[i] /= sumw;
    }
    return best_ub;
}

void dump(const std::string& label, const Digraph& D, double t0, int q1cov) {
    printf("%s (n=%d, t0=%.4f, |Q1cov(0)|=%d): [", label.c_str(), D.n, t0, q1cov);
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) {
                if (!first) printf(", ");
                printf("(%d, %d)", u, v);
                first = false;
            }
    printf("]\n");
    fflush(stdout);
}

void search_cobip(int n, int s1, std::mt19937& rng, const std::string& label) {
    std::uniform_real_distribution<double> uni(0.0, 1.0);
    std::vector<u32> qks;
    for (int r = 0; r < 60; ++r) {
        Digraph D; D.clear(n);
        // Tournaments on [0, s1) and [s1, n)
        for (int u = 0; u < s1; ++u)
            for (int v = u + 1; v < s1; ++v)
                if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
        for (int u = s1; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
        // Sparse oriented cross-arcs
        for (int u = 0; u < s1; ++u)
            for (int v = s1; v < n; ++v)
                if (uni(rng) < 0.4) {
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                }

        auto eval = [&](const Digraph& G, int& q1c) -> double {
            int sc = G.source_count(), ic = G.indom_count();
            if (sc > 0 || ic > 0) return 2.0 + sc * 1.5 + ic * 0.4;
            enum_all_qks(G, qks);
            return approx_t0(G, qks, q1c);
        };
        int q1c = 0;
        double cur = eval(D, q1c);
        for (int s = 0; s < 500; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool same_side = ((u < s1) == (v < s1));
            bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
            if (same_side) {
                if (huv) { D.rem_arc(u, v); D.add_arc(v, u); }
                else { D.rem_arc(v, u); D.add_arc(u, v); }
            } else {
                int m = rng() % 3;
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (m == 1) D.add_arc(u, v);
                else if (m == 2) D.add_arc(v, u);
            }
            int nq1c = 0;
            double ns = eval(D, nq1c);
            if (ns < 0.95) {
                dump(label, D, ns, nq1c);
                return;
            }
            double temp = 0.3 * (1.0 - (double)s / 500.0) + 0.01;
            if (ns <= cur || uni(rng) < std::exp((cur - ns) / temp)) {
                cur = ns; q1c = nq1c;
            } else {
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (huv) D.add_arc(u, v);
                if (hvu) D.add_arc(v, u);
            }
        }
    }
}

void search_4col(int n, std::mt19937& rng, const std::string& label) {
    std::uniform_real_distribution<double> uni(0.0, 1.0);
    std::vector<u32> qks;
    for (int r = 0; r < 60; ++r) {
        Digraph D; D.clear(n);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((u % 4) != (v % 4) && uni(rng) < 0.5) {
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                }
        auto eval = [&](const Digraph& G, int& q1c) -> double {
            int sc = G.source_count(), ic = G.indom_count();
            if (sc > 0 || ic > 0) return 2.0 + sc * 1.5 + ic * 0.4;
            enum_all_qks(G, qks);
            return approx_t0(G, qks, q1c);
        };
        int q1c = 0;
        double cur = eval(D, q1c);
        for (int s = 0; s < 500; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v || (u % 4) == (v % 4)) continue;
            bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
            int m = rng() % 3;
            D.rem_arc(u, v); D.rem_arc(v, u);
            if (m == 1) D.add_arc(u, v);
            else if (m == 2) D.add_arc(v, u);
            int nq1c = 0;
            double ns = eval(D, nq1c);
            if (ns < 0.95) {
                dump(label, D, ns, nq1c);
                return;
            }
            double temp = 0.3 * (1.0 - (double)s / 500.0) + 0.01;
            if (ns <= cur || uni(rng) < std::exp((cur - ns) / temp)) {
                cur = ns; q1c = nq1c;
            } else {
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (huv) D.add_arc(u, v);
                if (hvu) D.add_arc(v, u);
            }
        }
    }
}

int main() {
    std::mt19937 rng(12345);
    search_cobip(8, 4, rng, "cobip_n8");
    search_cobip(9, 4, rng, "cobip_n9");
    search_cobip(10, 5, rng, "cobip_n10");
    search_4col(8, rng, "4col_n8");
    search_4col(9, rng, "4col_n9");
    return 0;
}
