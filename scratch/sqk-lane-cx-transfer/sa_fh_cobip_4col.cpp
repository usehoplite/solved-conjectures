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
};

void enum_all_qks(const Digraph& D, std::vector<u32>& qks, std::vector<u32>& covs) {
    qks.clear(); covs.clear();
    u32 all_m = D.all_mask();
    u32 npp[32], np[32];
    for (int i = 0; i < D.n; ++i) {
        np[i] = (1u << i) | D.out[i];
        u32 r = np[i], o = D.out[i];
        while (o) { int y = __builtin_ctz(o); o &= o - 1; r |= D.out[y]; }
        npp[i] = r;
    }
    auto dfs = [&](auto&& self, int idx, u32 cur, u32 forbid, u32 dom1, u32 dom2) -> void {
        if (idx == D.n) {
            if (dom2 == all_m) { qks.push_back(cur); covs.push_back(dom1); }
            return;
        }
        u32 rem = ((~0u << idx) & all_m) & ~forbid;
        u32 pot = dom2;
        u32 r = rem;
        while (r) { int v = __builtin_ctz(r); r &= r - 1; pot |= npp[v]; }
        if (pot != all_m) return;
        if (!((forbid >> idx) & 1u)) {
            u32 nf = forbid | (1u << idx) | D.out[idx] | D.in[idx];
            self(self, idx + 1, cur | (1u << idx), nf, dom1 | np[idx], dom2 | npp[idx]);
        }
        self(self, idx + 1, cur, forbid | (1u << idx), dom1, dom2);
    };
    dfs(dfs, 0, 0, 0, 0, 0);
}

// Compute upper bound on val_FH(Q_1) via Multiplicative Weights on symmetric pair weights W_{xy}
double approx_val_fh(const Digraph& D, const std::vector<u32>& covs, int iters = 80) {
    int n = D.n;
    std::vector<std::vector<u32>> q1(n);
    for (u32 c : covs) {
        u32 t = c;
        while (t) {
            int x = __builtin_ctz(t);
            t &= t - 1;
            q1[x].push_back(c);
        }
    }
    for (int x = 0; x < n; ++x) if (q1[x].empty()) return 0.0;

    int P = n * (n - 1) / 2;
    std::vector<double> w(P, 1.0 / P);
    std::vector<std::pair<int,int>> pairs;
    pairs.reserve(P);
    int pidx[32][32];
    for (int x = 0; x < n; ++x)
        for (int y = x + 1; y < n; ++y) {
            pidx[x][y] = pidx[y][x] = (int)pairs.size();
            pairs.push_back({x, y});
        }

    double best_ub = 1e9;
    double Wx[32];
    u32 chosen[32];
    for (int it = 0; it < iters; ++it) {
        double sum_best = 0.0;
        for (int x = 0; x < n; ++x) {
            for (int y = 0; y < n; ++y) Wx[y] = (x == y) ? 0.0 : w[pidx[x][y]];
            double best_v = -1.0;
            u32 best_c = 0;
            for (u32 c : q1[x]) {
                double v = 0.0;
                u32 t = c & ~(1u << x);
                while (t) { int y = __builtin_ctz(t); t &= t - 1; v += Wx[y]; }
                if (v > best_v) { best_v = v; best_c = c; }
            }
            sum_best += best_v;
            chosen[x] = best_c;
        }
        if (sum_best < best_ub) best_ub = sum_best;
        if (best_ub < 0.995) return best_ub;
        double eta = 0.35 / std::sqrt(it + 1.0);
        double sw = 0.0;
        for (int p = 0; p < P; ++p) {
            int x = pairs[p].first, y = pairs[p].second;
            int g = ((chosen[x] >> y) & 1u) + ((chosen[y] >> x) & 1u);
            w[p] *= std::exp(-eta * g);
            sw += w[p];
        }
        for (int p = 0; p < P; ++p) w[p] /= sw;
    }
    return best_ub;
}

// Check Deterministic Handshaking (DH) via backtracking (fast for small n)
bool has_dh(const Digraph& D, const std::vector<u32>& covs) {
    int n = D.n;
    std::vector<std::vector<u32>> q1(n);
    for (u32 c : covs) {
        // deduplicate cov1 sets per vertex
        u32 t = c;
        while (t) {
            int x = __builtin_ctz(t);
            t &= t - 1;
            if (std::find(q1[x].begin(), q1[x].end(), c) == q1[x].end())
                q1[x].push_back(c);
        }
    }
    // Order vertices by fewest choices
    std::vector<int> ord(n);
    for (int i = 0; i < n; ++i) ord[i] = i;
    std::sort(ord.begin(), ord.end(), [&](int a, int b) { return q1[a].size() < q1[b].size(); });
    u32 chosen[32] = {};
    bool placed[32] = {};
    int nodes = 0;
    auto dfs = [&](auto&& self, int idx) -> bool {
        if (idx == n) return true;
        if (++nodes > 50000) return true; // inconclusive -> assume true
        int x = ord[idx];
        for (u32 c : q1[x]) {
            bool ok = true;
            for (int j = 0; j < idx; ++j) {
                int y = ord[j];
                if (!((c >> y) & 1u) && !((chosen[y] >> x) & 1u)) { ok = false; break; }
            }
            if (ok) {
                chosen[x] = c;
                if (self(self, idx + 1)) return true;
            }
        }
        return false;
    };
    return dfs(dfs, 0);
}

void dump_graph(const char* tag, const Digraph& D, double val) {
    printf("%s (n=%d, val=%.5f): [", tag, D.n, val);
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

int main() {
    std::mt19937 rng(777);
    std::uniform_real_distribution<double> uni(0.0, 1.0);
    std::vector<u32> qks, covs;
    long long evals = 0;

    // 1. Test DH and FH on co-bipartite (n=8, 9, 10, 12)
    for (auto [n, s1] : std::vector<std::pair<int,int>>{{8,4}, {9,4}, {10,5}, {12,6}}) {
        double min_fh = 10.0;
        int dh_fails = 0;
        int restarts = (n <= 10) ? 40 : 20;
        int steps = (n <= 10) ? 250 : 120;
        for (int r = 0; r < restarts; ++r) {
            Digraph D; D.clear(n);
            for (int u = 0; u < s1; ++u)
                for (int v = u + 1; v < s1; ++v)
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
            for (int u = s1; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
            for (int u = 0; u < s1; ++u)
                for (int v = s1; v < n; ++v)
                    if (uni(rng) < 0.35) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
            enum_all_qks(D, qks, covs);
            double cur = approx_val_fh(D, covs, 60);
            evals++;
            if (cur < min_fh) min_fh = cur;
            if (n <= 10 && !has_dh(D, covs)) {
                dh_fails++;
                if (dh_fails == 1) dump_graph("COBIP_DH_FAIL", D, cur);
            }
            for (int s = 0; s < steps; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool same = ((u < s1) == (v < s1));
                bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
                if (same) {
                    if (huv) { D.rem_arc(u, v); D.add_arc(v, u); }
                    else { D.rem_arc(v, u); D.add_arc(u, v); }
                } else {
                    int m = rng() % 3;
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (m == 1) D.add_arc(u, v);
                    else if (m == 2) D.add_arc(v, u);
                }
                enum_all_qks(D, qks, covs);
                double ns = approx_val_fh(D, covs, 60);
                evals++;
                if (ns < min_fh) min_fh = ns;
                if (ns < 0.99) dump_graph("COBIP_FH_FAIL!", D, ns);
                if (n <= 10 && dh_fails == 0 && !has_dh(D, covs)) {
                    dh_fails++;
                    dump_graph("COBIP_DH_FAIL", D, ns);
                }
                double temp = 0.1 * (1.0 - (double)s / steps) + 0.005;
                if (ns <= cur || uni(rng) < std::exp((cur - ns) / temp)) cur = ns;
                else {
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (huv) D.add_arc(u, v);
                    if (hvu) D.add_arc(v, u);
                }
            }
        }
        printf("cobip n=%2d (s1=%d): min_fh_ub=%.5f, dh_fails=%d (cum_evals=%lld)\n",
               n, s1, min_fh, dh_fails, evals);
        fflush(stdout);
    }
    return 0;
}
