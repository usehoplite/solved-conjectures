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

// Enumerate all QKs of induced subdigraph D[mask]
void enum_qks_sub(const Digraph& D, u32 mask, std::vector<u32>& qks) {
    qks.clear();
    if (mask == 0) { qks.push_back(0); return; }
    u32 npp[32];
    u32 m = mask;
    while (m) {
        int i = __builtin_ctz(m);
        m &= m - 1;
        u32 o1 = D.out[i] & mask;
        u32 r = (1u << i) | o1;
        u32 t = o1;
        while (t) { int y = __builtin_ctz(t); t &= t - 1; r |= (D.out[y] & mask); }
        npp[i] = r;
    }
    int verts[32], nv = 0;
    m = mask;
    while (m) { verts[nv++] = __builtin_ctz(m); m &= m - 1; }
    auto dfs = [&](auto&& self, int pos, u32 cur, u32 forbid, u32 dom2) -> void {
        if (pos == nv) {
            if (dom2 == mask) qks.push_back(cur);
            return;
        }
        u32 pot = dom2;
        for (int j = pos; j < nv; ++j) {
            int v = verts[j];
            if (!((forbid >> v) & 1u)) pot |= npp[v];
        }
        if (pot != mask) return;
        int v = verts[pos];
        if (!((forbid >> v) & 1u)) {
            u32 nf = forbid | (1u << v) | ((D.out[v] | D.in[v]) & mask);
            self(self, pos + 1, cur | (1u << v), nf, dom2 | npp[v]);
        }
        self(self, pos + 1, cur, forbid | (1u << v), dom2);
    };
    dfs(dfs, 0, 0, 0, 0);
}

double approx_val_fh_cl(const Digraph& D, int iters = 70) {
    int n = D.n;
    u32 all_m = D.all_mask();
    std::vector<std::vector<u32>> cl_covs(n);
    std::vector<u32> sub_qks;
    for (int x = 0; x < n; ++x) {
        u32 nxp = (1u << x) | D.out[x];
        u32 rem = all_m & ~nxp;
        enum_qks_sub(D, rem, sub_qks);
        for (u32 qp : sub_qks) {
            u32 q = (qp & D.in[x]) ? qp : (qp | (1u << x));
            u32 c1 = q, t = q;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; c1 |= D.out[u]; }
            cl_covs[x].push_back(c1);
        }
        // deduplicate
        std::sort(cl_covs[x].begin(), cl_covs[x].end());
        cl_covs[x].erase(std::unique(cl_covs[x].begin(), cl_covs[x].end()), cl_covs[x].end());
    }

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
            for (u32 c : cl_covs[x]) {
                double v = 0.0;
                u32 t = c & ~(1u << x);
                while (t) { int y = __builtin_ctz(t); t &= t - 1; v += Wx[y]; }
                if (v > best_v) { best_v = v; best_c = c; }
            }
            sum_best += best_v;
            chosen[x] = best_c;
        }
        if (sum_best < best_ub) best_ub = sum_best;
        if (best_ub < 0.99) return best_ub;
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
    std::mt19937 rng(2026);
    std::uniform_real_distribution<double> uni(0.0, 1.0);
    long long evals = 0;

    struct Job { const char* name; int mode; int n; int s1; int restarts; int steps; };
    // mode 0 = general oriented, 1 = general digons, 2 = cobip, 3 = 4col
    std::vector<Job> jobs = {
        {"gen_ori_n6",  0,  6, 0, 40, 200},
        {"gen_ori_n8",  0,  8, 0, 40, 250},
        {"gen_ori_n10", 0, 10, 0, 30, 200},
        {"gen_dig_n7",  1,  7, 0, 40, 200},
        {"gen_dig_n9",  1,  9, 0, 30, 200},
        {"cobip_n8",    2,  8, 4, 40, 250},
        {"cobip_n10",   2, 10, 5, 30, 200},
        {"4col_n8",     3,  8, 0, 40, 250},
        {"4col_n10",    3, 10, 0, 30, 200},
    };

    for (auto& jb : jobs) {
        double min_v = 10.0;
        bool hit = false;
        for (int r = 0; r < jb.restarts && !hit; ++r) {
            Digraph D; D.clear(jb.n);
            double p = 0.25 + 0.45 * ((r % 4) / 3.0);
            if (jb.mode == 2) {
                for (int u = 0; u < jb.s1; ++u)
                    for (int v = u + 1; v < jb.s1; ++v)
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                for (int u = jb.s1; u < jb.n; ++u)
                    for (int v = u + 1; v < jb.n; ++v)
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                for (int u = 0; u < jb.s1; ++u)
                    for (int v = jb.s1; v < jb.n; ++v)
                        if (uni(rng) < p) { if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u); }
            } else {
                for (int u = 0; u < jb.n; ++u)
                    for (int v = u + 1; v < jb.n; ++v) {
                        if (jb.mode == 3 && (u % 4) == (v % 4)) continue;
                        if (jb.mode == 1) {
                            if (uni(rng) < p) D.add_arc(u, v);
                            if (uni(rng) < p) D.add_arc(v, u);
                        } else {
                            if (uni(rng) < p) { if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u); }
                        }
                    }
            }
            double cur = approx_val_fh_cl(D, 50);
            evals++;
            if (cur < min_v) min_v = cur;
            if (cur < 0.99) { dump_graph(jb.name, D, cur); hit = true; break; }
            for (int s = 0; s < jb.steps && !hit; ++s) {
                int u = rng() % jb.n, v = rng() % jb.n;
                if (u == v) continue;
                if (jb.mode == 3 && (u % 4) == (v % 4)) continue;
                bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
                if (jb.mode == 2 && ((u < jb.s1) == (v < jb.s1))) {
                    if (huv) { D.rem_arc(u, v); D.add_arc(v, u); }
                    else { D.rem_arc(v, u); D.add_arc(u, v); }
                } else if (jb.mode == 1) {
                    if (huv) D.rem_arc(u, v); else D.add_arc(u, v);
                } else {
                    int m = rng() % 3;
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (m == 1) D.add_arc(u, v);
                    else if (m == 2) D.add_arc(v, u);
                }
                double ns = approx_val_fh_cl(D, 50);
                evals++;
                if (ns < min_v) min_v = ns;
                if (ns < 0.99) { dump_graph(jb.name, D, ns); hit = true; break; }
                double temp = 0.08 * (1.0 - (double)s / jb.steps) + 0.005;
                if (ns <= cur || uni(rng) < std::exp((cur - ns) / temp)) cur = ns;
                else {
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (huv) D.add_arc(u, v);
                    if (hvu) D.add_arc(v, u);
                }
            }
        }
        printf("%-12s: min_val_FH(CL_x)=%.5f (cum_evals=%lld)\n", jb.name, min_v, evals);
        fflush(stdout);
    }
    return 0;
}
