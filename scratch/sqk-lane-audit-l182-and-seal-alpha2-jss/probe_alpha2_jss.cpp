#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
};

static inline bool is_sc(const Digraph& g) {
    uint32_t full = (1u << g.n) - 1u;
    uint32_t vis = 1u, fr = 1u;
    while (fr) {
        uint32_t nxt = 0, f = fr;
        while (f) { int v = __builtin_ctz(f); f &= f - 1; nxt |= g.out[v]; }
        fr = nxt & ~vis;
        vis |= fr;
    }
    if (vis != full) return false;
    vis = 1u; fr = 1u;
    while (fr) {
        uint32_t nxt = 0, f = fr;
        while (f) { int v = __builtin_ctz(f); f &= f - 1; nxt |= g.in[v]; }
        fr = nxt & ~vis;
        vis |= fr;
    }
    return vis == full;
}

static inline bool alpha_le_2(const Digraph& g) {
    uint32_t adj[16];
    for (int i = 0; i < g.n; ++i) adj[i] = g.out[i] | g.in[i] | (1u << i);
    uint32_t full = (1u << g.n) - 1u;
    for (int i = 0; i < g.n; ++i) {
        uint32_t non_i = full & ~adj[i];
        uint32_t tmp = non_i;
        while (tmp) {
            int j = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if (j <= i) continue;
            if ((non_i & ~adj[j]) != 0) return false;
        }
    }
    return true;
}

static inline int get_diam_info(const Digraph& g, bool& has_case_a, bool& has_case_b) {
    uint32_t full = (1u << g.n) - 1u;
    int max_d = 0;
    has_case_a = false;
    has_case_b = false;
    for (int i = 0; i < g.n; ++i) {
        uint32_t c1 = g.out[i] | (1u << i);
        uint32_t c2 = c1;
        uint32_t l1 = g.out[i];
        while (l1) { int v = __builtin_ctz(l1); l1 &= l1 - 1; c2 |= g.out[v]; }
        uint32_t far = full & ~c2;
        if (far) {
            max_d = 3;
            uint32_t f = far;
            while (f) {
                int j = __builtin_ctz(f);
                f &= f - 1;
                if (g.out[j] & (1u << i)) has_case_b = true;
                else has_case_a = true;
            }
        } else if (c1 != full) {
            max_d = max(max_d, 2);
        } else {
            max_d = max(max_d, 1);
        }
    }
    return max_d;
}

static inline bool has_gen_in_dom(const Digraph& g) {
    for (int u = 0; u < g.n; ++u) {
        uint32_t nu = g.out[u];
        while (nu) {
            int v = __builtin_ctz(nu);
            nu &= nu - 1;
            // Check N^-(u) \ {v} <= N^-(v)
            uint32_t need = g.in[u] & ~(1u << v);
            if ((need & ~g.in[v]) != 0) continue;
            // Check D - v is source-free
            bool sf = true;
            for (int w = 0; w < g.n; ++w) {
                if (w == v) continue;
                if ((g.in[w] & ~(1u << v)) == 0) { sf = false; break; }
            }
            if (sf) return true;
        }
    }
    return false;
}

struct QK {
    uint32_t mask;
    uint32_t cov1;
};

static int get_qks_alpha2(const Digraph& g, QK* qks) {
    uint32_t full = (1u << g.n) - 1u;
    int cnt = 0;
    uint32_t c1[16], c2[16];
    for (int i = 0; i < g.n; ++i) {
        c1[i] = g.out[i] | (1u << i);
        uint32_t x = c1[i], l1 = g.out[i];
        while (l1) { int v = __builtin_ctz(l1); l1 &= l1 - 1; x |= g.out[v]; }
        c2[i] = x;
        if (c2[i] == full) {
            qks[cnt++] = {1u << i, c1[i]};
        }
    }
    for (int i = 0; i < g.n; ++i) {
        for (int j = i + 1; j < g.n; ++j) {
            if ((g.out[i] & (1u << j)) || (g.out[j] & (1u << i))) continue;
            if ((c2[i] | c2[j]) == full) {
                qks[cnt++] = {(1u << i) | (1u << j), c1[i] | c1[j]};
            }
        }
    }
    return cnt;
}

static bool has_strong_p(int n, const QK* qks, int cnt) {
    uint32_t full = (1u << n) - 1u;
    for (int i = 0; i < cnt; ++i)
        for (int j = i + 1; j < cnt; ++j)
            if ((qks[i].mask & qks[j].mask) == 0 && ((qks[i].cov1 | qks[j].cov1) == full))
                return true;
    return false;
}

// Approximate JSS value tau*(D) via multiplicative weights (fast lower/upper bound)
// JSS holds iff max_mu min_v min(Pr[v in N^+[Q]], 1 - Pr[v in Q]) >= 0.5
static double approx_jss(int n, const QK* qks, int cnt, int iters = 400) {
    if (cnt == 0) return 0.0;
    int m = 2 * n; // 0..n-1: cov1[v], n..2n-1: not-in-Q[v]
    double w[32];
    for (int k = 0; k < m; ++k) w[k] = 1.0 / m;
    double avg_score[32] = {0};
    double eta = 0.25;
    for (int t = 1; t <= iters; ++t) {
        int best_q = 0;
        double best_val = -1.0;
        for (int q = 0; q < cnt; ++q) {
            double val = 0.0;
            uint32_t c = qks[q].cov1;
            uint32_t mk = qks[q].mask;
            for (int v = 0; v < n; ++v) {
                if (c & (1u << v)) val += w[v];
                if (!(mk & (1u << v))) val += w[n + v];
            }
            if (val > best_val) { best_val = val; best_q = q; }
        }
        uint32_t c = qks[best_q].cov1;
        uint32_t mk = qks[best_q].mask;
        double sum_w = 0.0;
        double step = eta / sqrt((double)t);
        for (int v = 0; v < n; ++v) {
            double s1 = (c & (1u << v)) ? 1.0 : 0.0;
            double s2 = !(mk & (1u << v)) ? 1.0 : 0.0;
            avg_score[v] += s1;
            avg_score[n + v] += s2;
            w[v] *= exp(-step * s1);
            w[n + v] *= exp(-step * s2);
            sum_w += w[v] + w[n + v];
        }
        for (int k = 0; k < m; ++k) w[k] /= sum_w;
    }
    double mn = 1.0;
    for (int k = 0; k < m; ++k) mn = min(mn, avg_score[k] / iters);
    return mn;
}

static Digraph random_alpha2(int n, mt19937_64& rng, bool oriented, double p_nonedge, double p_digon) {
    Digraph g;
    g.n = n;
    memset(g.out, 0, sizeof(g.out));
    memset(g.in, 0, sizeof(g.in));
    // Start from a tournament/semicomplete, then delete some edges while preserving alpha<=2
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            pairs.push_back({i, j});
            double r = uniform_real_distribution<double>(0, 1)(rng);
            if (!oriented && r < p_digon) {
                g.out[i] |= 1u << j; g.in[j] |= 1u << i;
                g.out[j] |= 1u << i; g.in[i] |= 1u << j;
            } else if (rng() & 1) {
                g.out[i] |= 1u << j; g.in[j] |= 1u << i;
            } else {
                g.out[j] |= 1u << i; g.in[i] |= 1u << j;
            }
        }
    }
    shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [i, j] : pairs) {
        if (uniform_real_distribution<double>(0, 1)(rng) < p_nonedge) {
            uint32_t oi = g.out[i], oj = g.out[j], ii = g.in[i], ij = g.in[j];
            g.out[i] &= ~(1u << j); g.in[j] &= ~(1u << i);
            g.out[j] &= ~(1u << i); g.in[i] &= ~(1u << j);
            if (!alpha_le_2(g)) {
                g.out[i] = oi; g.out[j] = oj; g.in[i] = ii; g.in[j] = ij;
            }
        }
    }
    return g;
}

int main() {
    mt19937_64 rng(42);
    QK qks[128];
    for (int n : {7, 8, 9, 10, 11}) {
        long long sc_cnt = 0, diam3_cnt = 0, no_gid_cnt = 0, non_sp_cnt = 0;
        long long case_b_only = 0, case_b_only_no_gid = 0;
        double min_tau = 1.0;
        Digraph best_g; best_g.n = 0;
        int trials = (n <= 9) ? 40000 : 25000;
        for (int t = 0; t < trials; ++t) {
            bool ori = (t % 2 == 0);
            double p_ne = 0.15 + 0.55 * (t % 5) / 4.0;
            double p_dig = ori ? 0.0 : (0.1 + 0.3 * ((t / 2) % 3) / 2.0);
            Digraph g = random_alpha2(n, rng, ori, p_ne, p_dig);
            if (!is_sc(g)) continue;
            sc_cnt++;
            bool ca, cb;
            int dm = get_diam_info(g, ca, cb);
            if (dm < 3) continue;
            diam3_cnt++;
            if (!ca && cb) case_b_only++;
            bool gid = has_gen_in_dom(g);
            if (gid) continue;
            no_gid_cnt++;
            if (!ca && cb) case_b_only_no_gid++;
            int cnt = get_qks_alpha2(g, qks);
            if (!has_strong_p(n, qks, cnt)) {
                non_sp_cnt++;
                double tau = approx_jss(n, qks, cnt, 500);
                if (tau < min_tau) { min_tau = tau; best_g = g; }
            }
        }
        cout << "n=" << n
             << " sc=" << sc_cnt
             << " diam>=3=" << diam3_cnt
             << " no_gid=" << no_gid_cnt
             << " caseB_only=" << case_b_only
             << " caseB_no_gid=" << case_b_only_no_gid
             << " non_sp(no_gid)=" << non_sp_cnt
             << " min_tau=" << fixed << setprecision(4) << min_tau << "\n";
        if (best_g.n > 0) {
            cout << "  witness n=" << best_g.n << " out_masks:";
            for (int i = 0; i < best_g.n; ++i) cout << " " << best_g.out[i];
            cout << "\n";
        }
    }
    return 0;
}
