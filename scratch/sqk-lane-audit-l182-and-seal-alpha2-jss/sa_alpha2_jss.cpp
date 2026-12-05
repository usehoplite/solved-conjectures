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

static inline bool has_gen_in_dom(const Digraph& g) {
    for (int u = 0; u < g.n; ++u) {
        uint32_t nu = g.out[u];
        while (nu) {
            int v = __builtin_ctz(nu);
            nu &= nu - 1;
            uint32_t need = g.in[u] & ~(1u << v);
            if ((need & ~g.in[v]) != 0) continue;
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

struct QK { uint32_t mask, cov1; };

static int get_qks_alpha2(const Digraph& g, QK* qks) {
    uint32_t full = (1u << g.n) - 1u;
    int cnt = 0;
    uint32_t c1[16], c2[16];
    for (int i = 0; i < g.n; ++i) {
        c1[i] = g.out[i] | (1u << i);
        uint32_t x = c1[i], l1 = g.out[i];
        while (l1) { int v = __builtin_ctz(l1); l1 &= l1 - 1; x |= g.out[v]; }
        c2[i] = x;
        if (c2[i] == full) qks[cnt++] = {1u << i, c1[i]};
    }
    for (int i = 0; i < g.n; ++i)
        for (int j = i + 1; j < g.n; ++j)
            if (!((g.out[i] | g.in[i]) & (1u << j)) && ((c2[i] | c2[j]) == full))
                qks[cnt++] = {(1u << i) | (1u << j), c1[i] | c1[j]};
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

// Count Strong-P pairs (disjoint QKs with cov1 union == full)
static int count_sp_pairs(int n, const QK* qks, int cnt) {
    uint32_t full = (1u << n) - 1u;
    int sp = 0;
    for (int i = 0; i < cnt; ++i)
        for (int j = i + 1; j < cnt; ++j)
            if ((qks[i].mask & qks[j].mask) == 0 && ((qks[i].cov1 | qks[j].cov1) == full))
                sp++;
    return sp;
}

static double approx_jss(int n, const QK* qks, int cnt, int iters = 300) {
    if (cnt == 0) return 0.0;
    int m = 2 * n;
    double w[32];
    for (int k = 0; k < m; ++k) w[k] = 1.0 / m;
    double avg[32] = {0};
    for (int t = 1; t <= iters; ++t) {
        int bq = 0; double bv = -1.0;
        for (int q = 0; q < cnt; ++q) {
            double val = 0.0;
            uint32_t c = qks[q].cov1, mk = qks[q].mask;
            for (int v = 0; v < n; ++v) {
                if (c & (1u << v)) val += w[v];
                if (!(mk & (1u << v))) val += w[n + v];
            }
            if (val > bv) { bv = val; bq = q; }
        }
        uint32_t c = qks[bq].cov1, mk = qks[bq].mask;
        double sw = 0.0, step = 0.3 / sqrt((double)t);
        for (int v = 0; v < n; ++v) {
            double s1 = (c & (1u << v)) ? 1.0 : 0.0;
            double s2 = !(mk & (1u << v)) ? 1.0 : 0.0;
            avg[v] += s1; avg[n + v] += s2;
            w[v] *= exp(-step * s1); w[n + v] *= exp(-step * s2);
            sw += w[v] + w[n + v];
        }
        for (int k = 0; k < m; ++k) w[k] /= sw;
    }
    double mn = 1.0;
    for (int k = 0; k < m; ++k) mn = min(mn, avg[k] / iters);
    return mn;
}

int main() {
    mt19937_64 rng(2026);
    QK qks[256];
    for (int n : {7, 8, 9, 10}) {
        int found_non_sp = 0, found_non_sp_nogid = 0;
        int found_non_sp_diam3 = 0, found_non_sp_diam3_nogid = 0;
        double best_tau = 1.0;
        Digraph best_g; best_g.n = 0;
        Digraph best_nogid_d3; best_nogid_d3.n = 0;
        double best_tau_nogid_d3 = 1.0;
        int restarts = (n <= 8) ? 500 : 400;
        for (int r = 0; r < restarts; ++r) {
            bool ori = (r % 2 == 0);
            // Random initial tournament
            Digraph g; g.n = n;
            memset(g.out, 0, sizeof(g.out));
            memset(g.in, 0, sizeof(g.in));
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) { g.out[i] |= 1u << j; g.in[j] |= 1u << i; }
                    else { g.out[j] |= 1u << i; g.in[i] |= 1u << j; }
            int cnt = get_qks_alpha2(g, qks);
            double cur_score = count_sp_pairs(n, qks, cnt) + 0.02 * cnt;
            for (int step = 0; step < 800; ++step) {
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                uint32_t ou = g.out[u], ov = g.out[v], iu = g.in[u], iv = g.in[v];
                int state = (((g.out[u] >> v) & 1) << 1) | ((g.out[v] >> u) & 1);
                int nstate;
                if (ori) {
                    // states 0, 1, 2
                    nstate = (state + 1 + (rng() % 2)) % 3;
                } else {
                    nstate = (state + 1 + (rng() % 3)) % 4;
                }
                if (nstate & 2) { g.out[u] |= 1u << v; g.in[v] |= 1u << u; }
                else { g.out[u] &= ~(1u << v); g.in[v] &= ~(1u << u); }
                if (nstate & 1) { g.out[v] |= 1u << u; g.in[u] |= 1u << v; }
                else { g.out[v] &= ~(1u << u); g.in[u] &= ~(1u << v); }

                if (!alpha_le_2(g) || !is_sc(g)) {
                    g.out[u] = ou; g.out[v] = ov; g.in[u] = iu; g.in[v] = iv;
                    continue;
                }
                int ncnt = get_qks_alpha2(g, qks);
                int sp = count_sp_pairs(n, qks, ncnt);
                double ns = sp + 0.02 * ncnt;
                if (sp == 0) {
                    found_non_sp++;
                    bool gid = has_gen_in_dom(g);
                    bool diam3 = false;
                    uint32_t full = (1u << n) - 1u;
                    for (int i = 0; i < n; ++i) {
                        uint32_t c2 = g.out[i] | (1u << i), l1 = g.out[i];
                        while (l1) { int w = __builtin_ctz(l1); l1 &= l1 - 1; c2 |= g.out[w]; }
                        if (c2 != full) { diam3 = true; break; }
                    }
                    if (!gid) found_non_sp_nogid++;
                    if (diam3) found_non_sp_diam3++;
                    if (diam3 && !gid) found_non_sp_diam3_nogid++;
                    double tau = approx_jss(n, qks, ncnt, 400);
                    if (tau < best_tau) {
                        best_tau = tau; best_g = g;
                    }
                    if (diam3 && !gid && tau < best_tau_nogid_d3) {
                        best_tau_nogid_d3 = tau; best_nogid_d3 = g;
                    }
                }
                double T = 1.5 * (1.0 - (double)step / 800.0) + 0.05;
                if (ns <= cur_score || uniform_real_distribution<double>(0,1)(rng) < exp((cur_score - ns) / T)) {
                    cur_score = ns;
                } else {
                    g.out[u] = ou; g.out[v] = ov; g.in[u] = iu; g.in[v] = iv;
                }
            }
        }
        cout << "n=" << n << " non_sp=" << found_non_sp
             << " nogid=" << found_non_sp_nogid
             << " d3=" << found_non_sp_diam3
             << " d3_nogid=" << found_non_sp_diam3_nogid
             << " best_tau=" << fixed << setprecision(4) << best_tau
             << " best_tau_d3_nogid=" << best_tau_nogid_d3 << "\n";
        if (best_g.n > 0) {
            cout << "  best_g out:";
            for (int i = 0; i < best_g.n; ++i) cout << " " << best_g.out[i];
            cout << " gid=" << has_gen_in_dom(best_g) << "\n";
        }
        if (best_nogid_d3.n > 0) {
            cout << "  best_d3_nogid out:";
            for (int i = 0; i < best_nogid_d3.n; ++i) cout << " " << best_nogid_d3.out[i];
            cout << "\n";
        }
    }
    return 0;
}
