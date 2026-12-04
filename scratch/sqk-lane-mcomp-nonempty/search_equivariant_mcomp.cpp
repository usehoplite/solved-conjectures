#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], all_mask;
    void init(int N) {
        n = N;
        all_mask = (N == 32) ? ~0u : ((1u << N) - 1u);
        for (int i = 0; i < N; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
};

inline uint32_t npp_vertex(const Digraph &D, int u) {
    uint32_t r = (1u << u) | D.out[u], o = D.out[u];
    while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= D.out[v]; }
    return r;
}

inline uint32_t nmm_vertex(const Digraph &D, int b) {
    uint32_t r = (1u << b) | D.in[b], i = D.in[b];
    while (i) { int v = __builtin_ctz(i); i &= i - 1; r |= D.in[v]; }
    return r;
}

inline bool is_qk_induced(const Digraph &D, uint32_t sub, uint32_t S) {
    uint32_t cov = S, x = S;
    while (x) {
        int v = __builtin_ctz(x); x &= x - 1;
        uint32_t o1 = D.out[v] & sub;
        cov |= o1;
        uint32_t y = o1;
        while (y) { int w = __builtin_ctz(y); y &= y - 1; cov |= (D.out[w] & sub); }
    }
    return (cov & sub) == sub;
}

struct CheckRes { int valid_cnt, total_cnt, bcnt; bool capped; };

void dfs_qks(const Digraph &D, uint32_t sub, uint32_t cur, uint32_t avail,
             const uint32_t *nmm_B, int bcnt, CheckRes &res, int cap) {
    if (res.total_cnt >= cap) { res.capped = true; return; }
    if (avail == 0) {
        if (is_qk_induced(D, sub, cur)) {
            res.total_cnt++;
            bool ok = true;
            for (int i = 0; i < bcnt; ++i) if ((cur & nmm_B[i]) == 0) { ok = false; break; }
            if (ok) res.valid_cnt++;
        }
        return;
    }
    int v = __builtin_ctz(avail);
    uint32_t rest = avail & ~(1u << v);
    dfs_qks(D, sub, cur, rest, nmm_B, bcnt, res, cap);
    if (res.capped) return;
    uint32_t adj_v = (D.out[v] | D.in[v]) & sub;
    dfs_qks(D, sub, cur | (1u << v), rest & ~adj_v, nmm_B, bcnt, res, cap);
}

CheckRes eval_vertex_fast(const Digraph &D, int u, const uint32_t *nmm, int cap = 5000) {
    uint32_t npp_u = npp_vertex(D, u);
    uint32_t B = D.in[u] & ~npp_u;
    int bcnt = __builtin_popcount(B);
    if (B == 0) return {1, 1, 0, false};
    uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
    if (M == 0) return {0, 1, bcnt, false};
    uint32_t nmm_B[32];
    int bi = 0;
    uint32_t bt = B;
    while (bt) {
        int b = __builtin_ctz(bt); bt &= bt - 1;
        uint32_t nm = nmm[b] & M;
        if (nm == 0) return {0, 1, bcnt, false};
        nmm_B[bi++] = nm;
    }
    CheckRes res = {0, 0, bcnt, false};
    bool semi = true;
    uint32_t tmp = M;
    while (tmp) {
        int v = __builtin_ctz(tmp); tmp &= tmp - 1;
        if (((D.out[v] | D.in[v] | (1u << v)) & M) != M) { semi = false; break; }
    }
    if (semi) {
        uint32_t t = M;
        while (t) {
            int v = __builtin_ctz(t); t &= t - 1;
            if (is_qk_induced(D, M, 1u << v)) {
                res.total_cnt++;
                bool ok = true;
                for (int i = 0; i < bi; ++i) if (((1u << v) & nmm_B[i]) == 0) { ok = false; break; }
                if (ok) res.valid_cnt++;
            }
        }
        return res;
    }
    dfs_qks(D, M, 0, M, nmm_B, bi, res, cap);
    return res;
}

// Build Z_m-equivariant digraph on k layers (n = k*m)
// intra[i] in 0..(1<<m)-1 (bit 0 unused), inter[i][j] in 0..(1<<m)-1
void build_equiv(int k, int m, const vector<int> &intra, const vector<vector<int>> &inter, Digraph &D) {
    D.init(k * m);
    for (int i = 0; i < k; ++i) {
        for (int c = 0; c < m; ++c) {
            int u = i * m + c;
            for (int d = 1; d < m; ++d) {
                if ((intra[i] >> d) & 1) D.add_arc(u, i * m + (c + d) % m);
            }
            for (int j = 0; j < k; ++j) {
                if (i == j) continue;
                for (int d = 0; d < m; ++d) {
                    if ((inter[i][j] >> d) & 1) D.add_arc(u, j * m + (c + d) % m);
                }
            }
        }
    }
}

void search_equiv(int k, int m, bool allow_digons, mt19937_64 &rng) {
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };
    int n = k * m;
    int best_valid_orbits = k + 1;
    Digraph bestD; bestD.init(n);
    int evals = 0;

    int restarts = 50;
    int steps = 1500;

    for (int r = 0; r < restarts; ++r) {
        vector<int> intra(k, 0);
        vector<vector<int>> inter(k, vector<int>(k, 0));
        double p = 0.25 + 0.45 * (r % 5) / 4.0;
        for (int i = 0; i < k; ++i) {
            for (int d = 1; d <= m / 2; ++d) {
                int id = m - d;
                if (d == id) {
                    if (allow_digons && rand_real() < p) intra[i] |= (1 << d);
                } else if (rand_real() < p) {
                    if (allow_digons && rand_real() < 0.2) intra[i] |= (1 << d) | (1 << id);
                    else if (rng() & 1) intra[i] |= (1 << d);
                    else intra[i] |= (1 << id);
                }
            }
        }
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                for (int d = 0; d < m; ++d) {
                    int id = (m - d) % m;
                    if (rand_real() < p) {
                        if (allow_digons && rand_real() < 0.2) {
                            inter[i][j] |= (1 << d); inter[j][i] |= (1 << id);
                        } else if (rng() & 1) inter[i][j] |= (1 << d);
                        else inter[j][i] |= (1 << id);
                    }
                }
            }
        }

        auto eval = [&](const Digraph &D, int &vo, bool &any_cap) -> double {
            uint32_t nmm[32];
            for (int b = 0; b < D.n; ++b) nmm[b] = nmm_vertex(D, b);
            vo = 0; any_cap = false;
            int b0 = 0;
            double rat_sum = 0.0;
            for (int i = 0; i < k; ++i) {
                CheckRes c = eval_vertex_fast(D, i * m, nmm, 4000);
                if (c.capped) any_cap = true;
                if (c.bcnt == 0) b0++;
                if (c.valid_cnt > 0 || c.capped) {
                    vo++;
                    rat_sum += c.capped ? 1.0 : ((double)c.valid_cnt / max(1, c.total_cnt));
                }
            }
            return 200.0 * b0 + 100.0 * vo + 20.0 * rat_sum;
        };

        Digraph D;
        build_equiv(k, m, intra, inter, D);
        int cur_vo = 0; bool cur_cap = false;
        double curE = eval(D, cur_vo, cur_cap);
        evals++;
        if (!cur_cap && cur_vo < best_valid_orbits) { best_valid_orbits = cur_vo; bestD = D; }
        if (best_valid_orbits == 0) break;

        for (int s = 0; s < steps; ++s) {
            double T = 30.0 * pow(0.01, (double)s / steps);
            auto old_intra = intra;
            auto old_inter = inter;
            if (rng() % (k + 1) == 0) {
                // mutate intra
                int i = rng() % k;
                int d = 1 + rng() % (m / 2);
                int id = m - d;
                intra[i] &= ~((1 << d) | (1 << id));
                if (d == id) {
                    if (allow_digons && (rng() & 1)) intra[i] |= (1 << d);
                } else {
                    int mode = allow_digons ? (rng() % 4) : (rng() % 3);
                    if (mode == 1) intra[i] |= (1 << d);
                    else if (mode == 2) intra[i] |= (1 << id);
                    else if (mode == 3) intra[i] |= (1 << d) | (1 << id);
                }
            } else {
                // mutate inter
                int i = rng() % k, j = rng() % (k - 1); if (j >= i) j++;
                if (i > j) swap(i, j);
                int d = rng() % m;
                int id = (m - d) % m;
                inter[i][j] &= ~(1 << d);
                inter[j][i] &= ~(1 << id);
                int mode = allow_digons ? (rng() % 4) : (rng() % 3);
                if (mode == 1) inter[i][j] |= (1 << d);
                else if (mode == 2) inter[j][i] |= (1 << id);
                else if (mode == 3) { inter[i][j] |= (1 << d); inter[j][i] |= (1 << id); }
            }
            build_equiv(k, m, intra, inter, D);
            int nxt_vo = 0; bool nxt_cap = false;
            double nxtE = eval(D, nxt_vo, nxt_cap);
            evals++;
            if (!nxt_cap && nxt_vo == 0) {
                // Exact re-verify with huge cap!
                uint32_t nmm[32];
                for (int b = 0; b < D.n; ++b) nmm[b] = nmm_vertex(D, b);
                bool really_empty = true;
                for (int i = 0; i < k; ++i) {
                    CheckRes c = eval_vertex_fast(D, i * m, nmm, 500000);
                    if (c.capped || c.valid_cnt > 0) { really_empty = false; break; }
                }
                if (really_empty) {
                    best_valid_orbits = 0; bestD = D;
                    break;
                }
            }
            if (nxtE <= curE || rand_real() < exp(-(nxtE - curE) / T)) {
                curE = nxtE;
                if (!nxt_cap && nxt_vo < best_valid_orbits) { best_valid_orbits = nxt_vo; bestD = D; }
            } else {
                intra = old_intra; inter = old_inter;
            }
        }
        if (best_valid_orbits == 0) break;
    }
    cout << "Z_" << m << "-equiv k=" << k << " (n=" << setw(2) << n << ") "
         << (allow_digons ? "[dig]" : "[ori]") << " evals=" << setw(6) << evals
         << " min_valid_orbits=" << best_valid_orbits << "\n";
    if (best_valid_orbits == 0) {
        cout << "!!! FOUND EMPTY M-COMPLETION (n=" << n << ") !!!\nadj = [";
        for (int i = 0; i < n; ++i) { if (i) cout << ", "; cout << bestD.out[i]; }
        cout << "]\n";
    }
}

int main() {
    mt19937_64 rng(31415926);
    for (int dig = 0; dig <= 1; ++dig) {
        for (int k : {3, 4, 5, 6, 7}) search_equiv(k, 3, dig == 1, rng);
        for (int k : {3, 4, 5}) search_equiv(k, 5, dig == 1, rng);
    }
    return 0;
}
