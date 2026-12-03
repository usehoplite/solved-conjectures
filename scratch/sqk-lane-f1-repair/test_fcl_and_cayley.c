#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define MAXN 18
#define MAXQ 8192

typedef struct {
    int n;
    uint32_t out[MAXN];
} Digraph;

static uint32_t rng_state = 5551212u;
static inline uint32_t xorshift32(void) {
    uint32_t x = rng_state;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    rng_state = x;
    return x;
}
static inline double rand01(void) {
    return (xorshift32() & 0xFFFFFF) / (double)0x1000000;
}

static uint32_t qk_buf[MAXQ];
static int qk_cnt;
static int verts_arr[MAXN];
static uint32_t sub_adj[MAXN], sub_r2[MAXN], suf_r2[MAXN + 1], target_mask;

static void dfs_qk(int idx, int k, uint32_t cur_set, uint32_t cur_reach, uint32_t forbidden) {
    if (cur_reach == target_mask) {
        if (qk_cnt < MAXQ) qk_buf[qk_cnt++] = cur_set;
    }
    if (idx == k) return;
    if ((cur_reach | suf_r2[idx]) != target_mask) return;
    int v = verts_arr[idx];
    if (!((forbidden >> v) & 1u)) {
        dfs_qk(idx + 1, k, cur_set | (1u << v), cur_reach | sub_r2[v], forbidden | sub_adj[v] | (1u << v));
    }
    dfs_qk(idx + 1, k, cur_set, cur_reach, forbidden);
}

static int get_all_qks(const Digraph *D, uint32_t sub_mask, uint32_t *out_qks) {
    int n = D->n, k = 0;
    for (int v = 0; v < n; v++) if ((sub_mask >> v) & 1u) verts_arr[k++] = v;
    if (k == 0) { out_qks[0] = 0; return 1; }
    uint32_t sub_out[MAXN] = {0}, sub_in[MAXN] = {0};
    for (int i = 0; i < k; i++) {
        int u = verts_arr[i];
        sub_out[u] = D->out[u] & sub_mask;
        uint32_t m = sub_out[u];
        while (m) { int w = __builtin_ctz(m); sub_in[w] |= (1u << u); m &= m - 1; }
    }
    for (int i = 0; i < k; i++) {
        int u = verts_arr[i];
        sub_adj[u] = sub_out[u] | sub_in[u];
        uint32_t r2 = (1u << u) | sub_out[u], m = sub_out[u];
        while (m) { int w = __builtin_ctz(m); r2 |= sub_out[w]; m &= m - 1; }
        sub_r2[u] = r2;
    }
    suf_r2[k] = 0;
    for (int i = k - 1; i >= 0; i--) suf_r2[i] = suf_r2[i + 1] | sub_r2[verts_arr[i]];
    target_mask = sub_mask;
    qk_cnt = 0;
    dfs_qk(0, k, 0, 0, 0);
    for (int i = 0; i < qk_cnt; i++) out_qks[i] = qk_buf[i];
    return qk_cnt;
}

static int get_fcl_covs(const Digraph *D, uint32_t *covs) {
    int n = D->n;
    uint32_t full = (1u << n) - 1u;
    uint32_t in_mask[MAXN] = {0};
    for (int u = 0; u < n; u++) {
        uint32_t m = D->out[u];
        while (m) { in_mask[__builtin_ctz(m)] |= (1u << u); m &= m - 1; }
    }
    uint32_t qhv[MAXQ];
    int n_cov = 0;
    for (int v = 0; v < n; v++) {
        uint32_t hv = full & ~((1u << v) | D->out[v]);
        int nq = get_all_qks(D, hv, qhv);
        for (int i = 0; i < nq; i++) {
            uint32_t q = qhv[i];
            uint32_t res_q = (q & in_mask[v]) ? q : (q | (1u << v));
            uint32_t cov = res_q, m = res_q;
            while (m) { int w = __builtin_ctz(m); cov |= D->out[w]; m &= m - 1; }
            int dup = 0;
            for (int j = 0; j < n_cov; j++) if (covs[j] == cov) { dup = 1; break; }
            if (!dup && n_cov < MAXQ) covs[n_cov++] = cov;
        }
    }
    return n_cov;
}

static double approx_val(int n, const uint32_t *covs, int n_cov, int iters) {
    if (n_cov == 0) return 0.0;
    uint32_t u = 0;
    for (int i = 0; i < n_cov; i++) u |= covs[i];
    if (u != ((1u << n) - 1u)) return 0.0;
    double w[MAXN];
    for (int i = 0; i < n; i++) w[i] = 1.0 / n;
    double best = 1.0;
    for (int t = 0; t < iters; t++) {
        double mx = -1.0; int bj = 0;
        for (int j = 0; j < n_cov; j++) {
            uint32_t c = covs[j]; double s = 0.0;
            while (c) { s += w[__builtin_ctz(c)]; c &= c - 1; }
            if (s > mx) { mx = s; bj = j; }
        }
        if (mx < best) best = mx;
        if (best < 0.4999) return best;
        double step = 0.6 / sqrt((double)(t + 1)), sw = 0.0;
        uint32_t c = covs[bj];
        for (int v = 0; v < n; v++) {
            if ((c >> v) & 1u) w[v] *= exp(-step);
            sw += w[v];
        }
        for (int v = 0; v < n; v++) w[v] /= sw;
    }
    return best;
}

int main(void) {
    uint32_t covs[MAXQ];
    printf("=== SA minimizing val(F_CL(D)) on n = 6..12 ===\n");
    for (int n = 6; n <= 12; n++) {
        double best_val = 2.0;
        Digraph best_D;
        int restarts = (n <= 9) ? 80 : 40;
        int steps = (n <= 9) ? 1200 : 800;
        for (int r = 0; r < restarts; r++) {
            Digraph D;
            D.n = n;
            memset(D.out, 0, sizeof(D.out));
            int oriented = r & 1;
            double p = 0.2 + 0.4 * rand01();
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if (oriented) {
                        double x = rand01();
                        if (x < p * 0.5) D.out[u] |= (1u << v);
                        else if (x < p) D.out[v] |= (1u << u);
                    } else {
                        if (rand01() < p) D.out[u] |= (1u << v);
                        if (rand01() < p) D.out[v] |= (1u << u);
                    }
                }
            int nc = get_fcl_covs(&D, covs);
            double cv = approx_val(n, covs, nc, 60);
            for (int s = 0; s < steps; s++) {
                int u = xorshift32() % n, v = xorshift32() % (n - 1);
                if (v >= u) v++;
                uint32_t ou = D.out[u], ov = D.out[v];
                if (oriented) {
                    int st = ((D.out[u] >> v) & 1u) ? 1 : (((D.out[v] >> u) & 1u) ? 2 : 0);
                    int nst = (st + 1 + (xorshift32() & 1)) % 3;
                    D.out[u] &= ~(1u << v); D.out[v] &= ~(1u << u);
                    if (nst == 1) D.out[u] |= (1u << v);
                    else if (nst == 2) D.out[v] |= (1u << u);
                } else {
                    D.out[u] ^= (1u << v);
                }
                int nnc = get_fcl_covs(&D, covs);
                double nv = approx_val(n, covs, nnc, 60);
                double temp = 0.05 * (1.0 - (double)s / steps) + 0.002;
                if (nv <= cv || rand01() < exp((cv - nv) / temp)) {
                    cv = nv;
                    if (nv < best_val) {
                        double ref = approx_val(n, covs, nnc, 400);
                        if (ref < best_val) {
                            best_val = ref; best_D = D;
                            if (ref < 0.5001) {
                                printf("F_CL COUNTEREXAMPLE! n=%d, val=%.6f, nc=%d\n", n, ref, nnc);
                                return 0;
                            }
                        }
                    }
                } else {
                    D.out[u] = ou; D.out[v] = ov;
                }
            }
        }
        printf("  n=%2d: best_val(F_CL) = %.6f\n", n, best_val);
        fflush(stdout);
    }
    return 0;
}
