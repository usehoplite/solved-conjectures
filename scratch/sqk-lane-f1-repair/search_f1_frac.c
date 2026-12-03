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

static uint32_t rng_state = 314159265u;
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

static void eval_f1_minfrac(const Digraph *D, double *out_min_frac, int *out_min_c, int *out_total) {
    int n = D->n;
    uint32_t full = (1u << n) - 1u;
    uint32_t in_mask[MAXN] = {0}, r2[MAXN] = {0};
    for (int u = 0; u < n; u++) {
        uint32_t m = D->out[u], ru = (1u << u) | m;
        while (m) { int w = __builtin_ctz(m); in_mask[w] |= (1u << u); ru |= D->out[w]; m &= m - 1; }
        r2[u] = ru;
    }
    uint32_t qmv[MAXQ];
    int total = 0;
    int cov_cnt[MAXN] = {0};
    for (int v = 0; v < n; v++) {
        uint32_t mv = full & ~((1u << v) | D->out[v] | in_mask[v]);
        int nq = get_all_qks(D, mv, qmv);
        for (int i = 0; i < nq; i++) {
            uint32_t q = qmv[i], reach = r2[v], m = q;
            while (m) { int w = __builtin_ctz(m); reach |= r2[w]; m &= m - 1; }
            if (reach == full) {
                total++;
                uint32_t cov = (1u << v) | D->out[v];
                m = q;
                while (m) { int w = __builtin_ctz(m); cov |= (1u << w) | D->out[w]; m &= m - 1; }
                uint32_t c = cov;
                while (c) { cov_cnt[__builtin_ctz(c)]++; c &= c - 1; }
            }
        }
    }
    if (total == 0) { *out_min_frac = 0.0; *out_min_c = 0; *out_total = 0; return; }
    int mc = total;
    for (int u = 0; u < n; u++) if (cov_cnt[u] < mc) mc = cov_cnt[u];
    *out_min_frac = (double)mc / (double)total;
    *out_min_c = mc;
    *out_total = total;
}

static void print_graph(const char *tag, const Digraph *D, double frac, int mc, int tot) {
    printf("[%s] n=%d, min_frac=%.6f (%d/%d), arcs=[", tag, D->n, frac, mc, tot);
    int first = 1;
    for (int u = 0; u < D->n; u++)
        for (int v = 0; v < D->n; v++)
            if ((D->out[u] >> v) & 1u) { if (!first) printf(","); printf("(%d,%d)", u, v); first = 0; }
    printf("]\n");
    fflush(stdout);
}

int main(void) {
    // First test the 9-vertex hand-crafted seed!
    Digraph seed;
    seed.n = 9;
    memset(seed.out, 0, sizeof(seed.out));
    seed.out[1] |= (1u<<0)|(1u<<7);
    seed.out[2] |= (1u<<0)|(1u<<7);
    seed.out[3] |= (1u<<0)|(1u<<7);
    seed.out[4] |= (1u<<5)|(1u<<1);
    seed.out[5] |= (1u<<6)|(1u<<2);
    seed.out[6] |= (1u<<4)|(1u<<3);
    seed.out[0] |= (1u<<7);
    seed.out[7] |= (1u<<4)|(1u<<5)|(1u<<6)|(1u<<8);
    seed.out[8] |= (1u<<0);
    double sf; int smc, stot;
    eval_f1_minfrac(&seed, &sf, &smc, &stot);
    print_graph("SEED9", &seed, sf, smc, stot);

    for (int n = 8; n <= 13; n++) {
        double best_frac = 2.0;
        Digraph best_D;
        int restarts = (n <= 10) ? 150 : 60;
        int steps = (n <= 10) ? 2000 : 1200;
        for (int r = 0; r < restarts; r++) {
            Digraph D;
            D.n = n;
            memset(D.out, 0, sizeof(D.out));
            if (r % 3 == 0 && n >= 9) {
                // Seed from 9-vertex gadget
                memcpy(D.out, seed.out, sizeof(seed.out));
                for (int u = 0; u < n; u++)
                    for (int v = 0; v < n; v++)
                        if (u != v && (u >= 9 || v >= 9) && rand01() < 0.3)
                            D.out[u] |= (1u << v);
            } else {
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
            }
            double cf; int cmc, ctot;
            eval_f1_minfrac(&D, &cf, &cmc, &ctot);
            for (int s = 0; s < steps; s++) {
                int u = xorshift32() % n, v = xorshift32() % (n - 1);
                if (v >= u) v++;
                uint32_t ou = D.out[u];
                D.out[u] ^= (1u << v);
                double nf; int nmc, ntot;
                eval_f1_minfrac(&D, &nf, &nmc, &ntot);
                double temp = 0.08 * (1.0 - (double)s / steps) + 0.002;
                if (nf <= cf || rand01() < exp((cf - nf) / temp)) {
                    cf = nf; cmc = nmc; ctot = ntot;
                    if (nf < best_frac) {
                        best_frac = nf; best_D = D;
                        if (nmc == 0) {
                            print_graph("COUNTEREXAMPLE_VAL_ZERO!", &D, nf, nmc, ntot);
                            return 0;
                        }
                    }
                } else {
                    D.out[u] = ou;
                }
            }
        }
        double bf; int bmc, btot;
        eval_f1_minfrac(&best_D, &bf, &bmc, &btot);
        printf("n=%2d: best_min_frac=%.6f (%d/%d)\n", n, bf, bmc, btot);
        if (bf < 0.25) print_graph("LOW_FRAC", &best_D, bf, bmc, btot);
        fflush(stdout);
    }
    return 0;
}
