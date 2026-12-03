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

static uint32_t rng_state = 135792468u;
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

// Compute fraction of F1 sets covering vertex 0, and whether 0 is ever covered
static void eval_vertex0(const Digraph *D, int *out_cov0, int *out_total_f1, int *out_ext0) {
    int n = D->n;
    uint32_t full = (1u << n) - 1u;
    uint32_t in_mask[MAXN] = {0}, r2[MAXN] = {0};
    for (int u = 0; u < n; u++) {
        uint32_t m = D->out[u], ru = (1u << u) | m;
        while (m) { int w = __builtin_ctz(m); in_mask[w] |= (1u << u); ru |= D->out[w]; m &= m - 1; }
        r2[u] = ru;
    }
    uint32_t qmv[MAXQ];
    int cov0 = 0, total = 0, ext0 = 0;
    for (int v = 0; v < n; v++) {
        uint32_t mv = full & ~((1u << v) | D->out[v] | in_mask[v]);
        int nq = get_all_qks(D, mv, qmv);
        for (int i = 0; i < nq; i++) {
            uint32_t q = qmv[i], reach = r2[v], m = q;
            while (m) { int w = __builtin_ctz(m); reach |= r2[w]; m &= m - 1; }
            if (reach == full) {
                total++;
                if (v == 0) ext0 = 1;
                uint32_t cov = (1u << v) | D->out[v];
                m = q;
                while (m) { int w = __builtin_ctz(m); cov |= (1u << w) | D->out[w]; m &= m - 1; }
                if (cov & 1u) cov0++;
            }
        }
    }
    *out_cov0 = cov0;
    *out_total_f1 = total;
    *out_ext0 = ext0;
}

static void print_graph(const char *tag, const Digraph *D, int cov0, int total, int ext0) {
    printf("[%s] n=%d, cov0=%d, total_f1=%d, ext0=%d, arcs=[", tag, D->n, cov0, total, ext0);
    int first = 1;
    for (int u = 0; u < D->n; u++)
        for (int v = 0; v < D->n; v++)
            if ((D->out[u] >> v) & 1u) { if (!first) printf(","); printf("(%d,%d)", u, v); first = 0; }
    printf("]\n");
    fflush(stdout);
}

int main(void) {
    // Seed with 7-vertex C3-blocker on vertex 0:
    // 1,2,3 -> 0; 4->5->6->4; 4->1, 5->2, 6->3.
    printf("=== Trying to make vertex 0 NEVER 1-covered by F1(D) ===\n");
    for (int n = 7; n <= 13; n++) {
        int best_cov0 = 999999;
        Digraph best_D;
        int restarts = (n <= 10) ? 120 : 60;
        int steps = (n <= 10) ? 2000 : 1000;
        for (int r = 0; r < restarts; r++) {
            Digraph D;
            D.n = n;
            memset(D.out, 0, sizeof(D.out));
            // Seed blocker on 0
            D.out[1] |= (1u << 0); D.out[2] |= (1u << 0); D.out[3] |= (1u << 0);
            D.out[4] |= (1u << 5) | (1u << 1);
            D.out[5] |= (1u << 6) | (1u << 2);
            D.out[6] |= (1u << 4) | (1u << 3);
            double p = 0.2 + 0.4 * rand01();
            for (int u = 0; u < n; u++) {
                for (int v = 0; v < n; v++) {
                    if (u == v) continue;
                    if (u < 7 && v < 7) continue;
                    if (rand01() < p) D.out[u] |= (1u << v);
                }
            }
            int cov0, total, ext0;
            eval_vertex0(&D, &cov0, &total, &ext0);
            double cur_score = (double)cov0 + 2.0 * ext0 + 0.001 * total;
            for (int s = 0; s < steps; s++) {
                int u = xorshift32() % n, v = xorshift32() % (n - 1);
                if (v >= u) v++;
                uint32_t ou = D.out[u];
                D.out[u] ^= (1u << v);
                int nc0, ntot, ne0;
                eval_vertex0(&D, &nc0, &ntot, &ne0);
                double nscore = (double)nc0 + 2.0 * ne0 + 0.001 * ntot;
                double temp = 0.8 * (1.0 - (double)s / steps) + 0.02;
                if (nscore <= cur_score || rand01() < exp((cur_score - nscore) / temp)) {
                    cur_score = nscore;
                    if (nc0 < best_cov0) {
                        best_cov0 = nc0;
                        best_D = D;
                        if (nc0 == 0) {
                            print_graph("ZERO_COV0_COUNTEREXAMPLE!", &D, nc0, ntot, ne0);
                            return 0;
                        }
                    }
                } else {
                    D.out[u] = ou;
                }
            }
        }
        int c0, tot, e0;
        eval_vertex0(&best_D, &c0, &tot, &e0);
        printf("n=%2d: best_cov0=%d (total_f1=%d, ext0=%d)\n", n, c0, tot, e0);
        if (c0 <= 1) print_graph("NEAR_ZERO", &best_D, c0, tot, e0);
        fflush(stdout);
    }
    return 0;
}
