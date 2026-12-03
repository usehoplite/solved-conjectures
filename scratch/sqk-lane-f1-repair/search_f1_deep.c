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

static uint32_t rng_state = 987654321u;
static inline uint32_t xorshift32(void) {
    uint32_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    rng_state = x;
    return x;
}
static inline double rand01(void) {
    return (xorshift32() & 0xFFFFFF) / (double)0x1000000;
}

static uint32_t qk_buf[MAXQ];
static int qk_cnt;
static int verts_arr[MAXN];
static uint32_t sub_adj[MAXN];
static uint32_t sub_r2[MAXN];
static uint32_t suf_r2[MAXN + 1];
static uint32_t target_mask;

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
    int n = D->n;
    int k = 0;
    for (int v = 0; v < n; v++) {
        if ((sub_mask >> v) & 1u) verts_arr[k++] = v;
    }
    if (k == 0) { out_qks[0] = 0; return 1; }
    uint32_t sub_out[MAXN] = {0}, sub_in[MAXN] = {0};
    for (int i = 0; i < k; i++) {
        int u = verts_arr[i];
        sub_out[u] = D->out[u] & sub_mask;
        uint32_t m = sub_out[u];
        while (m) {
            int w = __builtin_ctz(m);
            sub_in[w] |= (1u << u);
            m &= m - 1;
        }
    }
    for (int i = 0; i < k; i++) {
        int u = verts_arr[i];
        sub_adj[u] = sub_out[u] | sub_in[u];
        uint32_t r2 = (1u << u) | sub_out[u];
        uint32_t m = sub_out[u];
        while (m) {
            int w = __builtin_ctz(m);
            r2 |= sub_out[w];
            m &= m - 1;
        }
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

static int get_f1_covs(const Digraph *D, uint32_t *covs, int *out_ext_verts, int *out_min_vert_cov) {
    int n = D->n;
    uint32_t full = (1u << n) - 1u;
    uint32_t in_mask[MAXN] = {0}, r2[MAXN] = {0};
    for (int u = 0; u < n; u++) {
        uint32_t m = D->out[u];
        uint32_t ru = (1u << u) | m;
        while (m) {
            int w = __builtin_ctz(m);
            in_mask[w] |= (1u << u);
            ru |= D->out[w];
            m &= m - 1;
        }
        r2[u] = ru;
    }
    uint32_t qmv[MAXQ];
    int n_cov = 0, ext_verts = 0;
    for (int v = 0; v < n; v++) {
        uint32_t mv = full & ~((1u << v) | D->out[v] | in_mask[v]);
        int nq = get_all_qks(D, mv, qmv);
        int found_v = 0;
        for (int i = 0; i < nq; i++) {
            uint32_t q = qmv[i];
            uint32_t reach = r2[v];
            uint32_t m = q;
            while (m) {
                int w = __builtin_ctz(m);
                reach |= r2[w];
                m &= m - 1;
            }
            if (reach == full) {
                found_v = 1;
                uint32_t cov = (1u << v) | D->out[v];
                m = q;
                while (m) {
                    int w = __builtin_ctz(m);
                    cov |= (1u << w) | D->out[w];
                    m &= m - 1;
                }
                int dup = 0;
                for (int j = 0; j < n_cov; j++) if (covs[j] == cov) { dup = 1; break; }
                if (!dup && n_cov < MAXQ) covs[n_cov++] = cov;
            }
        }
        if (found_v) ext_verts++;
    }
    int min_vc = n_cov;
    for (int u = 0; u < n; u++) {
        int c = 0;
        for (int j = 0; j < n_cov; j++) if ((covs[j] >> u) & 1u) c++;
        if (c < min_vc) min_vc = c;
    }
    *out_ext_verts = ext_verts;
    *out_min_vert_cov = min_vc;
    return n_cov;
}

static double approx_val(int n, const uint32_t *covs, int n_cov, int iters) {
    if (n_cov == 0) return 0.0;
    uint32_t union_cov = 0;
    for (int i = 0; i < n_cov; i++) union_cov |= covs[i];
    if (union_cov != ((1u << n) - 1u)) return 0.0;
    double w[MAXN];
    for (int i = 0; i < n; i++) w[i] = 1.0 / n;
    double best_upper = 1.0;
    for (int t = 0; t < iters; t++) {
        double max_val = -1.0;
        int best_j = 0;
        for (int j = 0; j < n_cov; j++) {
            uint32_t c = covs[j];
            double s = 0.0;
            while (c) { s += w[__builtin_ctz(c)]; c &= c - 1; }
            if (s > max_val) { max_val = s; best_j = j; }
        }
        if (max_val < best_upper) best_upper = max_val;
        if (best_upper < 0.4999) return best_upper;
        double step = 0.6 / sqrt((double)(t + 1));
        double sum_w = 0.0;
        uint32_t c = covs[best_j];
        for (int v = 0; v < n; v++) {
            if ((c >> v) & 1u) w[v] *= exp(-step);
            sum_w += w[v];
        }
        for (int v = 0; v < n; v++) w[v] /= sum_w;
    }
    return best_upper;
}

static void print_graph(const char *tag, const Digraph *D, double val, int ext_verts, int min_vc, int n_cov) {
    printf("[%s] n=%d, approx_val=%.6f, ext_verts=%d, min_vc=%d, n_cov=%d, arcs=[", tag, D->n, val, ext_verts, min_vc, n_cov);
    int first = 1;
    for (int u = 0; u < D->n; u++) {
        for (int v = 0; v < D->n; v++) {
            if ((D->out[u] >> v) & 1u) {
                if (!first) printf(",");
                printf("(%d,%d)", u, v);
                first = 0;
            }
        }
    }
    printf("]\n");
    fflush(stdout);
}

int main(void) {
    uint32_t covs[MAXQ];
    printf("=== Pure minimization of (min_vc, ext_verts, approx_val) ===\n");
    for (int n = 7; n <= 13; n++) {
        int best_ext = n + 1, best_min_vc = 999999;
        double best_val = 2.0;
        Digraph best_ext_D, best_vc_D;
        int restarts = (n <= 10) ? 120 : 50;
        int steps = (n <= 10) ? 2000 : 1000;
        for (int r = 0; r < restarts; r++) {
            Digraph D;
            D.n = n;
            memset(D.out, 0, sizeof(D.out));
            int oriented = r & 1;
            double p = 0.25 + 0.45 * rand01();
            for (int u = 0; u < n; u++) {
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
            int ext_v, min_vc;
            int nc = get_f1_covs(&D, covs, &ext_v, &min_vc);
            int mode = (r / 2) % 3;
            // mode 0: minimize ext_v; mode 1: minimize min_vc; mode 2: minimize val
            double cur_score = (mode == 0) ? (double)ext_v :
                               (mode == 1) ? ((double)min_vc + 0.01 * nc) :
                               approx_val(n, covs, nc, 50);

            for (int s = 0; s < steps; s++) {
                int u = xorshift32() % n;
                int v = xorshift32() % (n - 1);
                if (v >= u) v++;
                uint32_t old_u = D.out[u], old_v = D.out[v];
                if (oriented) {
                    int st = ((D.out[u] >> v) & 1u) ? 1 : (((D.out[v] >> u) & 1u) ? 2 : 0);
                    int nst = (st + 1 + (xorshift32() & 1)) % 3;
                    D.out[u] &= ~(1u << v); D.out[v] &= ~(1u << u);
                    if (nst == 1) D.out[u] |= (1u << v);
                    else if (nst == 2) D.out[v] |= (1u << u);
                } else {
                    D.out[u] ^= (1u << v);
                }
                int next_ext, next_mvc;
                int next_nc = get_f1_covs(&D, covs, &next_ext, &next_mvc);
                double next_score;
                if (mode == 0) next_score = (double)next_ext;
                else if (mode == 1) next_score = (double)next_mvc + 0.01 * next_nc;
                else next_score = approx_val(n, covs, next_nc, 50);

                double temp = (mode == 2 ? 0.06 : 0.6) * (1.0 - (double)s / steps) + 0.01;
                if (next_score <= cur_score || rand01() < exp((cur_score - next_score) / temp)) {
                    cur_score = next_score;
                    if (next_ext < best_ext) { best_ext = next_ext; best_ext_D = D; }
                    if (next_mvc < best_min_vc) { best_min_vc = next_mvc; best_vc_D = D; }
                    if (next_ext == 0 || next_mvc == 0) {
                        double val = approx_val(n, covs, next_nc, 400);
                        print_graph("COUNTEREXAMPLE!", &D, val, next_ext, next_mvc, next_nc);
                        return 0;
                    }
                    if (mode == 2 && next_score < best_val) {
                        double val = approx_val(n, covs, next_nc, 300);
                        if (val < best_val) {
                            best_val = val;
                            if (val < 0.5001) {
                                print_graph("LOW_VAL!", &D, val, next_ext, next_mvc, next_nc);
                                return 0;
                            }
                        }
                    }
                } else {
                    D.out[u] = old_u; D.out[v] = old_v;
                }
            }
        }
        int e1, m1, nc1 = get_f1_covs(&best_ext_D, covs, &e1, &m1);
        double v1 = approx_val(n, covs, nc1, 300);
        int e2, m2, nc2 = get_f1_covs(&best_vc_D, covs, &e2, &m2);
        double v2 = approx_val(n, covs, nc2, 300);
        printf("n=%2d: min_ext=%d (val=%.4f, nc=%d) | min_vc=%d (val=%.4f, ext=%d, nc=%d) | best_val=%.4f\n",
               n, e1, v1, nc1, m2, v2, e2, nc2, best_val);
        fflush(stdout);
    }
    return 0;
}
