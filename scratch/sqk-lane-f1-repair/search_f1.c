#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define MAXN 16
#define MAXQ 4096

typedef struct {
    int n;
    uint32_t out[MAXN];
} Digraph;

static uint32_t rng_state = 123456789u;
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

// Compute all QKs of D[sub_mask]
static int qk_buf[MAXQ];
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
    if (k == 0) {
        out_qks[0] = 0;
        return 1;
    }
    uint32_t sub_out[MAXN] = {0};
    uint32_t sub_in[MAXN] = {0};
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
    for (int i = k - 1; i >= 0; i--) {
        suf_r2[i] = suf_r2[i + 1] | sub_r2[verts_arr[i]];
    }
    target_mask = sub_mask;
    qk_cnt = 0;
    dfs_qk(0, k, 0, 0, 0);
    for (int i = 0; i < qk_cnt; i++) out_qks[i] = qk_buf[i];
    return qk_cnt;
}

// Compute F1(D) closed out-neighborhoods (deduplicated) and count of extending vertices
static int get_f1_covs(const Digraph *D, uint32_t *covs, int *out_ext_verts) {
    int n = D->n;
    uint32_t full = (1u << n) - 1u;
    uint32_t in_mask[MAXN] = {0};
    uint32_t r2[MAXN] = {0};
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
    int n_cov = 0;
    int ext_verts = 0;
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
                // Deduplicate
                int dup = 0;
                for (int j = 0; j < n_cov; j++) {
                    if (covs[j] == cov) { dup = 1; break; }
                }
                if (!dup && n_cov < MAXQ) covs[n_cov++] = cov;
            }
        }
        if (found_v) ext_verts++;
    }
    *out_ext_verts = ext_verts;
    return n_cov;
}

// Fast approximate game value via Multiplicative Weights (returns upper bound on val(F1) since it finds a good f)
static double approx_val(int n, const uint32_t *covs, int n_cov, int iters) {
    if (n_cov == 0) return 0.0;
    // Check if any vertex is never covered
    uint32_t union_cov = 0;
    for (int i = 0; i < n_cov; i++) union_cov |= covs[i];
    if (union_cov != ((1u << n) - 1u)) return 0.0;

    double w[MAXN];
    for (int i = 0; i < n; i++) w[i] = 1.0 / n;
    double best_upper = 1.0;
    double eta = 0.5;
    for (int t = 0; t < iters; t++) {
        // Find cov maximizing w . cov
        double max_val = -1.0;
        int best_j = 0;
        for (int j = 0; j < n_cov; j++) {
            uint32_t c = covs[j];
            double s = 0.0;
            while (c) {
                int v = __builtin_ctz(c);
                s += w[v];
                c &= c - 1;
            }
            if (s > max_val) { max_val = s; best_j = j; }
        }
        if (max_val < best_upper) best_upper = max_val;
        if (best_upper < 0.4999) return best_upper;
        // Penalize vertices in covs[best_j]
        double step = eta / sqrt((double)(t + 1));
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

static void print_graph(const Digraph *D, double val, int ext_verts, int n_cov) {
    printf("FOUND! n=%d, approx_val=%.6f, ext_verts=%d, n_cov=%d, arcs=[", D->n, val, ext_verts, n_cov);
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
    for (int oriented_only = 0; oriented_only <= 1; oriented_only++) {
        printf("=== Simulated Annealing (oriented_only=%d) ===\n", oriented_only);
        for (int n = 7; n <= 12; n++) {
            double global_best_val = 2.0;
            int global_min_ext = n;
            Digraph best_D;
            int restarts = (n <= 9) ? 80 : (n <= 10 ? 50 : 25);
            int steps = (n <= 9) ? 1500 : (n <= 10 ? 1000 : 600);

            for (int r = 0; r < restarts; r++) {
                Digraph D;
                D.n = n;
                memset(D.out, 0, sizeof(D.out));
                double p = 0.2 + 0.5 * rand01();
                for (int u = 0; u < n; u++) {
                    for (int v = u + 1; v < n; v++) {
                        if (oriented_only) {
                            double x = rand01();
                            if (x < p * 0.5) D.out[u] |= (1u << v);
                            else if (x < p) D.out[v] |= (1u << u);
                        } else {
                            if (rand01() < p) D.out[u] |= (1u << v);
                            if (rand01() < p) D.out[v] |= (1u << u);
                        }
                    }
                }
                int ext_v;
                int nc = get_f1_covs(&D, covs, &ext_v);
                double cur_val = approx_val(n, covs, nc, 60);
                // Alternate between minimizing val and minimizing ext_v
                int mode = r % 2;
                double cur_score = (mode == 0) ? cur_val : (cur_val + 0.05 * ext_v);

                for (int s = 0; s < steps; s++) {
                    int u = xorshift32() % n;
                    int v = xorshift32() % (n - 1);
                    if (v >= u) v++;
                    uint32_t old_u = D.out[u], old_v = D.out[v];
                    if (oriented_only) {
                        int has_uv = (D.out[u] >> v) & 1u;
                        int has_vu = (D.out[v] >> u) & 1u;
                        int state = has_uv ? 1 : (has_vu ? 2 : 0);
                        int nstate = (state + 1 + (xorshift32() & 1)) % 3;
                        D.out[u] &= ~(1u << v);
                        D.out[v] &= ~(1u << u);
                        if (nstate == 1) D.out[u] |= (1u << v);
                        else if (nstate == 2) D.out[v] |= (1u << u);
                    } else {
                        D.out[u] ^= (1u << v);
                    }
                    int next_ext;
                    int next_nc = get_f1_covs(&D, covs, &next_ext);
                    double next_val = approx_val(n, covs, next_nc, 60);
                    double next_score = (mode == 0) ? next_val : (next_val + 0.05 * next_ext);

                    double temp = 0.08 * (1.0 - (double)s / steps) + 0.002;
                    if (next_score <= cur_score || rand01() < exp((cur_score - next_score) / temp)) {
                        cur_score = next_score;
                        cur_val = next_val;
                        ext_v = next_ext;
                        if (next_ext < global_min_ext) global_min_ext = next_ext;
                        if (next_val < global_best_val) {
                            global_best_val = next_val;
                            best_D = D;
                            if (next_val < 0.5001) {
                                double exact_check = approx_val(n, covs, next_nc, 400);
                                if (exact_check < 0.5001) {
                                    print_graph(&D, exact_check, next_ext, next_nc);
                                }
                            }
                        }
                    } else {
                        D.out[u] = old_u;
                        D.out[v] = old_v;
                    }
                }
            }
            int ext_v;
            int nc = get_f1_covs(&best_D, covs, &ext_v);
            double refined = approx_val(n, covs, nc, 500);
            printf("  n=%2d: best_approx_val=%.6f (min_ext_verts=%d, best_D ext_verts=%d, n_cov=%d)\n",
                   n, refined, global_min_ext, ext_v, nc);
            if (refined < 0.52) {
                print_graph(&best_D, refined, ext_v, nc);
            }
            fflush(stdout);
        }
    }
    return 0;
}
