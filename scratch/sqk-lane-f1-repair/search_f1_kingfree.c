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

static uint32_t rng_state = 246813579u;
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

static int get_f1_stats(const Digraph *D, uint32_t *covs, int *out_ext, int *out_mvc, int *out_kings) {
    int n = D->n;
    uint32_t full = (1u << n) - 1u;
    uint32_t in_mask[MAXN] = {0}, r2[MAXN] = {0};
    int kings = 0;
    for (int u = 0; u < n; u++) {
        uint32_t m = D->out[u], ru = (1u << u) | m;
        while (m) { int w = __builtin_ctz(m); in_mask[w] |= (1u << u); ru |= D->out[w]; m &= m - 1; }
        r2[u] = ru;
        if (ru == full) kings++;
    }
    uint32_t qmv[MAXQ];
    int n_cov = 0, ext_verts = 0;
    for (int v = 0; v < n; v++) {
        uint32_t mv = full & ~((1u << v) | D->out[v] | in_mask[v]);
        int nq = get_all_qks(D, mv, qmv);
        int found_v = 0;
        for (int i = 0; i < nq; i++) {
            uint32_t q = qmv[i], reach = r2[v], m = q;
            while (m) { int w = __builtin_ctz(m); reach |= r2[w]; m &= m - 1; }
            if (reach == full) {
                found_v = 1;
                uint32_t cov = (1u << v) | D->out[v];
                m = q;
                while (m) { int w = __builtin_ctz(m); cov |= (1u << w) | D->out[w]; m &= m - 1; }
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
    *out_ext = ext_verts;
    *out_mvc = min_vc;
    *out_kings = kings;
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

static void print_graph(const char *tag, const Digraph *D, double val, int ext, int mvc, int kings, int nc) {
    printf("[%s] n=%d, val=%.6f, ext=%d, mvc=%d, kings=%d, nc=%d, arcs=[", tag, D->n, val, ext, mvc, kings, nc);
    int first = 1;
    for (int u = 0; u < D->n; u++)
        for (int v = 0; v < D->n; v++)
            if ((D->out[u] >> v) & 1u) { if (!first) printf(","); printf("(%d,%d)", u, v); first = 0; }
    printf("]\n");
    fflush(stdout);
}

int main(void) {
    uint32_t covs[MAXQ];
    for (int n = 8; n <= 14; n++) {
        int best_ext = n + 1, best_mvc = 999999;
        double best_val = 2.0;
        Digraph best_ext_D, best_mvc_D, best_val_D;
        int restarts = (n <= 11) ? 100 : 40;
        int steps = (n <= 11) ? 1500 : 800;
        for (int r = 0; r < restarts; r++) {
            Digraph D;
            D.n = n;
            memset(D.out, 0, sizeof(D.out));
            int oriented = r & 1;
            double p = 0.15 + 0.35 * rand01();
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
            int ext, mvc, kings;
            int nc = get_f1_stats(&D, covs, &ext, &mvc, &kings);
            int mode = (r / 2) % 3;
            double cur_score = (mode == 0) ? (ext + 3.0 * kings) :
                               (mode == 1) ? (mvc + 3.0 * kings + 0.01 * nc) :
                               (approx_val(n, covs, nc, 50) + 0.2 * kings);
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
                int ne, nm, nk;
                int nnc = get_f1_stats(&D, covs, &ne, &nm, &nk);
                double nscore;
                if (mode == 0) nscore = ne + 3.0 * nk;
                else if (mode == 1) nscore = nm + 3.0 * nk + 0.01 * nnc;
                else nscore = approx_val(n, covs, nnc, 50) + 0.2 * nk;

                double temp = (mode == 2 ? 0.05 : 0.6) * (1.0 - (double)s / steps) + 0.01;
                if (nscore <= cur_score || rand01() < exp((cur_score - nscore) / temp)) {
                    cur_score = nscore;
                    if (nk == 0 && ne < best_ext) { best_ext = ne; best_ext_D = D; }
                    if (nk == 0 && nm < best_mvc) { best_mvc = nm; best_mvc_D = D; }
                    if (ne == 0 || nm == 0) {
                        double val = approx_val(n, covs, nnc, 400);
                        print_graph("COUNTEREXAMPLE!", &D, val, ne, nm, nk, nnc);
                        return 0;
                    }
                    if (mode == 2 && nk == 0 && nscore < best_val) {
                        double val = approx_val(n, covs, nnc, 300);
                        if (val < best_val) {
                            best_val = val; best_val_D = D;
                            if (val < 0.5001) {
                                print_graph("LOW_VAL!", &D, val, ne, nm, nk, nnc);
                                return 0;
                            }
                        }
                    }
                } else {
                    D.out[u] = ou; D.out[v] = ov;
                }
            }
        }
        printf("n=%2d: kingfree min_ext=%d, min_mvc=%d, best_val=%.4f\n", n, best_ext, best_mvc, best_val);
        if (best_ext <= 2) {
            int e, m, k, nc = get_f1_stats(&best_ext_D, covs, &e, &m, &k);
            print_graph("LOW_EXT", &best_ext_D, approx_val(n, covs, nc, 300), e, m, k, nc);
        }
        if (best_val < 0.56) {
            int e, m, k, nc = get_f1_stats(&best_val_D, covs, &e, &m, &k);
            print_graph("LOW_VAL_CAND", &best_val_D, best_val, e, m, k, nc);
        }
        fflush(stdout);
    }
    return 0;
}
