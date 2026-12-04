#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    uint32_t all_mask;

    void init(int n_) {
        n = n_;
        all_mask = (1u << n) - 1u;
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void set_arc(int u, int v, bool on) {
        if (u == v) return;
        if (on) {
            out[u] |= (1u << v);
            in[v] |= (1u << u);
        } else {
            out[u] &= ~(1u << v);
            in[v] &= ~(1u << u);
        }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int u = 0; u < n; ++u) if (in[u] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int u = 0; u < n; ++u) if (out[u] == 0) return false;
        return true;
    }
    int max_in_deg() const {
        int mx = 0;
        for (int u = 0; u < n; ++u) mx = max(mx, __builtin_popcount(in[u]));
        return mx;
    }
    uint32_t Npp(int u) const {
        uint32_t r = out[u] | (1u << u);
        uint32_t tmp = out[u];
        while (tmp) {
            int x = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            r |= out[x];
        }
        return r;
    }
};

static void enum_qks(const Digraph& D, vector<uint32_t>& qks) {
    qks.clear();
    uint32_t npp[20];
    uint32_t adj[20];
    for (int u = 0; u < D.n; ++u) {
        npp[u] = D.Npp(u);
        adj[u] = D.out[u] | D.in[u] | (1u << u);
    }
    uint32_t suf_npp[21];
    suf_npp[D.n] = 0;
    for (int u = D.n - 1; u >= 0; --u) suf_npp[u] = suf_npp[u + 1] | npp[u];

    auto dfs = [&](auto&& self, int idx, uint32_t cur_set, uint32_t cur_cov, uint32_t avail) -> void {
        if (cur_cov == D.all_mask) {
            qks.push_back(cur_set);
        }
        if (idx == D.n) return;
        if ((cur_cov | suf_npp[idx]) != D.all_mask) return;
        if ((avail >> idx) & 1u) {
            self(self, idx + 1, cur_set | (1u << idx), cur_cov | npp[idx], avail & ~adj[idx]);
        }
        self(self, idx + 1, cur_set, cur_cov, avail & ~(1u << idx));
    };
    dfs(dfs, 0, 0, 0, D.all_mask);
}

static double solve_wlqk_lp(int n, const vector<uint32_t>& cov_masks) {
    int k = (int)cov_masks.size();
    if (k == 0) return 0.0;
    uint32_t uni = 0;
    for (uint32_t m : cov_masks) uni |= m;
    if (uni != ((1u << n) - 1u)) return 0.0;

    int m_rows = n + 1;
    int num_vars = k + 1 + m_rows;
    int cols = num_vars + 1;
    vector<double> T((m_rows + 1) * cols, 0.0);
    vector<int> basis(m_rows);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < k; ++j) {
            if ((cov_masks[j] >> i) & 1u) T[i * cols + j] = -1.0;
        }
        T[i * cols + k] = 1.0;
        T[i * cols + (k + 1 + i)] = 1.0;
        basis[i] = k + 1 + i;
    }
    for (int j = 0; j < k; ++j) T[n * cols + j] = 1.0;
    T[n * cols + (k + 1 + n)] = 1.0;
    T[n * cols + (cols - 1)] = 1.0;
    basis[n] = k + 1 + n;
    T[m_rows * cols + k] = -1.0;

    for (int iter = 0; iter < 1500; ++iter) {
        int enter = -1;
        for (int c = 0; c < num_vars; ++c) {
            if (T[m_rows * cols + c] < -1e-10) {
                enter = c;
                break;
            }
        }
        if (enter == -1) break;
        int leave = -1;
        double min_ratio = 1e100;
        for (int r = 0; r < m_rows; ++r) {
            double a = T[r * cols + enter];
            if (a > 1e-11) {
                double ratio = T[r * cols + (cols - 1)] / a;
                if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && basis[r] < basis[leave])) {
                    min_ratio = ratio;
                    leave = r;
                }
            }
        }
        if (leave == -1) break;
        double inv_piv = 1.0 / T[leave * cols + enter];
        for (int c = 0; c < cols; ++c) T[leave * cols + c] *= inv_piv;
        for (int r = 0; r <= m_rows; ++r) {
            if (r == leave) continue;
            double f = T[r * cols + enter];
            if (fabs(f) > 1e-15) {
                for (int c = 0; c < cols; ++c) T[r * cols + c] -= f * T[leave * cols + c];
            }
        }
        basis[leave] = enter;
    }
    return T[m_rows * cols + (cols - 1)];
}

static double solve_sim_lp(int n, const vector<uint32_t>& cov_masks, const vector<int>& qk_sizes) {
    int k = (int)cov_masks.size();
    if (k == 0) return 0.0;
    bool has_le_half = false;
    for (int sz : qk_sizes) if (2 * sz <= n) { has_le_half = true; break; }
    if (!has_le_half) return 0.0;

    int m_rows = n + 2;
    int num_vars = k + 1 + m_rows;
    int cols = num_vars + 1;
    vector<double> T((m_rows + 1) * cols, 0.0);
    vector<int> basis(m_rows);

    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < k; ++j) {
            if ((cov_masks[j] >> i) & 1u) T[i * cols + j] = -1.0;
        }
        T[i * cols + k] = 1.0;
        T[i * cols + (k + 1 + i)] = 1.0;
        basis[i] = k + 1 + i;
    }
    for (int j = 0; j < k; ++j) T[n * cols + j] = (double)qk_sizes[j] - 0.5 * n;
    T[n * cols + (k + 1 + n)] = 1.0;
    basis[n] = k + 1 + n;

    for (int j = 0; j < k; ++j) T[(n + 1) * cols + j] = 1.0;
    T[(n + 1) * cols + (k + 1 + n + 1)] = 1.0;
    T[(n + 1) * cols + (cols - 1)] = 1.0;
    basis[n + 1] = k + 1 + n + 1;

    T[m_rows * cols + k] = -1.0;

    for (int iter = 0; iter < 2500; ++iter) {
        int enter = -1;
        for (int c = 0; c < num_vars; ++c) {
            if (T[m_rows * cols + c] < -1e-10) {
                enter = c;
                break;
            }
        }
        if (enter == -1) break;
        int leave = -1;
        double min_ratio = 1e100;
        for (int r = 0; r < m_rows; ++r) {
            double a = T[r * cols + enter];
            if (a > 1e-11) {
                double ratio = T[r * cols + (cols - 1)] / a;
                if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && basis[r] < basis[leave])) {
                    min_ratio = ratio;
                    leave = r;
                }
            }
        }
        if (leave == -1) break;
        double inv_piv = 1.0 / T[leave * cols + enter];
        for (int c = 0; c < cols; ++c) T[leave * cols + c] *= inv_piv;
        for (int r = 0; r <= m_rows; ++r) {
            if (r == leave) continue;
            double f = T[r * cols + enter];
            if (fabs(f) > 1e-15) {
                for (int c = 0; c < cols; ++c) T[r * cols + c] -= f * T[leave * cols + c];
            }
        }
        basis[leave] = enter;
    }
    return T[m_rows * cols + (cols - 1)];
}

struct Target2Eval {
    double small_wlqk;
    double sim_val;
    int num_qks;
    int num_small_qks;
};

static Target2Eval evaluate_target2(const Digraph& D) {
    vector<uint32_t> qks;
    enum_qks(D, qks);
    vector<uint32_t> all_cov, small_cov;
    vector<int> all_sz;
    all_cov.reserve(qks.size());
    small_cov.reserve(qks.size());
    all_sz.reserve(qks.size());
    int half = D.n / 2;
    for (uint32_t q : qks) {
        uint32_t cov = q;
        uint32_t tmp = q;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            cov |= D.out[u];
        }
        int sz = __builtin_popcount(q);
        all_cov.push_back(cov);
        all_sz.push_back(sz);
        if (sz <= half) small_cov.push_back(cov);
    }
    double sw = solve_wlqk_lp(D.n, small_cov);
    double sv = solve_sim_lp(D.n, all_cov, all_sz);
    return {sw, sv, (int)qks.size(), (int)small_cov.size()};
}

static void print_digraph(const Digraph& D, const Target2Eval& e, const char* tag) {
    printf("[%s] n=%d sf=%d sinkf=%d D-=%d qks=%d small_qks=%d small_wlqk=%.9f sim=%.9f\n",
           tag, D.n, (int)D.is_source_free(), (int)D.is_sink_free(), D.max_in_deg(),
           e.num_qks, e.num_small_qks, e.small_wlqk, e.sim_val);
    printf("arcs = [");
    bool first = true;
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.has_arc(u, v)) {
                if (!first) printf(", ");
                printf("(%d,%d)", u, v);
                first = false;
            }
        }
    }
    printf("]\n");
}

int main() {
    mt19937_64 rng(20261204222ULL);

    printf("=== Explicit Sink-Bearing Tests ===\n");
    for (int k = 1; k <= 8; ++k) {
        Digraph D;
        D.init(3 + k);
        D.set_arc(0, 1, true); D.set_arc(1, 2, true); D.set_arc(2, 0, true);
        for (int s = 3; s < 3 + k; ++s) {
            D.set_arc(0, s, true); D.set_arc(1, s, true); D.set_arc(2, s, true);
        }
        auto e = evaluate_target2(D);
        printf("C_3 + %d sinks (all->s): small_wlqk=%.6f, sim=%.6f (qks=%d, small=%d)\n",
               k, e.small_wlqk, e.sim_val, e.num_qks, e.num_small_qks);

        Digraph D2;
        D2.init(3 + k);
        D2.set_arc(0, 1, true); D2.set_arc(1, 2, true); D2.set_arc(2, 0, true);
        for (int s = 3; s < 3 + k; ++s) D2.set_arc(0, s, true);
        auto e2 = evaluate_target2(D2);
        printf("C_3 + %d sinks (0->s):   small_wlqk=%.6f, sim=%.6f (qks=%d, small=%d)\n",
               k, e2.small_wlqk, e2.sim_val, e2.num_qks, e2.num_small_qks);
    }

    printf("\n=== SA Attack on Small-QK WLQK and Sim(D) ===\n");
    double best_sw_sf = 1.0, best_sw_sinkf = 1.0;
    double best_sim_sf = 1.0, best_sim_sinkf = 1.0;
    Digraph D_sw_sf, D_sw_sinkf, D_sim_sf, D_sim_sinkf;
    Target2Eval E_sw_sf, E_sw_sinkf, E_sim_sf, E_sim_sinkf;
    D_sw_sf.n = D_sw_sinkf.n = D_sim_sf.n = D_sim_sinkf.n = 0;

    int total_evals = 0;
    for (int mode = 0; mode < 7; ++mode) {
        bool allow_digons = (mode == 1 || mode == 3 || mode == 5);
        bool req_sink_free = (mode == 2 || mode == 3 || mode == 4 || mode == 5);
        bool target_sim = (mode >= 4);
        double mode_min_sw = 1.0, mode_min_sim = 1.0;
        int mode_evals = 0;

        for (int n = 6; n <= 11; ++n) {
            int restarts = (n <= 9) ? 80 : 40;
            int steps = (n <= 9) ? 300 : 200;

            for (int r = 0; r < restarts; ++r) {
                Digraph D;
                D.init(n);
                for (int i = 0; i < n; ++i) D.set_arc(i, (i + 1) % n, true);
                double p_edge = 0.15 + 0.55 * (double)(r % 5) / 4.0;
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
                        if (uniform_real_distribution<double>(0, 1)(rng) < p_edge) {
                            if (allow_digons && (rng() % 3 == 0)) {
                                D.set_arc(u, v, true); D.set_arc(v, u, true);
                            } else if (rng() & 1) {
                                D.set_arc(u, v, true);
                            } else {
                                D.set_arc(v, u, true);
                            }
                        }
                    }
                }
                auto cur = evaluate_target2(D);
                double cur_E = target_sim ? cur.sim_val : cur.small_wlqk;

                for (int s = 0; s < steps; ++s) {
                    double T = 0.05 * pow(0.01, (double)s / steps);
                    int u = rng() % n;
                    int v = rng() % (n - 1);
                    if (v >= u) v++;
                    if (u > v) swap(u, v);

                    bool old_uv = D.has_arc(u, v);
                    bool old_vu = D.has_arc(v, u);
                    int old_st = (old_uv ? 1 : 0) | (old_vu ? 2 : 0);
                    int cand_st = allow_digons ? (rng() % 4) : (rng() % 3);
                    if (cand_st == old_st) continue;

                    D.set_arc(u, v, (cand_st & 1) != 0);
                    D.set_arc(v, u, (cand_st & 2) != 0);

                    if (!D.is_source_free() || (req_sink_free && !D.is_sink_free())) {
                        D.set_arc(u, v, old_uv);
                        D.set_arc(v, u, old_vu);
                        continue;
                    }

                    auto nxt = evaluate_target2(D);
                    total_evals++;
                    mode_evals++;
                    mode_min_sw = min(mode_min_sw, nxt.small_wlqk);
                    mode_min_sim = min(mode_min_sim, nxt.sim_val);

                    if (nxt.small_wlqk < best_sw_sf) {
                        best_sw_sf = nxt.small_wlqk; D_sw_sf = D; E_sw_sf = nxt;
                    }
                    if (D.is_sink_free() && nxt.small_wlqk < best_sw_sinkf) {
                        best_sw_sinkf = nxt.small_wlqk; D_sw_sinkf = D; E_sw_sinkf = nxt;
                    }
                    if (nxt.sim_val < best_sim_sf) {
                        best_sim_sf = nxt.sim_val; D_sim_sf = D; E_sim_sf = nxt;
                    }
                    if (D.is_sink_free() && nxt.sim_val < best_sim_sinkf) {
                        best_sim_sinkf = nxt.sim_val; D_sim_sinkf = D; E_sim_sinkf = nxt;
                    }

                    double nxt_E = target_sim ? nxt.sim_val : nxt.small_wlqk;
                    if (nxt_E <= cur_E || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_E - nxt_E) / T)) {
                        cur = nxt;
                        cur_E = nxt_E;
                    } else {
                        D.set_arc(u, v, old_uv);
                        D.set_arc(v, u, old_vu);
                    }
                }
            }
        }
        printf("mode=%d (digons=%d, sinkf=%d, target_sim=%d): evals=%d, min_sw=%.6f, min_sim=%.6f\n",
               mode, (int)allow_digons, (int)req_sink_free, (int)target_sim, mode_evals, mode_min_sw, mode_min_sim);
        fflush(stdout);
    }

    printf("\nTOTAL EVALS = %d\n", total_evals);
    if (D_sw_sf.n) print_digraph(D_sw_sf, E_sw_sf, "MIN_SMALL_WLQK_SF");
    if (D_sw_sinkf.n) print_digraph(D_sw_sinkf, E_sw_sinkf, "MIN_SMALL_WLQK_SINKFREE");
    if (D_sim_sf.n) print_digraph(D_sim_sf, E_sim_sf, "MIN_SIM_SF");
    if (D_sim_sinkf.n) print_digraph(D_sim_sinkf, E_sim_sinkf, "MIN_SIM_SINKFREE");
    return 0;
}
