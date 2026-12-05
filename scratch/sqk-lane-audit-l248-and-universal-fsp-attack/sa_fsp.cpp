#include <iostream>
#include <vector>
#include <cmath>
#include <cstdint>
#include <random>
#include <algorithm>
#include <iomanip>

using namespace std;

struct QK {
    uint32_t mask;
    uint32_t n1;
    int size;
};

int N;
uint32_t out_m[20], in_m[20];
vector<QK> qks;

void enum_qks_rec(int idx, uint32_t cur, uint32_t forb) {
    if (idx == N) {
        uint32_t n1 = cur;
        uint32_t m = cur;
        while (m) {
            int u = __builtin_ctz(m);
            n1 |= out_m[u];
            m &= m - 1;
        }
        uint32_t n2 = n1;
        m = n1;
        while (m) {
            int u = __builtin_ctz(m);
            n2 |= out_m[u];
            m &= m - 1;
        }
        if (n2 == ((1u << N) - 1u)) {
            qks.push_back({cur, n1, __builtin_popcount(cur)});
        }
        return;
    }
    enum_qks_rec(idx + 1, cur, forb);
    if (!(forb & (1u << idx))) {
        enum_qks_rec(idx + 1, cur | (1u << idx), forb | out_m[idx] | in_m[idx] | (1u << idx));
    }
}

double eval_fsp(int iters = 600) {
    qks.clear();
    enum_qks_rec(0, 0, 0);
    int M = (int)qks.size();
    if (M == 0) return -10.0;
    double w[21];
    for (int i = 0; i <= N; ++i) w[i] = 1.0 / (N + 1);
    vector<double> p_sum(M, 0.0);
    double invN = 1.0 / N;
    double best_min = -1e9;
    for (int t = 1; t <= iters; ++t) {
        double w_cov_sum = 0.0;
        for (int v = 0; v < N; ++v) w_cov_sum += w[v];
        double wn = w[N];
        int best_i = 0;
        double best_val = -1e18;
        for (int i = 0; i < M; ++i) {
            double val = wn * (N - 2 * qks[i].size) * invN - w_cov_sum;
            uint32_t mask = qks[i].n1;
            while (mask) {
                int v = __builtin_ctz(mask);
                val += 2.0 * w[v];
                mask &= mask - 1;
            }
            if (val > best_val) {
                best_val = val;
                best_i = i;
            }
        }
        p_sum[best_i] += 1.0;
        double step = 0.35 / sqrt((double)t);
        double s_val = (N - 2 * qks[best_i].size) * invN;
        w[N] *= exp(-step * s_val);
        uint32_t mask = qks[best_i].n1;
        double sw = w[N];
        for (int v = 0; v < N; ++v) {
            double vv = (mask & (1u << v)) ? 1.0 : -1.0;
            w[v] *= exp(-step * vv);
            sw += w[v];
        }
        for (int i = 0; i <= N; ++i) w[i] /= sw;
        if (t == iters || t % 200 == 0) {
            double inv_t = 1.0 / t;
            double e_sz = 0.0;
            double cov[20] = {0};
            for (int i = 0; i < M; ++i) {
                if (p_sum[i] == 0.0) continue;
                double pi = p_sum[i] * inv_t;
                e_sz += pi * (N - 2 * qks[i].size) * invN;
                uint32_t m2 = qks[i].n1;
                while (m2) {
                    int v = __builtin_ctz(m2);
                    cov[v] += pi;
                    m2 &= m2 - 1;
                }
            }
            double cur_min = e_sz;
            for (int v = 0; v < N; ++v) cur_min = min(cur_min, 2.0 * cov[v] - 1.0);
            if (cur_min > best_min) best_min = cur_min;
        }
    }
    return best_min;
}

bool is_sf() {
    for (int v = 0; v < N; ++v) if (in_m[v] == 0) return false;
    return true;
}

int main() {
    mt19937 rng(12345);
    vector<int> ns = {7, 8, 9, 10, 11, 12};
    for (int mode = 0; mode < 2; ++mode) {
        cout << "=== MODE: " << (mode == 0 ? "ORIENTED" : "GENERAL") << " ===" << endl;
        for (int n : ns) {
            N = n;
            double global_min = 1e9;
            uint32_t best_out[20];
            int restarts = (n <= 10 ? 15 : 8);
            int steps = (n <= 10 ? 250 : 120);
            int evals = 0;
            for (int r = 0; r < restarts; ++r) {
                for (int i = 0; i < N; ++i) out_m[i] = in_m[i] = 0;
                double p = 0.2 + 0.35 * (double)(rng() % 100) / 100.0;
                for (int u = 0; u < N; ++u) {
                    for (int v = u + 1; v < N; ++v) {
                        if (mode == 0) {
                            if ((double)(rng() % 1000) / 1000.0 < p) {
                                if (rng() & 1) { out_m[u] |= 1u<<v; in_m[v] |= 1u<<u; }
                                else { out_m[v] |= 1u<<u; in_m[u] |= 1u<<v; }
                            }
                        } else {
                            if ((double)(rng() % 1000) / 1000.0 < p) { out_m[u] |= 1u<<v; in_m[v] |= 1u<<u; }
                            if ((double)(rng() % 1000) / 1000.0 < p) { out_m[v] |= 1u<<u; in_m[u] |= 1u<<v; }
                        }
                    }
                }
                for (int v = 0; v < N; ++v) {
                    if (in_m[v] == 0) {
                        int u = rng() % (N - 1);
                        if (u >= v) u++;
                        out_m[u] |= 1u<<v; in_m[v] |= 1u<<u;
                        if (mode == 0) { out_m[v] &= ~(1u<<u); in_m[u] &= ~(1u<<v); }
                    }
                }
                while (!is_sf()) {
                    for (int v = 0; v < N; ++v) if (in_m[v] == 0) {
                        int u = (v + 1) % N;
                        out_m[u] |= 1u<<v; in_m[v] |= 1u<<u;
                        if (mode == 0) { out_m[v] &= ~(1u<<u); in_m[u] &= ~(1u<<v); }
                    }
                }
                double cur = eval_fsp(400);
                evals++;
                if (cur < global_min) {
                    global_min = cur;
                    for (int i = 0; i < N; ++i) best_out[i] = out_m[i];
                }
                for (int s = 0; s < steps; ++s) {
                    int u = rng() % N;
                    int v = rng() % (N - 1);
                    if (v >= u) v++;
                    uint32_t old_ou = out_m[u], old_iu = in_m[u], old_ov = out_m[v], old_iv = in_m[v];
                    if (mode == 0) {
                        int state = ((out_m[u] >> v) & 1) + 2 * ((out_m[v] >> u) & 1);
                        int nstate = (state + 1 + (rng() % 2)) % 3;
                        out_m[u] &= ~(1u<<v); in_m[v] &= ~(1u<<u);
                        out_m[v] &= ~(1u<<u); in_m[u] &= ~(1u<<v);
                        if (nstate == 1) { out_m[u] |= 1u<<v; in_m[v] |= 1u<<u; }
                        else if (nstate == 2) { out_m[v] |= 1u<<u; in_m[u] |= 1u<<v; }
                    } else {
                        out_m[u] ^= (1u<<v); in_m[v] ^= (1u<<u);
                    }
                    if (!is_sf()) {
                        out_m[u] = old_ou; in_m[u] = old_iu; out_m[v] = old_ov; in_m[v] = old_iv;
                        continue;
                    }
                    double nxt = eval_fsp(400);
                    evals++;
                    double temp = 0.05 * (1.0 - (double)s / steps) + 0.002;
                    if (nxt < cur || ((double)(rng() % 10000) / 10000.0 < exp((cur - nxt) / temp))) {
                        cur = nxt;
                        if (cur < global_min) {
                            global_min = cur;
                            for (int i = 0; i < N; ++i) best_out[i] = out_m[i];
                        }
                    } else {
                        out_m[u] = old_ou; in_m[u] = old_iu; out_m[v] = old_ov; in_m[v] = old_iv;
                    }
                }
            }
            for (int i = 0; i < N; ++i) out_m[i] = in_m[i] = 0;
            for (int u = 0; u < N; ++u) {
                out_m[u] = best_out[u];
                for (int v = 0; v < N; ++v) if (out_m[u] & (1u << v)) in_m[v] |= 1u << u;
            }
            double refined = eval_fsp(3000);
            cout << "n=" << setw(2) << N << " evals=" << setw(4) << evals
                 << " best_margin=" << fixed << setprecision(4) << refined
                 << " |QKs|=" << qks.size() << endl;
            if (refined < 0.005) {
                cout << "  TIGHT/CE EDGES: ";
                for (int u = 0; u < N; ++u)
                    for (int v = 0; v < N; ++v)
                        if (out_m[u] & (1u << v)) cout << "(" << u << "," << v << ") ";
                cout << endl;
            }
        }
    }
    return 0;
}
