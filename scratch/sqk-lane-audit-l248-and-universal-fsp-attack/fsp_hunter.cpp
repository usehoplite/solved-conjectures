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

bool is_sf() {
    for (int v = 0; v < N; ++v) if (in_m[v] == 0) return false;
    return true;
}

bool has_alpha_le_2() {
    for (int a = 0; a < N; ++a)
        for (int b = a + 1; b < N; ++b) {
            if ((out_m[a] & (1u<<b)) || (out_m[b] & (1u<<a))) continue;
            for (int c = b + 1; c < N; ++c) {
                if ((out_m[a] & (1u<<c)) || (out_m[c] & (1u<<a))) continue;
                if ((out_m[b] & (1u<<c)) || (out_m[c] & (1u<<b))) continue;
                return false;
            }
        }
    return true;
}

double eval_fsp(int iters = 500) {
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
        if (t == iters || t % 250 == 0) {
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

void print_edges() {
    for (int u = 0; u < N; ++u)
        for (int v = 0; v < N; ++v)
            if (out_m[u] & (1u << v)) cout << "(" << u << "," << v << ") ";
    cout << endl;
}

int main() {
    mt19937 rng(98765);

    cout << "=== FAMILY A: P7 + k vertices SA (n=8..11) ===" << endl;
    for (int n = 8; n <= 11; ++n) {
        N = n;
        double gmin = 1e9;
        uint32_t best_out[20];
        int evals = 0;
        for (int r = 0; r < 12; ++r) {
            for (int i = 0; i < N; ++i) out_m[i] = in_m[i] = 0;
            for (int i = 0; i < 7; ++i)
                for (int d : {1, 2, 4}) {
                    int j = (i + d) % 7;
                    out_m[i] |= 1u<<j; in_m[j] |= 1u<<i;
                }
            for (int v = 7; v < N; ++v) {
                int u = rng() % 7;
                out_m[u] |= 1u<<v; in_m[v] |= 1u<<u;
                for (int w = 0; w < N; ++w) if (w != v && (rng() % 100) < 25) {
                    out_m[v] |= 1u<<w; in_m[w] |= 1u<<v;
                }
            }
            double cur = eval_fsp(400); evals++;
            if (cur < gmin) { gmin = cur; for (int i=0;i<N;++i) best_out[i]=out_m[i]; }
            for (int s = 0; s < 200; ++s) {
                int u = rng() % N;
                int v = rng() % (N - 1); if (v >= u) v++;
                uint32_t ou=out_m[u], iu=in_m[u], ov=out_m[v], iv=in_m[v];
                out_m[u] ^= 1u<<v; in_m[v] ^= 1u<<u;
                if (!is_sf()) { out_m[u]=ou; in_m[u]=iu; out_m[v]=ov; in_m[v]=iv; continue; }
                double nxt = eval_fsp(400); evals++;
                double temp = 0.03 * (1.0 - (double)s / 200.0) + 0.001;
                if (nxt < cur || ((double)(rng()%10000)/10000.0 < exp((cur-nxt)/temp))) {
                    cur = nxt;
                    if (cur < gmin) { gmin = cur; for (int i=0;i<N;++i) best_out[i]=out_m[i]; }
                } else {
                    out_m[u]=ou; in_m[u]=iu; out_m[v]=ov; in_m[v]=iv;
                }
            }
        }
        for (int i=0;i<N;++i) out_m[i]=in_m[i]=0;
        for (int u=0;u<N;++u) { out_m[u]=best_out[u]; for (int v=0;v<N;++v) if (out_m[u]&(1u<<v)) in_m[v]|=1u<<u; }
        double ref = eval_fsp(4000);
        cout << "P7+" << (N-7) << " (n=" << N << ") evals=" << evals << " best_margin=" << fixed << setprecision(4) << ref << " |QKs|=" << qks.size() << endl;
        if (ref < 0.02) { cout << "  TIGHT: "; print_edges(); }
    }

    cout << "=== FAMILY B: alpha(D) <= 2 SA (n=7..11) ===" << endl;
    for (int n = 7; n <= 11; ++n) {
        N = n;
        double gmin = 1e9;
        uint32_t best_out[20];
        int evals = 0;
        for (int r = 0; r < 10; ++r) {
            for (int i = 0; i < N; ++i) out_m[i] = in_m[i] = 0;
            int k = N / 2;
            for (int g = 0; g < 2; ++g) {
                int lo = (g == 0 ? 0 : k), hi = (g == 0 ? k : N);
                for (int u = lo; u < hi; ++u)
                    for (int v = u + 1; v < hi; ++v) {
                        if (rng() & 1) { out_m[u]|=1u<<v; in_m[v]|=1u<<u; }
                        else { out_m[v]|=1u<<u; in_m[u]|=1u<<v; }
                    }
            }
            for (int u = 0; u < k; ++u)
                for (int v = k; v < N; ++v) {
                    if ((rng() % 100) < 30) { out_m[u]|=1u<<v; in_m[v]|=1u<<u; }
                    if ((rng() % 100) < 30) { out_m[v]|=1u<<u; in_m[u]|=1u<<v; }
                }
            while (!is_sf()) {
                for (int v = 0; v < N; ++v) if (in_m[v] == 0) {
                    int u = (v + 1) % N;
                    out_m[u]|=1u<<v; in_m[v]|=1u<<u;
                }
            }
            double cur = eval_fsp(400); evals++;
            if (cur < gmin) { gmin = cur; for (int i=0;i<N;++i) best_out[i]=out_m[i]; }
            for (int s = 0; s < 150; ++s) {
                int u = rng() % N;
                int v = rng() % (N - 1); if (v >= u) v++;
                uint32_t ou=out_m[u], iu=in_m[u], ov=out_m[v], iv=in_m[v];
                out_m[u] ^= 1u<<v; in_m[v] ^= 1u<<u;
                if (!is_sf() || !has_alpha_le_2()) { out_m[u]=ou; in_m[u]=iu; out_m[v]=ov; in_m[v]=iv; continue; }
                double nxt = eval_fsp(400); evals++;
                double temp = 0.03 * (1.0 - (double)s / 150.0) + 0.001;
                if (nxt < cur || ((double)(rng()%10000)/10000.0 < exp((cur-nxt)/temp))) {
                    cur = nxt;
                    if (cur < gmin) { gmin = cur; for (int i=0;i<N;++i) best_out[i]=out_m[i]; }
                } else {
                    out_m[u]=ou; in_m[u]=iu; out_m[v]=ov; in_m[v]=iv;
                }
            }
        }
        for (int i=0;i<N;++i) out_m[i]=in_m[i]=0;
        for (int u=0;u<N;++u) { out_m[u]=best_out[u]; for (int v=0;v<N;++v) if (out_m[u]&(1u<<v)) in_m[v]|=1u<<u; }
        double ref = eval_fsp(4000);
        cout << "alpha<=2 (n=" << N << ") evals=" << evals << " best_margin=" << fixed << setprecision(4) << ref << " |QKs|=" << qks.size() << endl;
        if (ref < 0.02) { cout << "  TIGHT: "; print_edges(); }
    }

    cout << "=== FAMILY C: D15_SC mutations (n=15) ===" << endl;
    N = 15;
    double gmin15 = 1e9;
    uint32_t best15[20];
    int evals15 = 0;
    for (int r = 0; r < 6; ++r) {
        for (int i = 0; i < 15; ++i) out_m[i] = in_m[i] = 0;
        for (int i = 0; i < 7; ++i) {
            for (int d : {1, 2, 4}) { int j=(i+d)%7; out_m[i]|=1u<<j; in_m[j]|=1u<<i; }
            out_m[i]|=1u<<(i+7); in_m[i+7]|=1u<<i;
            out_m[i+7]|=1u<<14; in_m[14]|=1u<<(i+7);
        }
        out_m[14]|=1u<<0; in_m[0]|=1u<<14;
        for (int i = 1; i < 7; ++i) { out_m[i]|=1u<<14; in_m[14]|=1u<<i; }
        double cur = eval_fsp(400); evals15++;
        if (cur < gmin15) { gmin15 = cur; for (int i=0;i<15;++i) best15[i]=out_m[i]; }
        for (int s = 0; s < 120; ++s) {
            int u = rng() % 15;
            int v = rng() % 14; if (v >= u) v++;
            uint32_t ou=out_m[u], iu=in_m[u], ov=out_m[v], iv=in_m[v];
            out_m[u] ^= 1u<<v; in_m[v] ^= 1u<<u;
            if (!is_sf()) { out_m[u]=ou; in_m[u]=iu; out_m[v]=ov; in_m[v]=iv; continue; }
            double nxt = eval_fsp(400); evals15++;
            double temp = 0.02 * (1.0 - (double)s / 120.0) + 0.001;
            if (nxt < cur || ((double)(rng()%10000)/10000.0 < exp((cur-nxt)/temp))) {
                cur = nxt;
                if (cur < gmin15) { gmin15 = cur; for (int i=0;i<15;++i) best15[i]=out_m[i]; }
            } else {
                out_m[u]=ou; in_m[u]=iu; out_m[v]=ov; in_m[v]=iv;
            }
        }
    }
    for (int i=0;i<15;++i) out_m[i]=in_m[i]=0;
    for (int u=0;u<15;++u) { out_m[u]=best15[u]; for (int v=0;v<15;++v) if (out_m[u]&(1u<<v)) in_m[v]|=1u<<u; }
    double ref15 = eval_fsp(4000);
    cout << "D15_SC mut (n=15) evals=" << evals15 << " best_margin=" << fixed << setprecision(4) << ref15 << " |QKs|=" << qks.size() << endl;
    if (ref15 < 0.02) { cout << "  TIGHT: "; print_edges(); }
    return 0;
}
