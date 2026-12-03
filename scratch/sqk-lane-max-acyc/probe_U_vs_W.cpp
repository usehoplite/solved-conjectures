#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

bool has_dom_trans_dfs(const Digraph& T, uint32_t cand, uint32_t uncov) {
    if (uncov == 0) return true;
    if (cand == 0) return false;
    uint32_t can_cov = 0, tmp = cand;
    while (tmp) { int w = __builtin_ctz(tmp); tmp &= tmp - 1; can_cov |= T.out[w]; }
    if ((can_cov & uncov) != uncov) return false;
    tmp = cand;
    while (tmp) {
        int w = __builtin_ctz(tmp); tmp &= tmp - 1;
        if (has_dom_trans_dfs(T, cand & T.out[w], uncov & ~T.out[w])) return true;
    }
    return false;
}

bool is_in_U(const Digraph& T, int v) {
    return has_dom_trans_dfs(T, T.out[v], T.in[v]);
}

double solve_game_val(int n, const vector<uint32_t>& cov_masks) {
    vector<uint32_t> masks = cov_masks;
    sort(masks.begin(), masks.end());
    masks.erase(unique(masks.begin(), masks.end()), masks.end());
    vector<uint32_t> nd;
    for (size_t i = 0; i < masks.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < masks.size(); ++j)
            if (i != j && (masks[i] & masks[j]) == masks[i]) { dom = true; break; }
        if (!dom) nd.push_back(masks[i]);
    }
    int m = (int)nd.size();
    vector<vector<double>> T(m + 1, vector<double>(n + 1, 0.0));
    vector<int> B(m), N(n);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) if ((nd[i] >> j) & 1u) T[i][j] = 1.0;
        T[i][n] = 1.0; B[i] = n + i;
    }
    for (int j = 0; j < n; ++j) { T[m][j] = -1.0; N[j] = j; }
    auto pivot = [&](int r, int s) {
        double inv = 1.0 / T[r][s];
        for (int i = 0; i <= m; ++i) if (i != r) {
            double f = T[i][s] * inv;
            if (fabs(f) < 1e-15) continue;
            for (int j = 0; j <= n; ++j) if (j != s) T[i][j] -= f * T[r][j];
        }
        for (int j = 0; j <= n; ++j) if (j != s) T[r][j] *= inv;
        for (int i = 0; i <= m; ++i) if (i != r) T[i][s] *= -inv;
        T[r][s] = inv;
        swap(B[r], N[s]);
    };
    for (int it = 0; it < 50000; ++it) {
        int s = -1;
        for (int j = 0; j < n; ++j) if (T[m][j] < -1e-11 && (s == -1 || N[j] < N[s])) s = j;
        if (s == -1) break;
        int r = -1; double best = 1e100;
        for (int i = 0; i < m; ++i) if (T[i][s] > 1e-11) {
            double ratio = T[i][n] / T[i][s];
            if (ratio < best - 1e-12 || (fabs(ratio - best) <= 1e-12 && (r == -1 || B[i] < B[r]))) {
                best = ratio; r = i;
            }
        }
        if (r == -1) break;
        pivot(r, s);
    }
    vector<double> x(n, 0.0);
    for (int i = 0; i < m; ++i) if (B[i] < n) x[B[i]] = max(0.0, T[i][n]);
    double sumx = 0; for (double v : x) sumx += v;
    double max_cov = 0.0;
    for (uint32_t mask : nd) {
        double s = 0;
        for (int j = 0; j < n; ++j) if ((mask >> j) & 1u) s += x[j] / sumx;
        if (s > max_cov) max_cov = s;
    }
    return max_cov;
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(314159);

    // 1. SA on tournaments n=8..14 maximizing max_{w not in U} |N^+(w) cap U| / |U|
    // AND also minimizing val_W(U) = min_{f on W} max_{u in U} f(N^+(u) cap W)!
    for (int n : {8, 9, 10, 11, 12, 14}) {
        double best_ratio = 0.0;
        double min_valW = 1.0;
        int best_U_sz = 0, best_W_sz = 0;
        for (int rs = 0; rs < 15; ++rs) {
            Digraph T(n);
            for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v)
                if (rng() & 1) T.add_arc(u, v); else T.add_arc(v, u);

            auto eval = [&](const Digraph& G, double& out_valW, int& u_sz, int& w_sz) -> double {
                uint32_t U = 0;
                for (int v = 0; v < n; ++v) if (is_in_U(G, v)) U |= (1u << v);
                uint32_t W = ((1u << n) - 1) ^ U;
                u_sz = __builtin_popcount(U);
                w_sz = __builtin_popcount(W);
                if (W == 0) { out_valW = 1.0; return 0.0; }
                double max_r = 0.0;
                for (int w = 0; w < n; ++w) if ((W >> w) & 1u) {
                    double r = (double)__builtin_popcount(G.out[w] & U) / (double)u_sz;
                    if (r > max_r) max_r = r;
                }
                // Compute val_W(U) by restricting coverage to W!
                vector<int> w_idx;
                for (int w = 0; w < n; ++w) if ((W >> w) & 1u) w_idx.push_back(w);
                vector<uint32_t> cov;
                for (int u = 0; u < n; ++u) if ((U >> u) & 1u) {
                    uint32_t cm = 0;
                    for (int k = 0; k < (int)w_idx.size(); ++k)
                        if ((G.out[u] >> w_idx[k]) & 1u) cm |= (1u << k);
                    cov.push_back(cm);
                }
                out_valW = solve_game_val((int)w_idx.size(), cov);
                return max_r;
            };

            double cur_valW; int us, ws;
            double cur_r = eval(T, cur_valW, us, ws);
            if (cur_r > best_ratio) { best_ratio = cur_r; best_U_sz = us; best_W_sz = ws; }
            if (cur_valW < min_valW) min_valW = cur_valW;

            int steps = (n <= 11 ? 800 : 350);
            for (int st = 0; st < steps; ++st) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph T2 = T;
                if (T2.has_arc(u, v)) { T2.out[u] &= ~(1u<<v); T2.in[v] &= ~(1u<<u); T2.add_arc(v, u); }
                else { T2.out[v] &= ~(1u<<u); T2.in[u] &= ~(1u<<v); T2.add_arc(u, v); }
                double nxt_valW; int us2, ws2;
                double nxt_r = eval(T2, nxt_valW, us2, ws2);
                // Optimize to MINIMIZE valW (with tie-breaking to MAXIMIZE ratio)
                double score_cur = -cur_valW + 0.1 * cur_r;
                double score_nxt = -nxt_valW + 0.1 * nxt_r;
                double temp = 0.03 * (1.0 - (double)st / steps) + 1e-4;
                if (score_nxt > score_cur || ((double)(rng()%10000)/10000.0) < exp((score_nxt - score_cur)/temp)) {
                    T = T2; cur_valW = nxt_valW; cur_r = nxt_r; us = us2; ws = ws2;
                    if (cur_r > best_ratio) { best_ratio = cur_r; best_U_sz = us; best_W_sz = ws; }
                    if (cur_valW < min_valW) min_valW = cur_valW;
                }
            }
        }
        cout << "Tourn n=" << n << ": max_{w in W} |N^+(w) cap U|/|U| = " << best_ratio
             << " (|U|=" << best_U_sz << ",|W|=" << best_W_sz << "), min val_W(U) = " << min_valW << "\n";
    }
    return 0;
}
