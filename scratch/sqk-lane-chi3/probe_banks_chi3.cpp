#include <bits/stdc++.h>
using namespace std;

double solve_lp_val(int n, const vector<uint32_t>& cov_masks) {
    vector<uint32_t> masks = cov_masks;
    sort(masks.begin(), masks.end());
    masks.erase(unique(masks.begin(), masks.end()), masks.end());
    vector<uint32_t> maximal;
    for (size_t i = 0; i < masks.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < masks.size(); ++j) {
            if (i != j && (masks[i] & masks[j]) == masks[i]) { dom = true; break; }
        }
        if (!dom) maximal.push_back(masks[i]);
    }
    int m = (int)maximal.size();
    if (m == 0) return 0.0;
    uint32_t uall = 0;
    for (uint32_t mk : maximal) uall |= mk;
    if (uall != ((1u << n) - 1u)) return 0.0;

    int cols = m + 2 * n;
    vector<vector<double>> tab(n + 1, vector<double>(cols + 1, 0.0));
    vector<int> basis(n);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j) if ((maximal[j] >> i) & 1u) tab[i][j] = 1.0;
        tab[i][m + i] = -1.0;
        tab[i][m + n + i] = 1.0;
        tab[i][cols] = 1.0;
        basis[i] = m + n + i;
    }
    auto pivot = [&](int r, int c) {
        double inv = 1.0 / tab[r][c];
        for (int j = 0; j <= cols; ++j) tab[r][j] *= inv;
        for (int i = 0; i <= n; ++i) {
            if (i == r) continue;
            double f = tab[i][c];
            if (fabs(f) < 1e-15) continue;
            for (int j = 0; j <= cols; ++j) tab[i][j] -= f * tab[r][j];
        }
        basis[r] = c;
    };
    auto run = [&](int max_col) -> bool {
        for (int it = 0; it < 20000; ++it) {
            int c = -1; double best = -1e-9;
            for (int j = 0; j < max_col; ++j) if (tab[n][j] < best) { best = tab[n][j]; c = j; }
            if (c == -1) return true;
            int r = -1; double mr = 1e300;
            for (int i = 0; i < n; ++i) {
                if (tab[i][c] > 1e-11) {
                    double ratio = tab[i][cols] / tab[i][c];
                    if (ratio < mr - 1e-12 || (fabs(ratio - mr) <= 1e-12 && basis[i] < basis[r])) {
                        mr = ratio; r = i;
                    }
                }
            }
            if (r == -1) return false;
            pivot(r, c);
        }
        return false;
    };
    for (int i = 0; i < n; ++i) for (int j = 0; j <= cols; ++j) tab[n][j] -= tab[i][j];
    for (int i = 0; i < n; ++i) tab[n][m + n + i] = 0.0;
    if (!run(cols) || tab[n][cols] < -1e-6) return -1.0;
    for (int i = 0; i < n; ++i) {
        if (basis[i] >= m + n) {
            for (int j = 0; j < m + n; ++j) if (fabs(tab[i][j]) > 1e-9) { pivot(i, j); break; }
        }
    }
    for (int j = 0; j <= cols; ++j) tab[n][j] = 0.0;
    for (int j = 0; j < m; ++j) tab[n][j] = 1.0;
    for (int i = 0; i < n; ++i) {
        if (basis[i] < m) for (int j = 0; j <= cols; ++j) tab[n][j] -= tab[i][j];
    }
    if (!run(m + n)) return -1.0;
    double sy = -tab[n][cols];
    return (sy > 1e-12) ? (1.0 / sy) : 0.0;
}

bool is_banks(int n, const vector<uint32_t>& out, const vector<uint32_t>& in, int v) {
    uint32_t dom0 = in[v];
    if (dom0 == 0) return true;
    uint32_t cand0 = out[v];
    function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t cand, uint32_t dom) -> bool {
        if (dom == 0) return true;
        if (cand == 0) return false;
        uint32_t t = cand;
        while (t) {
            int x = __builtin_ctz(t);
            t &= t - 1;
            uint32_t new_dom = dom & in[x];
            if (new_dom == 0) return true;
            uint32_t new_cand = cand & out[x];
            if (new_cand != 0) {
                if (dfs(new_cand, new_dom)) return true;
            }
        }
        return false;
    };
    return dfs(cand0, dom0);
}

double eval_banks(int n, const vector<uint32_t>& out, const vector<uint32_t>& in, int& nbanks) {
    vector<uint32_t> cov;
    nbanks = 0;
    for (int v = 0; v < n; ++v) {
        if (is_banks(n, out, in, v)) {
            cov.push_back(out[v] | (1u << v));
            nbanks++;
        }
    }
    return solve_lp_val(n, cov);
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(777);

    for (int n : {9, 12, 15, 18, 21}) {
        double best_val = 1.0;
        int best_nb = n;
        int restarts = (n <= 15) ? 20 : 10;
        int steps = (n <= 15) ? 1500 : 800;
        for (int r = 0; r < restarts; ++r) {
            vector<int> part(n);
            for (int v = 0; v < n; ++v) part[v] = v % 3;
            vector<uint32_t> out(n, 0), in(n, 0);
            auto set_arc = [&](int u, int v) {
                out[u] |= (1u << v); in[v] |= (1u << u);
                out[v] &= ~(1u << u); in[u] &= ~(1u << v);
            };
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (part[u] == part[v]) set_arc(u, v);
                    else if (rng() & 1) set_arc(u, v);
                    else set_arc(v, u);
                }
            }
            int nb = 0;
            double cur = eval_banks(n, out, in, nb);
            for (int s = 0; s < steps; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v || part[u] == part[v]) continue;
                bool uv = (out[u] >> v) & 1u;
                if (uv) set_arc(v, u); else set_arc(u, v);
                int nb2 = 0;
                double nxt = eval_banks(n, out, in, nb2);
                double T = 0.03 * pow(0.01, (double)s / steps);
                if (nxt <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / T)) {
                    cur = nxt; nb = nb2;
                    if (cur < best_val) { best_val = cur; best_nb = nb; }
                } else {
                    if (uv) set_arc(u, v); else set_arc(v, u);
                }
            }
        }
        cout << "n=" << n << " (chi_vec<=3 tournament): min val(Banks) = " << best_val << " (|Banks|=" << best_nb << "/" << n << ")\n";
    }
    return 0;
}
