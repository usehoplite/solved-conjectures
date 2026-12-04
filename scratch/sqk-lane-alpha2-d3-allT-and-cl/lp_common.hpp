#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <vector>

struct LPResult {
    double val;
    std::vector<double> w;
};

inline LPResult solve_minimax_lp(const std::vector<std::vector<double>>& M, int n) {
    int m = (int)M.size();
    LPResult res{0.0, std::vector<double>(n, 0.0)};
    if (m == 0 || n == 0) return res;
    for (int i = 0; i < n; ++i) {
        double mx = 0.0;
        for (int j = 0; j < m; ++j) mx = std::max(mx, M[j][i]);
        if (mx <= 1e-12) {
            res.val = 0.0;
            res.w[i] = 1.0;
            return res;
        }
    }
    int cols = n + m + 1;
    std::vector<std::vector<double>> T(m + 1, std::vector<double>(cols, 0.0));
    std::vector<int> basis(m);
    for (int j = 0; j < m; ++j) {
        for (int i = 0; i < n; ++i) T[j][i] = M[j][i];
        T[j][n + j] = 1.0;
        T[j][cols - 1] = 1.0;
        basis[j] = n + j;
    }
    for (int i = 0; i < n; ++i) T[m][i] = -1.0;

    const double EPS = 1e-11;
    int max_iter = 20 * (m + n) + 200;
    for (int it = 0; it < max_iter; ++it) {
        int enter = -1;
        double best_c = -EPS;
        if (it < 5 * (m + n)) {
            for (int c = 0; c < n + m; ++c) {
                if (T[m][c] < best_c) {
                    best_c = T[m][c];
                    enter = c;
                }
            }
        } else {
            for (int c = 0; c < n + m; ++c) {
                if (T[m][c] < -EPS) {
                    enter = c;
                    break;
                }
            }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_r = 1e100;
        for (int r = 0; r < m; ++r) {
            if (T[r][enter] > EPS) {
                double ratio = T[r][cols - 1] / T[r][enter];
                if (ratio < best_r - 1e-12 || (std::abs(ratio - best_r) <= 1e-12 && (leave == -1 || basis[r] < basis[leave]))) {
                    best_r = ratio;
                    leave = r;
                }
            }
        }
        if (leave == -1) {
            res.val = 0.0;
            return res;
        }
        double piv = T[leave][enter];
        for (int c = 0; c < cols; ++c) T[leave][c] /= piv;
        for (int r = 0; r <= m; ++r) {
            if (r == leave) continue;
            double f = T[r][enter];
            if (std::abs(f) > 1e-15) {
                for (int c = 0; c < cols; ++c) T[r][c] -= f * T[leave][c];
            }
        }
        basis[leave] = enter;
    }

    double opt = T[m][cols - 1];
    if (opt <= 1e-12) {
        res.val = 1.0;
        return res;
    }
    res.val = 1.0 / opt;
    double sw = 0.0;
    for (int r = 0; r < m; ++r) {
        if (basis[r] < n) {
            double v = std::max(0.0, T[r][cols - 1]);
            res.w[basis[r]] = v;
            sw += v;
        }
    }
    if (sw > 1e-12) {
        for (int i = 0; i < n; ++i) res.w[i] /= sw;
    }
    return res;
}

inline std::vector<uint32_t> all_qks(int n, const std::vector<uint32_t>& out) {
    uint32_t full = (1u << n) - 1u;
    std::vector<uint32_t> n2(n, 0);
    for (int i = 0; i < n; ++i) {
        uint32_t reach = (1u << i) | out[i];
        uint32_t o = out[i];
        while (o) {
            int j = __builtin_ctz(o);
            reach |= out[j];
            o &= o - 1;
        }
        n2[i] = reach;
    }
    std::vector<uint32_t> und(n, 0);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if (i != j && (((out[i] >> j) & 1u) || ((out[j] >> i) & 1u))) {
                und[i] |= (1u << j);
            }
        }
    }
    std::vector<uint32_t> qks;
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid, uint32_t cov2) -> void {
        if (cov2 == full) qks.push_back(cur);
        for (int i = idx; i < n; ++i) {
            if ((forbid >> i) & 1u) continue;
            self(self, i + 1, cur | (1u << i), forbid | und[i] | (1u << i), cov2 | n2[i]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    return qks;
}

struct Alpha2Info {
    std::vector<uint32_t> M;
    std::vector<uint32_t> B;
    std::vector<uint32_t> in_mask;
    std::vector<int> is_bcov;
    std::vector<int> is_sok;
    int num_bcov = 0;
    int num_T = 0;
};

inline Alpha2Info analyze_alpha2(int n, const std::vector<uint32_t>& out) {
    Alpha2Info info;
    info.M.assign(n, 0);
    info.B.assign(n, 0);
    info.in_mask.assign(n, 0);
    info.is_bcov.assign(n, 0);
    info.is_sok.assign(n, 0);
    uint32_t full = (1u << n) - 1u;

    std::vector<uint32_t> n2(n, 0);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) if ((out[j] >> i) & 1u) info.in_mask[i] |= (1u << j);
        info.M[i] = full ^ ((1u << i) | out[i] | info.in_mask[i]);
        uint32_t reach = (1u << i) | out[i];
        uint32_t o = out[i];
        while (o) {
            int j = __builtin_ctz(o);
            reach |= out[j];
            o &= o - 1;
        }
        n2[i] = reach;
        info.B[i] = full ^ reach;
    }

    for (int u = 0; u < n; ++u) {
        uint32_t bu = info.B[u];
        while (bu) {
            int b = __builtin_ctz(bu);
            bu &= bu - 1;
            uint32_t nminus_b = (1u << b) | info.in_mask[b];
            if ((info.M[u] & nminus_b) == 0) {
                info.is_bcov[u] = 1;
                info.num_bcov++;
                break;
            }
        }
        if (info.B[u] == 0) {
            info.is_sok[u] = 1;
            continue;
        }
        std::vector<int> mqk, mu_list;
        for (int m = 0; m < n; ++m) {
            if ((info.M[u] >> m) & 1u) {
                mu_list.push_back(m);
                if ((info.B[u] & n2[m]) == info.B[u]) mqk.push_back(m);
            }
        }
        if (mqk.empty()) {
            info.is_sok[u] = 0;
        } else if (mqk.size() == mu_list.size()) {
            info.is_sok[u] = 1;
        } else {
            int k = (int)mu_list.size();
            std::vector<std::vector<double>> sub(mqk.size(), std::vector<double>(k, 0.0));
            for (size_t r = 0; r < mqk.size(); ++r) {
                int m = mqk[r];
                for (int c = 0; c < k; ++c) {
                    int y = mu_list[c];
                    if (y == m || ((out[m] >> y) & 1u)) sub[r][c] = 1.0;
                }
            }
            auto lp = solve_minimax_lp(sub, k);
            info.is_sok[u] = (lp.val >= 0.5 - 1e-9) ? 1 : 0;
        }
    }
    for (int u = 0; u < n; ++u) if (!info.is_sok[u]) info.num_T++;
    return info;
}

inline LPResult solve_vsok_lp(int n, const std::vector<uint32_t>& out, const Alpha2Info& info) {
    std::vector<std::vector<double>> F;
    for (int u = 0; u < n; ++u) {
        if (!info.is_sok[u]) continue;
        std::vector<double> row(n, 0.0);
        for (int x = 0; x < n; ++x) {
            if (x == u || ((out[u] >> x) & 1u)) row[x] = 1.0;
            else if ((info.M[u] >> x) & 1u) row[x] = 0.5;
        }
        F.push_back(std::move(row));
    }
    return solve_minimax_lp(F, n);
}
