#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
};

bool is_source_free(const Digraph& D) {
    for (int i = 0; i < D.n; i++) if (D.in[i] == 0) return false;
    return true;
}

void enum_qks(const Digraph& D, vector<uint32_t>& qks) {
    qks.clear();
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    uint32_t npp[16];
    for (int u = 0; u < n; u++) {
        uint32_t s = (1u << u) | D.out[u];
        uint32_t m = D.out[u];
        while (m) {
            int w = __builtin_ctz(m); m &= m - 1;
            s |= D.out[w];
        }
        npp[u] = s;
    }
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbid, uint32_t cov2) {
        if (cov2 == full) qks.push_back(cur);
        if (idx == n) return;
        uint32_t rem = cov2;
        for (int i = idx; i < n; i++) if (!(forbid & (1u << i))) rem |= npp[i];
        if (rem != full) return;
        for (int i = idx; i < n; i++) {
            if (!(forbid & (1u << i))) {
                dfs(i + 1, cur | (1u << i), forbid | (1u << i) | D.out[i] | D.in[i], cov2 | npp[i]);
            }
        }
    };
    dfs(0, 0, 0, 0);
}

double solve_hdl_minus_v(const Digraph& D, const vector<uint32_t>& qks, int v) {
    int n = D.n;
    int m = (int)qks.size();
    if (m == 0) return 0.0;
    int R = 2 * n - 1;
    vector<vector<double>> T(m + 1, vector<double>(R + m + 1, 0.0));
    for (int j = 0; j < m; j++) {
        uint32_t Q = qks[j];
        uint32_t nplus = 0, tmp = Q;
        while (tmp) { int w = __builtin_ctz(tmp); tmp &= tmp - 1; nplus |= D.out[w]; }
        uint32_t nclosed = Q | nplus;
        int r = 0;
        for (int u = 0; u < n; u++) if (u != v) T[j][r++] = (Q & (1u << u)) ? 0.0 : 1.0;
        for (int u = 0; u < n; u++) if (u != v) T[j][r++] = (nclosed & (1u << u)) ? 1.0 : 0.0;
        T[j][r++] = ((Q & (1u << v)) ? 0.5 : 0.0) + ((nplus & (1u << v)) ? 1.0 : 0.0);
        T[j][R + j] = 1.0;
        T[j][R + m] = 1.0;
    }
    for (int i = 0; i < R; i++) T[m][i] = -1.0;
    int cols = R + m;
    for (int iter = 0; iter < 5000; iter++) {
        int piv_c = -1; double best = -1e-9;
        for (int c = 0; c < cols; c++) if (T[m][c] < best) { best = T[m][c]; piv_c = c; }
        if (piv_c == -1) break;
        int piv_r = -1; double best_ratio = 1e100;
        for (int r = 0; r < m; r++) {
            if (T[r][piv_c] > 1e-9) {
                double ratio = T[r][cols] / T[r][piv_c];
                if (ratio < best_ratio - 1e-12) { best_ratio = ratio; piv_r = r; }
            }
        }
        if (piv_r == -1) return 0.0;
        double piv = T[piv_r][piv_c];
        for (int c = 0; c <= cols; c++) T[piv_r][c] /= piv;
        for (int r = 0; r <= m; r++) {
            if (r == piv_r) continue;
            double f = T[r][piv_c];
            if (fabs(f) > 1e-12) for (int c = 0; c <= cols; c++) T[r][c] -= f * T[piv_r][c];
        }
    }
    double dual_opt = T[m][cols];
    return (dual_opt <= 1e-9) ? 1.0 : (1.0 / dual_opt);
}

int main() {
    // 1. All labeled digraphs (incl. digons) on n = 4 (4^6 = 4096)
    {
        int sf_cnt = 0, ce_cnt = 0;
        double gmin = 1.0;
        vector<pair<int,int>> pairs;
        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) pairs.push_back({i, j});
        for (int mask = 0; mask < (1 << 12); mask++) {
            Digraph D; D.n = 4;
            memset(D.out, 0, sizeof(D.out)); memset(D.in, 0, sizeof(D.in));
            for (int p = 0; p < 6; p++) {
                int code = (mask >> (2 * p)) & 3;
                int u = pairs[p].first, v = pairs[p].second;
                if (code & 1) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); }
                if (code & 2) { D.out[v] |= (1u << u); D.in[u] |= (1u << v); }
            }
            if (!is_source_free(D)) continue;
            sf_cnt++;
            vector<uint32_t> qks;
            enum_qks(D, qks);
            for (int v = 0; v < 4; v++) {
                double val = solve_hdl_minus_v(D, qks, v);
                if (val < gmin) gmin = val;
                if (val < 0.5 - 1e-6) {
                    ce_cnt++;
                    cout << "CE n=4! val=" << val << " v=" << v << "\n";
                    return 0;
                }
            }
        }
        cout << "EXHAUSTIVE n=4 (all digraphs incl digons): sf=" << sf_cnt << " ce=" << ce_cnt << " min=" << gmin << "\n";
    }

    // 2. All labeled oriented digraphs on n = 5 (3^10 = 59049)
    {
        int sf_cnt = 0, ce_cnt = 0;
        double gmin = 1.0;
        vector<pair<int,int>> pairs;
        for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) pairs.push_back({i, j});
        int total = 1; for (int i = 0; i < 10; i++) total *= 3;
        for (int mask = 0; mask < total; mask++) {
            Digraph D; D.n = 5;
            memset(D.out, 0, sizeof(D.out)); memset(D.in, 0, sizeof(D.in));
            int tmp = mask;
            for (int p = 0; p < 10; p++) {
                int code = tmp % 3; tmp /= 3;
                int u = pairs[p].first, v = pairs[p].second;
                if (code == 1) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); }
                else if (code == 2) { D.out[v] |= (1u << u); D.in[u] |= (1u << v); }
            }
            if (!is_source_free(D)) continue;
            sf_cnt++;
            vector<uint32_t> qks;
            enum_qks(D, qks);
            for (int v = 0; v < 5; v++) {
                double val = solve_hdl_minus_v(D, qks, v);
                if (val < gmin) gmin = val;
                if (val < 0.5 - 1e-6) {
                    ce_cnt++;
                    cout << "CE n=5 oriented! val=" << val << " v=" << v << "\n";
                    return 0;
                }
            }
        }
        cout << "EXHAUSTIVE n=5 (all oriented digraphs): sf=" << sf_cnt << " ce=" << ce_cnt << " min=" << gmin << "\n";
    }
    return 0;
}
