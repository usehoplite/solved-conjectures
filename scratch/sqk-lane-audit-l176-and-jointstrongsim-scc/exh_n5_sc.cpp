#include <bits/stdc++.h>
using namespace std;

// Exhaustive check of ALL strongly connected digraphs on n=5 (all 2^20 labeled digraphs,
// deduplicated to isomorphism classes using canonical bitmask / degree signature).
// Checks JointStrongSim(D) via Simplex, and also checks Single-QK Joint Condition!

inline bool is_sc5(const uint8_t out[5]) {
    for (int s = 0; s < 5; ++s) {
        uint8_t vis = 1u << s, q = 1u << s;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint8_t nxt = out[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != 31) return false;
    }
    return true;
}

uint32_t canon5(const uint8_t out[5]) {
    static const int perms[120][5] = {
        {0,1,2,3,4},{0,1,2,4,3},{0,1,3,2,4},{0,1,3,4,2},{0,1,4,2,3},{0,1,4,3,2},
        {0,2,1,3,4},{0,2,1,4,3},{0,2,3,1,4},{0,2,3,4,1},{0,2,4,1,3},{0,2,4,3,1},
        {0,3,1,2,4},{0,3,1,4,2},{0,3,2,1,4},{0,3,2,4,1},{0,3,4,1,2},{0,3,4,2,1},
        {0,4,1,2,3},{0,4,1,3,2},{0,4,2,1,3},{0,4,2,3,1},{0,4,3,1,2},{0,4,3,2,1},
        {1,0,2,3,4},{1,0,2,4,3},{1,0,3,2,4},{1,0,3,4,2},{1,0,4,2,3},{1,0,4,3,2},
        {1,2,0,3,4},{1,2,0,4,3},{1,2,3,0,4},{1,2,3,4,0},{1,2,4,0,3},{1,2,4,3,0},
        {1,3,0,2,4},{1,3,0,4,2},{1,3,2,0,4},{1,3,2,4,0},{1,3,4,0,2},{1,3,4,2,0},
        {1,4,0,2,3},{1,4,0,3,2},{1,4,2,0,3},{1,4,2,3,0},{1,4,3,0,2},{1,4,3,2,0},
        {2,0,1,3,4},{2,0,1,4,3},{2,0,3,1,4},{2,0,3,4,1},{2,0,4,1,3},{2,0,4,3,1},
        {2,1,0,3,4},{2,1,0,4,3},{2,1,3,0,4},{2,1,3,4,0},{2,1,4,0,3},{2,1,4,3,0},
        {2,3,0,1,4},{2,3,0,4,1},{2,3,1,0,4},{2,3,1,4,0},{2,3,4,0,1},{2,3,4,1,0},
        {2,4,0,1,3},{2,4,0,3,1},{2,4,1,0,3},{2,4,1,3,0},{2,4,3,0,1},{2,4,3,1,0},
        {3,0,1,2,4},{3,0,1,4,2},{3,0,2,1,4},{3,0,2,4,1},{3,0,4,1,2},{3,0,4,2,1},
        {3,1,0,2,4},{3,1,0,4,2},{3,1,2,0,4},{3,1,2,4,0},{3,1,4,0,2},{3,1,4,2,0},
        {3,2,0,1,4},{3,2,0,4,1},{3,2,1,0,4},{3,2,1,4,0},{3,2,4,0,1},{3,2,4,1,0},
        {3,4,0,1,2},{3,4,0,2,1},{3,4,1,0,2},{3,4,1,2,0},{3,4,2,0,1},{3,4,2,1,0},
        {4,0,1,2,3},{4,0,1,3,2},{4,0,2,1,3},{4,0,2,3,1},{4,0,3,1,2},{4,0,3,2,1},
        {4,1,0,2,3},{4,1,0,3,2},{4,1,2,0,3},{4,1,2,3,0},{4,1,3,0,2},{4,1,3,2,0},
        {4,2,0,1,3},{4,2,0,3,1},{4,2,1,0,3},{4,2,1,3,0},{4,2,3,0,1},{4,2,3,1,0},
        {4,3,0,1,2},{4,3,0,2,1},{4,3,1,0,2},{4,3,1,2,0},{4,3,2,0,1},{4,3,2,1,0}
    };
    uint32_t best = UINT32_MAX;
    for (int p = 0; p < 120; ++p) {
        uint32_t code = 0;
        int bit = 0;
        for (int u = 0; u < 5; ++u) {
            uint8_t row = out[perms[p][u]];
            for (int v = 0; v < 5; ++v) {
                if (u == v) continue;
                if ((row >> perms[p][v]) & 1u) code |= (1u << bit);
                bit++;
            }
        }
        if (code < best) best = code;
    }
    return best;
}

double solve_jss5(const uint8_t out[5], bool& has_single_qk) {
    uint8_t qks[32], co[32];
    int m = 0;
    has_single_qk = false;
    for (uint8_t q = 1; q < 32; ++q) {
        uint8_t n1 = 0;
        for (int u = 0; u < 5; ++u) if ((q >> u) & 1u) n1 |= out[u];
        if (n1 & q) continue; // not independent
        uint8_t c = q | n1;
        uint8_t n2 = 0;
        for (int u = 0; u < 5; ++u) if ((n1 >> u) & 1u) n2 |= out[u];
        if ((c | n2) == 31) {
            qks[m] = q;
            co[m] = c;
            m++;
            if (2 * __builtin_popcount(q) <= 5 && 2 * __builtin_popcount(c) >= 5)
                has_single_qk = true;
        }
    }
    if (m == 0) return -1.0;
    int rows = 11;
    int cols = m + 11;
    double tab[12][44];
    memset(tab, 0, sizeof(tab));
    for (int j = 0; j < m; ++j) tab[0][j] = 1.0;
    tab[0][cols] = 1.0;
    for (int v = 0; v < 5; ++v) {
        int r1 = 1 + v;
        for (int j = 0; j < m; ++j) tab[r1][j] = ((qks[j] >> v) & 1u) ? 0.5 : -0.5;
        tab[r1][m] = 1.0; tab[r1][m + 1 + v] = 1.0; tab[r1][cols] = 1.0;
        int r2 = 6 + v;
        for (int j = 0; j < m; ++j) tab[r2][j] = ((co[j] >> v) & 1u) ? -0.5 : 0.5;
        tab[r2][m] = 1.0; tab[r2][m + 6 + v] = 1.0; tab[r2][cols] = 1.0;
    }
    tab[rows][m] = -1.0;
    int basis[11];
    basis[0] = 0;
    for (int k = 0; k < 10; ++k) basis[1 + k] = m + 1 + k;
    for (int r = 1; r < rows; ++r) {
        double f = tab[r][0];
        for (int c = 0; c <= cols; ++c) tab[r][c] -= f * tab[0][c];
    }
    for (int iter = 0; iter < 500; ++iter) {
        int pc = -1;
        double best_rc = -1e-9;
        for (int c = 0; c < cols; ++c) if (tab[rows][c] < best_rc) { best_rc = tab[rows][c]; pc = c; }
        if (pc == -1) break;
        int pr = -1; double best_ratio = 1e100;
        for (int r = 0; r < rows; ++r) {
            double a = tab[r][pc];
            if (a > 1e-11) {
                double ratio = tab[r][cols] / a;
                if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && basis[r] < basis[pr])) {
                    best_ratio = ratio; pr = r;
                }
            }
        }
        if (pr == -1) break;
        double pv = tab[pr][pc];
        for (int c = 0; c <= cols; ++c) tab[pr][c] /= pv;
        for (int r = 0; r <= rows; ++r) {
            if (r == pr) continue;
            double f = tab[r][pc];
            if (fabs(f) > 1e-14) for (int c = 0; c <= cols; ++c) tab[r][c] -= f * tab[pr][c];
        }
        basis[pr] = pc;
    }
    return tab[rows][cols] - 1.0;
}

int main() {
    unordered_set<uint32_t> seen;
    seen.reserve(8192);
    int sc_labeled = 0, sc_iso = 0, jss_fail = 0, single_qk_fail = 0;
    double min_t = 1e9;
    uint32_t tight_code = 0;
    for (uint32_t code = 0; code < (1u << 20); ++code) {
        uint8_t out[5] = {0,0,0,0,0};
        int bit = 0;
        for (int u = 0; u < 5; ++u) {
            for (int v = 0; v < 5; ++v) {
                if (u == v) continue;
                if ((code >> bit) & 1u) out[u] |= (1u << v);
                bit++;
            }
        }
        if (!is_sc5(out)) continue;
        sc_labeled++;
        uint32_t c = canon5(out);
        if (!seen.insert(c).second) continue;
        sc_iso++;
        bool has_sqk = false;
        double t = solve_jss5(out, has_sqk);
        if (t < min_t) { min_t = t; tight_code = c; }
        if (t < -1e-6) jss_fail++;
        if (!has_sqk) single_qk_fail++;
    }
    cout << "EXHAUSTIVE n=5 STRONGLY CONNECTED:\n";
    cout << "  labeled SC=" << sc_labeled << " iso_classes=" << sc_iso << "\n";
    cout << "  JointStrongSim failures=" << jss_fail << " min_t=" << fixed << setprecision(6) << min_t << " tight_code=" << tight_code << "\n";
    cout << "  Single-QK Joint Condition failures=" << single_qk_fail << "\n";
    return 0;
}
