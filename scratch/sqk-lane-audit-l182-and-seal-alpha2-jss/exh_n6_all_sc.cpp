#include <bits/stdc++.h>
using namespace std;

// Independent verification of the 45-orbit symmetry breaking for n=6 all-SC digraphs
// and cross-checks on n=3,4,5 against OEIS A035512 (5, 83, 5048).

static inline bool is_sc(int n, const uint8_t* out) {
    uint8_t full = (1u << n) - 1u;
    uint8_t vis = 1u, frontier = 1u;
    while (frontier) {
        uint8_t nxt = 0;
        uint8_t f = frontier;
        while (f) {
            int v = __builtin_ctz(f);
            f &= f - 1;
            nxt |= out[v];
        }
        frontier = nxt & ~vis;
        vis |= frontier;
    }
    if (vis != full) return false;
    uint8_t bvis = 1u;
    while (true) {
        uint8_t added = 0;
        for (int v = 1; v < n; ++v) {
            if (!(bvis & (1u << v)) && (out[v] & bvis)) {
                added |= (1u << v);
            }
        }
        if (!added) break;
        bvis |= added;
    }
    return bvis == full;
}

static inline bool has_strong_p(int n, const uint8_t* out) {
    uint8_t full = (1u << n) - 1u;
    uint8_t qk_mask[64];
    uint8_t qk_cov[64];
    int qk_cnt = 0;

    for (int m = 1; m < (1 << n); ++m) {
        bool indep = true;
        uint8_t cov1 = m;
        int tmp = m;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if (out[v] & m) { indep = false; break; }
            cov1 |= out[v];
        }
        if (!indep) continue;
        uint8_t cov2 = cov1;
        uint8_t layer1 = cov1 & ~m;
        while (layer1) {
            int v = __builtin_ctz(layer1);
            layer1 &= layer1 - 1;
            cov2 |= out[v];
        }
        if (cov2 != full) continue;
        for (int j = 0; j < qk_cnt; ++j) {
            if ((qk_mask[j] & m) == 0 && ((qk_cov[j] | cov1) == full)) {
                return true;
            }
        }
        qk_mask[qk_cnt] = (uint8_t)m;
        qk_cov[qk_cnt] = cov1;
        qk_cnt++;
    }
    return false;
}

static uint64_t canonical_code(int n, const uint8_t* out) {
    int p[6] = {0, 1, 2, 3, 4, 5};
    uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < n; ++i) {
            uint8_t row = out[p[i]];
            for (int j = 0; j < n; ++j) {
                if (i == j) continue;
                code = (code << 1) | ((row >> p[j]) & 1u);
            }
        }
        if (code < best) best = code;
    } while (next_permutation(p, p + n));
    return best;
}

void verify_small_n(int n, size_t expected_non_iso) {
    int m = n - 1;
    int tuple_cnt = 0;
    long long sc_cnt = 0;
    long long non_sp = 0;
    unordered_set<uint64_t> seen;
    for (int c0 = 0; c0 <= m; ++c0)
    for (int c1 = 0; c1 <= m - c0; ++c1)
    for (int c2 = 0; c2 <= m - c0 - c1; ++c2) {
        int c3 = m - c0 - c1 - c2;
        int d0 = c1 + c3;
        int din0 = c2 + c3;
        if (d0 == 0 || din0 == 0) continue;
        tuple_cnt++;
        uint8_t out0 = 0, in0 = 0;
        int idx = 1;
        for (int k = 0; k < c3; ++k, ++idx) { out0 |= (1u << idx); in0 |= (1u << idx); }
        for (int k = 0; k < c1; ++k, ++idx) { out0 |= (1u << idx); }
        for (int k = 0; k < c2; ++k, ++idx) { in0 |= (1u << idx); }
        int bits = m * (m - 1);
        uint32_t total = 1u << bits;
        uint8_t out[6];
        out[0] = out0;
        for (uint32_t mask = 0; mask < total; ++mask) {
            bool ok_deg = true;
            uint32_t cur = mask;
            for (int i = 1; i < n; ++i) {
                uint8_t row = (in0 & (1u << i)) ? 1u : 0u;
                for (int j = 1; j < n; ++j) {
                    if (i == j) continue;
                    if (cur & 1u) row |= (1u << j);
                    cur >>= 1;
                }
                if (__builtin_popcount(row) < d0) { ok_deg = false; break; }
                out[i] = row;
            }
            if (!ok_deg) continue;
            if (!is_sc(n, out)) continue;
            sc_cnt++;
            if (!has_strong_p(n, out)) non_sp++;
            seen.insert(canonical_code(n, out));
        }
    }
    cout << "n=" << n << " orbits=" << tuple_cnt
         << " sc_checked=" << sc_cnt
         << " non_iso=" << seen.size()
         << " (expected " << expected_non_iso << ")"
         << " non_strong_p=" << non_sp << "\n";
    if (seen.size() != expected_non_iso || non_sp != 0) {
        cerr << "MISMATCH at n=" << n << "!\n";
        exit(1);
    }
}

int main() {
    auto t0 = chrono::steady_clock::now();
    verify_small_n(3, 5);
    verify_small_n(4, 83);
    verify_small_n(5, 5048);

    const int n = 6, m = 5;
    int tuple_cnt = 0;
    long long sc_cnt = 0, non_sp = 0, ori_sc_cnt = 0;
    unordered_set<uint64_t> ori_seen;

    vector<uint8_t> rows_ge[6];
    for (int req = 0; req <= 5; ++req)
        for (int r = 0; r < 16; ++r)
            if (__builtin_popcount(r) >= req) rows_ge[req].push_back((uint8_t)r);

    uint8_t expand_row[6][16];
    for (int i = 1; i <= 5; ++i) {
        for (int r = 0; r < 16; ++r) {
            uint8_t mask = 0;
            int bit = 0;
            for (int j = 1; j <= 5; ++j) {
                if (i == j) continue;
                if (r & (1 << bit)) mask |= (1u << j);
                bit++;
            }
            expand_row[i][r] = mask;
        }
    }

    for (int c0 = 0; c0 <= m; ++c0)
    for (int c1 = 0; c1 <= m - c0; ++c1)
    for (int c2 = 0; c2 <= m - c0 - c1; ++c2) {
        int c3 = m - c0 - c1 - c2;
        int d0 = c1 + c3;
        int din0 = c2 + c3;
        if (d0 == 0 || din0 == 0) continue;
        tuple_cnt++;
        uint8_t out0 = 0, in0 = 0;
        int idx = 1;
        for (int k = 0; k < c3; ++k, ++idx) { out0 |= (1u << idx); in0 |= (1u << idx); }
        for (int k = 0; k < c1; ++k, ++idx) { out0 |= (1u << idx); }
        for (int k = 0; k < c2; ++k, ++idx) { in0 |= (1u << idx); }

        int req[6];
        for (int i = 1; i <= 5; ++i) {
            int has_to_0 = (in0 & (1u << i)) ? 1 : 0;
            req[i] = max(0, d0 - has_to_0);
        }
        uint8_t out[6];
        out[0] = out0;
        for (uint8_t r1 : rows_ge[req[1]]) {
            out[1] = expand_row[1][r1] | ((in0 & (1u << 1)) ? 1u : 0u);
            for (uint8_t r2 : rows_ge[req[2]]) {
                out[2] = expand_row[2][r2] | ((in0 & (1u << 2)) ? 1u : 0u);
                for (uint8_t r3 : rows_ge[req[3]]) {
                    out[3] = expand_row[3][r3] | ((in0 & (1u << 3)) ? 1u : 0u);
                    for (uint8_t r4 : rows_ge[req[4]]) {
                        out[4] = expand_row[4][r4] | ((in0 & (1u << 4)) ? 1u : 0u);
                        for (uint8_t r5 : rows_ge[req[5]]) {
                            out[5] = expand_row[5][r5] | ((in0 & (1u << 5)) ? 1u : 0u);
                            if (!is_sc(6, out)) continue;
                            sc_cnt++;
                            if (!has_strong_p(6, out)) non_sp++;
                            if (c3 == 0) {
                                bool digon = false;
                                for (int i = 1; i <= 5 && !digon; ++i)
                                    for (int j = i + 1; j <= 5; ++j)
                                        if ((out[i] & (1u << j)) && (out[j] & (1u << i))) { digon = true; break; }
                                if (!digon) {
                                    ori_sc_cnt++;
                                    ori_seen.insert(canonical_code(6, out));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "n=6 orbits=" << tuple_cnt
         << " sc_checked=" << sc_cnt
         << " non_strong_p=" << non_sp
         << " ori_sc_checked=" << ori_sc_cnt
         << " ori_non_iso=" << ori_seen.size()
         << " elapsed=" << sec << "s\n";
    if (tuple_cnt != 45 || non_sp != 0 || ori_seen.size() != 4232) {
        cerr << "FAILED n=6 verification!\n";
        return 1;
    }
    return 0;
}
