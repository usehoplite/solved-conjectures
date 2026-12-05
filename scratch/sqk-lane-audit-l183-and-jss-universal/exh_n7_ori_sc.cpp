#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>

using namespace std;

static uint64_t canonical_ori(int n, const uint8_t adj[6]) {
    int perm[6] = {0, 1, 2, 3, 4, 5};
    uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < n; ++i) {
            uint8_t row = adj[perm[i]];
            for (int j = 0; j < n; ++j) {
                if (i == j) continue;
                if ((row >> perm[j]) & 1) {
                    code |= (1ULL << (i * n + j));
                }
            }
        }
        if (code < best) best = code;
    } while (next_permutation(perm, perm + n));
    return best;
}

static bool has_isolated(int n, const uint8_t adj[6]) {
    for (int i = 0; i < n; ++i) {
        if (adj[i] != 0) continue;
        bool has_in = false;
        for (int j = 0; j < n; ++j) {
            if ((adj[j] >> i) & 1) {
                has_in = true;
                break;
            }
        }
        if (!has_in) return true;
    }
    return false;
}

static inline bool is_sc_7(const uint8_t outm[7], const uint8_t inm[7]) {
    uint8_t vis = 1;
    uint8_t frontier = 1;
    while (frontier) {
        uint8_t nxt = 0;
        uint8_t f = frontier;
        while (f) {
            int u = __builtin_ctz(f);
            f &= f - 1;
            nxt |= outm[u];
        }
        frontier = nxt & (~vis) & 0x7F;
        vis |= frontier;
    }
    if (vis != 0x7F) return false;

    vis = 1;
    frontier = 1;
    while (frontier) {
        uint8_t nxt = 0;
        uint8_t f = frontier;
        while (f) {
            int u = __builtin_ctz(f);
            f &= f - 1;
            nxt |= inm[u];
        }
        frontier = nxt & (~vis) & 0x7F;
        vis |= frontier;
    }
    return vis == 0x7F;
}

static bool check_strong_p_7(const uint8_t outm[7]) {
    uint8_t n1[7];
    uint8_t n2[7];
    for (int i = 0; i < 7; ++i) {
        n1[i] = outm[i] | (1u << i);
    }
    for (int i = 0; i < 7; ++i) {
        uint8_t m = n1[i];
        uint8_t o = outm[i];
        while (o) {
            int u = __builtin_ctz(o);
            o &= o - 1;
            m |= outm[u];
        }
        n2[i] = m;
    }

    uint8_t qk_mask[128];
    uint8_t qk_cov1[128];
    int nqk = 0;

    for (uint8_t s = 1; s < 128; ++s) {
        uint8_t out_s = 0;
        uint8_t cov2 = 0;
        uint8_t tmp = s;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            out_s |= outm[u];
            cov2 |= n2[u];
        }
        if ((out_s & s) != 0) continue;
        if (cov2 != 0x7F) continue;
        uint8_t cov1 = s | out_s;
        for (int i = 0; i < nqk; ++i) {
            if ((qk_mask[i] & s) == 0 && ((qk_cov1[i] | cov1) == 0x7F)) {
                return true;
            }
        }
        qk_mask[nqk] = s;
        qk_cov1[nqk] = cov1;
        ++nqk;
    }
    return false;
}

static uint64_t canonical_ori_7(const uint8_t outm[7]) {
    int perm[7] = {0, 1, 2, 3, 4, 5, 6};
    uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 7; ++i) {
            uint8_t row = outm[perm[i]];
            for (int j = 0; j < 7; ++j) {
                if (i == j) continue;
                if ((row >> perm[j]) & 1) {
                    code |= (1ULL << (i * 7 + j));
                }
            }
        }
        if (code < best) best = code;
    } while (next_permutation(perm, perm + 7));
    return best;
}

int main() {
    auto t0 = chrono::steady_clock::now();

    vector<array<uint8_t, 6>> classes;
    classes.push_back({0, 0, 0, 0, 0, 0});

    for (int n = 2; n <= 6; ++n) {
        unordered_set<uint64_t> seen;
        vector<array<uint8_t, 6>> next_classes;
        int p3 = 1;
        for (int k = 0; k < n - 1; ++k) p3 *= 3;

        for (const auto& g : classes) {
            for (int pat = 0; pat < p3; ++pat) {
                array<uint8_t, 6> h = g;
                h[n - 1] = 0;
                int x = pat;
                for (int i = 0; i < n - 1; ++i) {
                    int r = x % 3;
                    x /= 3;
                    if (r == 1) {
                        h[n - 1] |= (1u << i);
                    } else if (r == 2) {
                        h[i] |= (1u << (n - 1));
                    }
                }
                uint64_t c = canonical_ori(n, h.data());
                if (seen.insert(c).second) {
                    next_classes.push_back(h);
                }
            }
        }
        classes.swap(next_classes);
        int iso_free = 0;
        for (const auto& g : classes) {
            if (!has_isolated(n, g.data())) ++iso_free;
        }
        cout << "n=" << n << " total_ori_classes=" << classes.size()
             << " isolate_free=" << iso_free << "\n";
    }

    vector<array<uint8_t, 6>> iso_free_6;
    for (const auto& g : classes) {
        if (!has_isolated(6, g.data())) iso_free_6.push_back(g);
    }

    uint8_t p7[7] = {0};
    for (int i = 0; i < 7; ++i) {
        p7[i] |= (1u << ((i + 1) % 7));
        p7[i] |= (1u << ((i + 2) % 7));
        p7[i] |= (1u << ((i + 4) % 7));
    }
    uint64_t p7_canon = canonical_ori_7(p7);

    long long sc_count = 0;
    long long sp_count = 0;
    long long non_sp_count = 0;
    long long non_sp_p7 = 0;
    long long non_sp_other = 0;
    long long dmin3_sc_count = 0;

    for (const auto& g : iso_free_6) {
        for (int pat = 0; pat < 729; ++pat) {
            uint8_t outm[7];
            uint8_t inm[7] = {0};
            for (int i = 0; i < 6; ++i) outm[i] = g[i];
            outm[6] = 0;
            int x = pat;
            for (int i = 0; i < 6; ++i) {
                int r = x % 3;
                x /= 3;
                if (r == 1) {
                    outm[6] |= (1u << i);
                } else if (r == 2) {
                    outm[i] |= (1u << 6);
                }
            }
            for (int i = 0; i < 7; ++i) {
                uint8_t o = outm[i];
                while (o) {
                    int j = __builtin_ctz(o);
                    o &= o - 1;
                    inm[j] |= (1u << i);
                }
            }
            if (!is_sc_7(outm, inm)) continue;
            ++sc_count;
            bool dmin3 = true;
            for (int i = 0; i < 7; ++i) {
                if (__builtin_popcount(inm[i]) > 3) {
                    dmin3 = false;
                    break;
                }
            }
            if (dmin3) ++dmin3_sc_count;

            if (check_strong_p_7(outm)) {
                ++sp_count;
            } else {
                ++non_sp_count;
                if (canonical_ori_7(outm) == p7_canon) {
                    ++non_sp_p7;
                } else {
                    ++non_sp_other;
                }
            }
        }
    }

    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "n=7 SC extensions=" << sc_count
         << " (Delta^-<=3: " << dmin3_sc_count << ")"
         << " StrongP=" << sp_count
         << " nonStrongP=" << non_sp_count
         << " (P7=" << non_sp_p7 << ", other=" << non_sp_other << ")"
         << " elapsed=" << sec << "s\n";
    return 0;
}
