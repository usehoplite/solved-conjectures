#include <iostream>
#include <vector>
#include <random>
#include <algorithm>
#include <chrono>
#include <cassert>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out;
    vector<uint32_t> in;
    uint32_t K_mask;
};

bool is_indep(const Digraph& D, uint32_t S) {
    uint32_t m = S;
    while (m) {
        int v = __builtin_ctz(m);
        m &= m - 1;
        if (D.out[v] & S) return false;
    }
    return true;
}

uint32_t closed_out(const Digraph& D, uint32_t S) {
    uint32_t res = S;
    uint32_t m = S;
    while (m) {
        int v = __builtin_ctz(m);
        m &= m - 1;
        res |= D.out[v];
    }
    return res;
}

uint32_t two_out(const Digraph& D, uint32_t S) {
    return closed_out(D, closed_out(D, S));
}

bool is_qk(const Digraph& D, uint32_t S) {
    if (!is_indep(D, S)) return false;
    uint32_t all = (1u << D.n) - 1u;
    return two_out(D, S) == all;
}

// Find all QKs of D
vector<uint32_t> get_all_qks(const Digraph& D) {
    vector<uint32_t> qks;
    uint32_t all = (1u << D.n) - 1u;
    auto dfs = [&](auto& self, int v, uint32_t cur, uint32_t forb) -> void {
        if (v == D.n) {
            if (two_out(D, cur) == all) qks.push_back(cur);
            return;
        }
        if (!((forb >> v) & 1)) {
            self(self, v + 1, cur | (1u << v), forb | D.out[v] | D.in[v]);
        }
        self(self, v + 1, cur, forb);
    };
    dfs(dfs, 0, 0, 0);
    return qks;
}

bool gen_multi_c3(mt19937& rng, int r, int k_size, bool force_blocked, Digraph& D) {
    int h_size = 3 * r;
    int n = h_size + k_size;
    D.n = n;
    D.out.assign(n, 0);
    D.in.assign(n, 0);
    D.K_mask = 0;
    for (int i = h_size; i < n; ++i) D.K_mask |= (1u << i);

    auto add_arc = [&](int u, int v) {
        if (u == v) return;
        D.out[u] |= (1u << v);
        D.in[v] |= (1u << u);
    };

    for (int c = 0; c < r; ++c) {
        int b = 3 * c;
        add_arc(b, b + 1);
        add_arc(b + 1, b + 2);
        add_arc(b + 2, b);
    }

    for (int v = 0; v < h_size; ++v) {
        int k = h_size + (rng() % k_size);
        add_arc(k, v);
    }

    if (force_blocked && k_size >= 3) {
        add_arc(0, h_size);
        add_arc(1, h_size + 1);
        add_arc(2, h_size + 2);
        for (int k = h_size + 3; k < n; ++k) {
            int deg = 1 + (rng() % 2);
            int u1 = rng() % h_size;
            add_arc(u1, k);
            if (deg == 2) {
                int u2 = rng() % h_size;
                if (u2 != u1) add_arc(u2, k);
            }
        }
    } else {
        for (int k = h_size; k < n; ++k) {
            int deg = 1 + (rng() % 2);
            int u1 = rng() % h_size;
            add_arc(u1, k);
            if (deg == 2) {
                int u2 = rng() % h_size;
                if (u2 != u1) add_arc(u2, k);
            }
        }
    }

    for (int v = 0; v < n; ++v) {
        if (D.out[v] == 0) return false;
        int d = __builtin_popcount(D.in[v]);
        if (d == 0 || d > 2) return false;
    }
    return true;
}

int main() {
    mt19937 rng(777);
    int total = 0;
    int every_minK_has_mate = 0;
    int some_minK_has_mate = 0;
    int some_minK_has_kpart_mate = 0;
    int every_minK_has_kpart_mate = 0;
    int minK_no_mate_cnt = 0;
    int minK_no_kpart_mate_cnt = 0;
    Digraph sample_fail;
    bool has_sample = false;

    auto t0 = chrono::steady_clock::now();
    for (int trial = 0; trial < 100000; ++trial) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration_cast<chrono::seconds>(now - t0).count() >= 6) break;
        int r = 1 + (rng() % 3);
        int k_min = max(2, r);
        int k_max = min(13 - 3 * r, 3 * r + 3);
        if (k_max < k_min) continue;
        int k_size = k_min + (rng() % (k_max - k_min + 1));
        bool fb = (rng() % 2 == 0);
        Digraph D;
        if (!gen_multi_c3(rng, r, k_size, fb, D)) continue;
        total++;

        auto qks = get_all_qks(D);
        uint32_t all = (1u << D.n) - 1u;
        int min_k = 100;
        for (uint32_t q : qks) min_k = min(min_k, __builtin_popcount(q & D.K_mask));

        vector<uint32_t> cov(qks.size());
        for (size_t i = 0; i < qks.size(); ++i) cov[i] = closed_out(D, qks[i]);

        bool all_have_mate = true, any_has_mate = false;
        bool all_have_kpart = true, any_has_kpart = false;
        for (size_t i = 0; i < qks.size(); ++i) {
            if (__builtin_popcount(qks[i] & D.K_mask) != min_k) continue;
            bool has_m = false, has_kp = false;
            for (size_t j = 0; j < qks.size(); ++j) {
                if ((qks[i] & qks[j]) == 0 && (cov[i] | cov[j]) == all) {
                    has_m = true;
                    if (((qks[i] | qks[j]) & D.K_mask) == D.K_mask) {
                        has_kp = true;
                        break;
                    }
                }
            }
            if (has_m) any_has_mate = true; else all_have_mate = false;
            if (has_kp) any_has_kpart = true; else all_have_kpart = false;
        }
        if (all_have_mate) every_minK_has_mate++;
        if (any_has_mate) some_minK_has_mate++;
        if (any_has_kpart) some_minK_has_kpart_mate++;
        if (all_have_kpart) every_minK_has_kpart_mate++;
        if (!all_have_kpart && !has_sample) { sample_fail = D; has_sample = true; }
        if (!any_has_mate) minK_no_mate_cnt++;
        if (!any_has_kpart) minK_no_kpart_mate_cnt++;
    }
    cout << "Tested " << total << " multi-C3 sink-free kernel-admitting Delta^-<=2 SF digraphs:\n";
    cout << "  EVERY min-|Q cap K| QK has Strong-P mate:       " << every_minK_has_mate << "/" << total << "\n";
    cout << "  EVERY min-|Q cap K| QK has K-part Strong-P mate:" << every_minK_has_kpart_mate << "/" << total << "\n";
    cout << "  SOME  min-|Q cap K| QK has Strong-P mate:       " << some_minK_has_mate << "/" << total << "\n";
    cout << "  SOME  min-|Q cap K| QK has K-part Strong-P mate:" << some_minK_has_kpart_mate << "/" << total << "\n";
    if (has_sample) {
        auto& D = sample_fail;
        cout << "\nSample where NOT every min-|Q cap K| QK has a K-part mate: n=" << D.n << "\n";
        for (int v = 0; v < D.n; ++v) {
            cout << "  " << v << ((D.K_mask >> v) & 1 ? "(K)" : "(H)") << " ->";
            for (int u = 0; u < D.n; ++u) if ((D.out[v] >> u) & 1) cout << " " << u;
            cout << "\n";
        }
    }
    return 0;
}
