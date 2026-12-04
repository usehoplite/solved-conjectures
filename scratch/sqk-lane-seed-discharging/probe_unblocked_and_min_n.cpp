#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using namespace std;

static constexpr int MAXN = 24;

struct Digraph {
    int n;
    uint32_t out[MAXN];
    uint32_t in[MAXN];

    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < MAXN; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void remove_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    inline uint32_t all_mask() const { return (n == 32) ? ~0u : ((1u << n) - 1u); }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool has_strong_indom() const {
        for (int u = 0; u < n; ++u) {
            uint32_t m = out[u];
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if ((in[u] & ~in[v]) == 0) return true;
            }
        }
        return false;
    }
    inline uint32_t out_set(uint32_t S) const {
        uint32_t r = 0;
        while (S) { int u = __builtin_ctz(S); S &= S - 1; r |= out[u]; }
        return r;
    }
    inline uint32_t in_set(uint32_t S) const {
        uint32_t r = 0;
        while (S) { int u = __builtin_ctz(S); S &= S - 1; r |= in[u]; }
        return r;
    }
    inline uint32_t reach2(uint32_t S) const {
        uint32_t o1 = out_set(S);
        return S | o1 | out_set(o1);
    }
    inline bool is_unblocked(uint32_t S) const {
        return (in_set(S) & ~reach2(S)) == 0;
    }
    int count_blocked_vertices() const {
        int cnt = 0;
        for (int v = 0; v < n; ++v) if (!is_unblocked(1u << v)) cnt++;
        return cnt;
    }
    pair<int, int> compute_deficits(uint32_t S) const {
        uint32_t ALL = all_mask();
        uint32_t oS = out_set(S);
        uint32_t iS = in_set(S);
        uint32_t r2 = S | oS | out_set(oS);
        uint32_t X = S | oS | iS;
        uint32_t J = ALL & ~X;

        uint32_t U = 0, m = J;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((in[v] & J) == 0 && !((r2 >> v) & 1u)) U |= (1u << v);
        }
        uint32_t A = out_set(U) & J;
        uint32_t F = J & ~(U | A);
        uint32_t I = 0; m = F;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if (((out[v] | in[v]) & F) == 0) I |= (1u << v);
        }
        int delta = 2 * __builtin_popcount(S) - __builtin_popcount(X)
                  + __builtin_popcount(U) - __builtin_popcount(A) - __builtin_popcount(I);

        int p_cnt = __builtin_popcount(S) + __builtin_popcount(U);
        uint32_t H = F & ~I;
        while (H) {
            bool rem = true;
            while (rem && H) {
                rem = false;
                uint32_t hm = H;
                while (hm) {
                    int v = __builtin_ctz(hm); hm &= hm - 1;
                    if (((out[v] | in[v]) & H) == 0) { H &= ~(1u << v); rem = true; }
                }
            }
            if (!H) break;
            int best_b = -1, best_deg = -1;
            uint32_t hm = H;
            while (hm) {
                int v = __builtin_ctz(hm); hm &= hm - 1;
                if ((in[v] & H) == 0) {
                    int deg = __builtin_popcount(out[v] & H);
                    if (deg > best_deg) { best_deg = deg; best_b = v; }
                }
            }
            if (best_b == -1) break;
            p_cnt++;
            H &= ~((1u << best_b) | (out[best_b] & H));
        }
        int delta_star = 2 * p_cnt - (n - __builtin_popcount(H));
        return {delta, delta_star};
    }
    string to_edge_string() const {
        string s = "[";
        bool first = true;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (has_arc(u, v)) {
                    if (!first) s += ",";
                    first = false;
                    s += "(" + to_string(u) + "," + to_string(v) + ")";
                }
        return s + "]";
    }
};

void test_unblocked_sa(int n, bool oriented, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    uniform_real_distribution<double> U01(0.0, 1.0);
    int thr = 1 - (n % 2);
    int best_min_d1 = -999, best_min_d1s = -999;
    Digraph best_D(n);
    bool found_gt0 = false, found_gt_thr = false;

    auto eval = [&](const Digraph& D) -> pair<int, int> {
        int md = 999, mds = 999;
        for (int v = 0; v < n; ++v) {
            auto [d, ds] = D.compute_deficits(1u << v);
            md = min(md, d);
            mds = min(mds, ds);
        }
        return {md, mds};
    };

    for (int r = 0; r < restarts; ++r) {
        // Initialize an unblocked digraph: e.g. blowup of C3 or random 3-cycle union
        Digraph D(n);
        for (int i = 0; i < n; ++i) {
            D.add_arc(i, (i + 1) % 3 == 0 ? i - 2 : min(i + 1, n - 1));
        }
        // Better: partition into 3 groups (blowup of C3) then mutate
        D = Digraph(n);
        for (int i = 0; i < n; ++i) {
            int gi = i % 3;
            int gj = (gi + 1) % 3;
            for (int j = 0; j < n; ++j) if (j % 3 == gj) D.add_arc(i, j);
        }
        if (r % 2 == 1) {
            // sparser unblocked: C3 on {0,1,2} + twins attached to 0->u->2
            D = Digraph(n);
            D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
            for (int i = 3; i < n; ++i) {
                int t = rng() % 3;
                D.add_arc(t, i);
                D.add_arc(i, (t + 2) % 3);
            }
        }
        int cur_blk = D.count_blocked_vertices();
        auto [cd, cds] = eval(D);
        int cur_score = -cur_blk * 200 + cd * 30 + cds * 10;

        for (int st = 0; st < steps; ++st) {
            int u = rng() % n, v = rng() % (n - 1);
            if (v >= u) v++;
            Digraph nxt = D;
            if (oriented) {
                int ch = rng() % 3;
                nxt.remove_arc(u, v); nxt.remove_arc(v, u);
                if (ch == 1) nxt.add_arc(u, v);
                else if (ch == 2) nxt.add_arc(v, u);
            } else {
                if (nxt.has_arc(u, v)) nxt.remove_arc(u, v);
                else nxt.add_arc(u, v);
            }
            if (!nxt.is_source_free()) continue;
            int nb = nxt.count_blocked_vertices();
            if (nb > 2) continue;
            auto [nd, nds] = eval(nxt);
            int ns = -nb * 200 + nd * 30 + nds * 10;
            double temp = max(1.0, 40.0 * (1.0 - (double)st / steps));
            if (ns >= cur_score || U01(rng) < exp((ns - cur_score) / temp)) {
                D = nxt; cur_score = ns;
                if (nb == 0) {
                    if (nd > best_min_d1 || (nd == best_min_d1 && nds > best_min_d1s)) {
                        best_min_d1 = nd; best_min_d1s = nds; best_D = D;
                    }
                    if (nd > 0) found_gt0 = true;
                    if (nd > thr) found_gt_thr = true;
                }
            }
        }
    }
    cout << "UNBLOCKED SA n=" << setw(2) << n << (oriented ? " ori" : " gen")
         << " thr=" << thr
         << " max(min_d1)=" << setw(3) << best_min_d1
         << " (d1*=" << best_min_d1s << ")"
         << " >0:" << found_gt0 << " >thr:" << found_gt_thr << "\n";
    if (found_gt0) {
        cout << "  WITNESS (unblocked, min_d1>0): " << best_D.to_edge_string() << "\n";
    }
}

void test_mode_b_small(int n, bool oriented, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    uniform_real_distribution<double> U01(0.0, 1.0);
    int thr = 1 - (n % 2);
    int best_d1 = -999;
    Digraph best_D(n);
    bool hit = false;

    for (int r = 0; r < restarts && !hit; ++r) {
        // Seed near 3-cycle (0->1->2->0) + twin fan from 0
        Digraph D(n);
        D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
        for (int i = 3; i < n; ++i) {
            D.add_arc(0, i);
            if (i + 1 < n && (rng() % 2 == 0)) D.add_arc(i, i + 1);
            if (rng() % 2 == 0) D.add_arc(i, 0);
        }
        if (!D.is_source_free()) {
            for (int i = 0; i < n; ++i) if (D.in[i] == 0) D.add_arc((i + n - 1) % n, i);
        }
        auto score = [&](const Digraph& G) -> int {
            if (!G.is_source_free()) return -10000;
            int kings = 0, md = 999;
            for (int v = 0; v < n; ++v) {
                if (G.is_unblocked(1u << v)) {
                    kings++;
                    md = min(md, G.compute_deficits(1u << v).first);
                }
            }
            if (kings == 0) return -500;
            return (md - thr) * 100 - kings * 5;
        };
        int cur = score(D);
        for (int st = 0; st < steps; ++st) {
            int u = rng() % n, v = rng() % (n - 1);
            if (v >= u) v++;
            Digraph nxt = D;
            if (oriented) {
                int ch = rng() % 3;
                nxt.remove_arc(u, v); nxt.remove_arc(v, u);
                if (ch == 1) nxt.add_arc(u, v);
                else if (ch == 2) nxt.add_arc(v, u);
            } else {
                if (nxt.has_arc(u, v)) nxt.remove_arc(u, v);
                else nxt.add_arc(u, v);
            }
            int ns = score(nxt);
            double temp = max(1.0, 60.0 * (1.0 - (double)st / steps));
            if (ns >= cur || U01(rng) < exp((ns - cur) / temp)) {
                D = nxt; cur = ns;
                int kings = 0, md = 999;
                for (int w = 0; w < n; ++w) {
                    if (D.is_unblocked(1u << w)) {
                        kings++;
                        md = min(md, D.compute_deficits(1u << w).first);
                    }
                }
                if (kings > 0 && md > best_d1) { best_d1 = md; best_D = D; }
                if (kings > 0 && md > thr) { hit = true; best_D = D; break; }
            }
        }
    }
    cout << "MODE_B_SMALL n=" << n << (oriented ? " ori" : " gen")
         << " thr=" << thr << " HIT=" << (hit ? "YES" : "NO ")
         << " best_min_d1=" << best_d1 << "\n";
    if (hit) {
        cout << "  WITNESS (strID=" << best_D.has_strong_indom() << "): " << best_D.to_edge_string() << "\n";
    }
}

// Verify H_k(7) has NO unblocked seed of size <= 3 with delta <= thr!
Digraph make_Hk(int k, int L) {
    Digraph D(4 + L + k);
    int x = 3 + L;
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    for (int j = 0; j < L - 1; ++j) D.add_arc(3 + j, 3 + j + 1);
    D.add_arc(3 + L - 1, x);
    D.add_arc(x, 0);
    D.add_arc(x, 2);
    for (int i = 0; i < k; ++i) {
        int u = 4 + L + i;
        D.add_arc(0, u);
        D.add_arc(u, 3);
    }
    return D;
}

int main() {
    cout << "=== UNBLOCKED DIGRAPHS SA (can min_v Delta({v}) > 0?) ===\n";
    for (int n : {6, 7, 8, 9, 10, 11, 12, 13, 14}) {
        test_unblocked_sa(n, true, 80, 2000, 10000 + n);
    }
    for (int n : {6, 7, 8, 9, 10, 11, 12}) {
        test_unblocked_sa(n, false, 80, 2000, 20000 + n);
    }

    cout << "\n=== MODE (b) SMALL n=7, 8 (oriented & general, allowing strong indom too) ===\n";
    for (int n : {7, 8}) {
        test_mode_b_small(n, true, 200, 3000, 30000 + n);
        test_mode_b_small(n, false, 200, 3000, 40000 + n);
    }

    cout << "\n=== H_k(7) FOR |S| <= 3 OBSTRUCTION ===\n";
    for (int k : {4, 5, 6}) {
        Digraph D = make_Hk(k, 7);
        int thr = 1 - (D.n % 2);
        int d1 = 999, d2 = 999, d3 = 999, d3s = 999;
        for (int i = 0; i < D.n; ++i) {
            if (D.is_unblocked(1u << i)) {
                auto [a, b] = D.compute_deficits(1u << i);
                d1 = min(d1, a); d2 = min(d2, a); d3 = min(d3, a); d3s = min(d3s, b);
            }
        }
        for (int i = 0; i < D.n; ++i)
            for (int j = i + 1; j < D.n; ++j) {
                if (D.has_arc(i, j) || D.has_arc(j, i)) continue;
                uint32_t S = (1u << i) | (1u << j);
                if (D.is_unblocked(S)) {
                    auto [a, b] = D.compute_deficits(S);
                    d2 = min(d2, a); d3 = min(d3, a); d3s = min(d3s, b);
                }
            }
        for (int i = 0; i < D.n; ++i)
            for (int j = i + 1; j < D.n; ++j) {
                if (D.has_arc(i, j) || D.has_arc(j, i)) continue;
                for (int l = j + 1; l < D.n; ++l) {
                    if (D.has_arc(i, l) || D.has_arc(l, i) || D.has_arc(j, l) || D.has_arc(l, j)) continue;
                    uint32_t S = (1u << i) | (1u << j) | (1u << l);
                    if (D.is_unblocked(S)) {
                        auto [a, b] = D.compute_deficits(S);
                        d3 = min(d3, a); d3s = min(d3s, b);
                    }
                }
            }
        cout << "H_" << k << "(7) n=" << D.n << " thr=" << thr
             << " strID=" << D.has_strong_indom()
             << " d1=" << d1 << " d2=" << d2 << " d3=" << d3 << " d3*=" << d3s << "\n";
    }
    return 0;
}
