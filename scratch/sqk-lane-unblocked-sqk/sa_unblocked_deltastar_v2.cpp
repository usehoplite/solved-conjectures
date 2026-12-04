// Lead A v2: systematic circulant-twin sweep + sparse-init SA on unblocked digraphs
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph64 {
    int n;
    vector<uint64_t> out, in;
    Digraph64(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    uint64_t all_mask() const { return (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL); }
    uint64_t npp_closed(int v) const {
        uint64_t r = (1ULL << v) | out[v];
        uint64_t m = out[v];
        while (m) { int u = __builtin_ctzll(m); m &= m - 1; r |= out[u]; }
        return r;
    }
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in[v] == 0) return false;
        return true;
    }
    int blocked_arcs() const {
        int cnt = 0;
        for (int v = 0; v < n; ++v) {
            cnt += __builtin_popcountll(in[v] & ~npp_closed(v));
        }
        return cnt;
    }
    pair<int,int> singleton_deficit(int s) const {
        uint64_t all = all_mask();
        uint64_t S = 1ULL << s;
        uint64_t NpS = out[s], NmS = in[s];
        uint64_t NppS = npp_closed(s);
        uint64_t X = S | NpS | NmS;
        uint64_t J = all & ~X;

        uint64_t U = 0;
        uint64_t m = J;
        while (m) {
            int v = __builtin_ctzll(m); m &= m - 1;
            if ((in[v] & J) == 0 && !((NppS >> v) & 1ULL)) U |= (1ULL << v);
        }
        uint64_t A = 0;
        m = U;
        while (m) { int v = __builtin_ctzll(m); m &= m - 1; A |= (out[v] & J); }
        uint64_t F = J & ~(U | A);
        uint64_t I = 0;
        m = F;
        while (m) {
            int v = __builtin_ctzll(m); m &= m - 1;
            if ((in[v] & F) == 0 && (out[v] & F) == 0) I |= (1ULL << v);
        }
        int d1 = 2 - __builtin_popcountll(X) + __builtin_popcountll(U)
                 - __builtin_popcountll(A) - __builtin_popcountll(I);
        int ds = d1;
        uint64_t H = F & ~I;
        while (H) {
            bool ch = true;
            while (ch) {
                ch = false;
                uint64_t mh = H;
                while (mh) {
                    int v = __builtin_ctzll(mh); mh &= mh - 1;
                    if ((in[v] & H) == 0 && (out[v] & H) == 0) {
                        H &= ~(1ULL << v); ds -= 1; ch = true;
                    }
                }
            }
            if (!H) break;
            int best_b = -1, best_deg = -1;
            uint64_t mh = H;
            while (mh) {
                int v = __builtin_ctzll(mh); mh &= mh - 1;
                if ((in[v] & H) == 0) {
                    int deg = __builtin_popcountll(out[v] & H);
                    if (deg > best_deg) { best_deg = deg; best_b = v; }
                }
            }
            if (best_b == -1) break;
            H &= ~((1ULL << best_b) | (out[best_b] & H));
            ds += 1 - best_deg;
        }
        return {d1, ds};
    }

    pair<int,int> min_singleton() const {
        int md1 = 1e9, mds = 1e9;
        for (int v = 0; v < n; ++v) {
            auto [d1, ds] = singleton_deficit(v);
            md1 = min(md1, d1);
            mds = min(mds, ds);
        }
        return {md1, mds};
    }
};

int main() {
    cout << "=== SYSTEMATIC CIRCULANT-TWIN UNBLOCKED SWEEP ===\n";
    for (int m = 5; m <= 21; ++m) {
        vector<vector<int>> jsets;
        if (m % 3 == 0) {
            vector<int> J;
            for (int j = 1; j < m; j += 3) J.push_back(j);
            jsets.push_back(J);
        }
        if (m == 7) jsets.push_back({1, 2, 4});
        if (m == 11) jsets.push_back({1, 3, 4, 5, 9});
        if (m == 13) jsets.push_back({1, 3, 4, 9, 10, 12});
        if (m == 15) jsets.push_back({1, 4, 7, 10, 13});
        if (m == 18) jsets.push_back({1, 4, 7, 10, 13, 16});
        if (m == 21) jsets.push_back({1, 4, 7, 10, 13, 16, 19});

        for (auto& J : jsets) {
            vector<int> valid_b;
            for (int j : J) valid_b.push_back((m - j) % m);
            for (int r : {2, 4, 6}) {
                int n = m * (1 + r);
                if (n > 64) continue;
                Digraph64 D(n);
                for (int i = 0; i < m; ++i) {
                    for (int j : J) D.add_arc(i, (i + j) % m);
                    for (int t = 0; t < r; ++t) {
                        int v = m + i * r + t;
                        D.add_arc(i, v);
                        D.add_arc(v, (i + valid_b[t % valid_b.size()]) % m);
                    }
                }
                if (D.is_source_free() && D.blocked_arcs() == 0) {
                    auto [md1, mds] = D.min_singleton();
                    int thr = 1 - (n % 2);
                    if (md1 > thr || mds >= -2) {
                        cout << "  m=" << m << " |J|=" << J.size() << " r=" << r << " n=" << n
                             << " thr=" << thr << " min_d1=" << md1 << " min_ds=" << mds << "\n";
                    }
                }
            }
        }
    }

    cout << "\n=== SPARSE-INIT SA ON UNBLOCKED DIGRAPHS (n=6..24, 3-cycle-add moves) ===\n";
    mt19937_64 rng(123456789ULL);
    for (int allow_digons : {0, 1}) {
        cout << (allow_digons ? "\n--- GENERAL (digons allowed) ---\n" : "\n--- ORIENTED (no digons) ---\n");
        for (int n : {6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 24}) {
            int thr = 1 - (n % 2);
            int best_ds = -1000, best_d1 = -1000;
            bool found_ce = false;
            int restarts = 40;
            int steps = 4000;

            for (int r = 0; r < restarts && !found_ce; ++r) {
                Digraph64 D(n);
                for (int i = 0; i < n; i += 3) {
                    int a = i, b = (i + 1) % n, c = (i + 2) % n;
                    D.add_arc(a, b); D.add_arc(b, c); D.add_arc(c, a);
                }
                for (int k = 0; k < n / 2; ++k) {
                    int a = rng() % n, b = rng() % n, c = rng() % n;
                    if (a != b && b != c && c != a) {
                        if (allow_digons || (!D.has_arc(b, a) && !D.has_arc(c, b) && !D.has_arc(a, c))) {
                            D.add_arc(a, b); D.add_arc(b, c); D.add_arc(c, a);
                        }
                    }
                }

                auto [cd1, cds] = D.min_singleton();
                int cblk = D.blocked_arcs();
                double cscore = (cblk == 0 && D.is_source_free()) ? (double)cds + 0.05 * cd1 : -5.0 * cblk - 20.0 * (!D.is_source_free());
                if (cblk == 0 && D.is_source_free()) {
                    best_ds = max(best_ds, cds);
                    best_d1 = max(best_d1, cd1);
                }

                for (int st = 0; st < steps; ++st) {
                    double T = 1.2 * pow(0.05, (double)st / steps);
                    Digraph64 saved = D;
                    int mv = rng() % 4;
                    if (mv == 0) {
                        int a = rng() % n, b = rng() % n, c = rng() % n;
                        if (a != b && b != c && c != a) {
                            if (allow_digons || (!D.has_arc(b, a) && !D.has_arc(c, b) && !D.has_arc(a, c))) {
                                D.add_arc(a, b); D.add_arc(b, c); D.add_arc(c, a);
                            }
                        }
                    } else if (mv == 1) {
                        int u = rng() % n, v = rng() % (n - 1);
                        if (v >= u) ++v;
                        if (D.has_arc(u, v)) D.del_arc(u, v);
                        else { if (!allow_digons) D.del_arc(v, u); D.add_arc(u, v); }
                    } else if (mv == 2 && allow_digons) {
                        int u = rng() % n, v = rng() % (n - 1);
                        if (v >= u) ++v;
                        D.add_arc(u, v); D.add_arc(v, u);
                    } else {
                        int u = rng() % n, v = rng() % (n - 1);
                        if (v >= u) ++v;
                        for (int x = 0; x < n; ++x) {
                            if (x == v) continue;
                            if (D.has_arc(x, u)) {
                                if (allow_digons || !D.has_arc(v, x)) D.add_arc(x, v);
                            } else {
                                D.del_arc(x, v);
                            }
                        }
                    }

                    bool sf = D.is_source_free();
                    int blk = D.blocked_arcs();
                    double nscore;
                    if (sf && blk == 0) {
                        auto [nd1, nds] = D.min_singleton();
                        nscore = (double)nds + 0.05 * nd1;
                        if (nds > best_ds) best_ds = nds;
                        if (nd1 > best_d1) best_d1 = nd1;
                        if (nds > thr) {
                            found_ce = true;
                            cout << "!!! CE FOUND n=" << n << " allow_digons=" << allow_digons
                                 << " min_ds=" << nds << " > thr=" << thr << " min_d1=" << nd1 << "\n";
                            break;
                        }
                    } else {
                        nscore = -5.0 * blk - 20.0 * (!sf) - 5.0;
                    }

                    double diff = nscore - cscore;
                    if (diff >= 0 || exp(diff / T) > (double)(rng() % 1000000) / 1000000.0) {
                        cscore = nscore;
                    } else {
                        D = saved;
                    }
                }
            }
            if (!found_ce) {
                cout << "  n=" << n << " (thr=" << thr << "): 0 CEs | best min_ds=" << best_ds
                     << " best min_d1=" << best_d1 << "\n";
            }
        }
    }
    return 0;
}
