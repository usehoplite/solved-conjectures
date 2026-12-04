#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct Digraph64 {
    int n;
    vector<uint64_t> out;
    vector<uint64_t> in;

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
    bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1ULL;
    }

    uint64_t all_mask() const {
        return (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    }

    uint64_t npp_closed(int v) const {
        uint64_t r = (1ULL << v) | out[v];
        uint64_t m = out[v];
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            r |= out[u];
        }
        return r;
    }

    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in[v] == 0) return false;
        return true;
    }

    int blocked_count() const {
        int bad = 0;
        for (int v = 0; v < n; ++v) {
            if (in[v] & ~npp_closed(v)) ++bad;
        }
        return bad;
    }

    bool is_unblocked() const {
        return blocked_count() == 0;
    }

    struct DeficitRes {
        int delta1;
        int delta_star;
        int delta_star_min;
        int delta_star2;
    };

    DeficitRes compute_deficit(uint64_t S) const {
        uint64_t all = all_mask();
        uint64_t NpS = 0, NmS = 0, NppS = S;
        uint64_t m = S;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            NpS |= out[v];
            NmS |= in[v];
        }
        NppS |= NpS;
        m = NpS;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            NppS |= out[v];
        }
        uint64_t X = S | NpS | NmS;
        uint64_t J = all & ~X;

        uint64_t U = 0;
        m = J;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            if ((in[v] & J) == 0 && !((NppS >> v) & 1ULL)) {
                U |= (1ULL << v);
            }
        }
        uint64_t A = 0;
        m = U;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            A |= (out[v] & J);
        }
        uint64_t F = J & ~(U | A);
        uint64_t I = 0;
        m = F;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            if ((in[v] & F) == 0 && (out[v] & F) == 0) I |= (1ULL << v);
        }

        int d1 = 2 * __builtin_popcountll(S) - __builtin_popcountll(X)
                 + __builtin_popcountll(U) - __builtin_popcountll(A) - __builtin_popcountll(I);

        auto run_peel = [&](bool pick_max_deg, bool allow_safe_del) -> int {
            int cur_d = d1;
            uint64_t H = F & ~I;
            uint64_t C = (NppS | U | A);
            uint64_t ma = A;
            while (ma) {
                int v = __builtin_ctzll(ma);
                ma &= ma - 1;
                C |= out[v];
            }
            C &= H;

            while (H) {
                bool changed = true;
                while (changed) {
                    changed = false;
                    uint64_t mh = H;
                    while (mh) {
                        int v = __builtin_ctzll(mh);
                        mh &= mh - 1;
                        if ((in[v] & H) == 0 && (out[v] & H) == 0) {
                            H &= ~(1ULL << v);
                            cur_d -= 1;
                            changed = true;
                        }
                    }
                }
                if (!H) break;

                if (allow_safe_del) {
                    bool did_safe = false;
                    uint64_t mh = H;
                    while (mh) {
                        int v = __builtin_ctzll(mh);
                        mh &= mh - 1;
                        if ((in[v] & H) == 0) {
                            uint64_t outs = out[v] & H;
                            bool ok = true;
                            uint64_t mo = outs;
                            while (mo) {
                                int w = __builtin_ctzll(mo);
                                mo &= mo - 1;
                                if (!((C >> w) & 1ULL) && __builtin_popcountll(in[w] & H) <= 1) {
                                    ok = false;
                                    break;
                                }
                            }
                            if (ok) {
                                H &= ~(1ULL << v);
                                cur_d -= 1;
                                did_safe = true;
                                break;
                            }
                        }
                    }
                    if (did_safe) continue;
                }

                int best_b = -1;
                int best_deg = pick_max_deg ? -1 : 1000000;
                uint64_t mh = H;
                while (mh) {
                    int v = __builtin_ctzll(mh);
                    mh &= mh - 1;
                    if ((in[v] & H) == 0) {
                        int deg = __builtin_popcountll(out[v] & H);
                        if (pick_max_deg ? (deg > best_deg) : (deg < best_deg)) {
                            best_deg = deg;
                            best_b = v;
                        }
                    }
                }
                if (best_b == -1) break;
                uint64_t nb = out[best_b] & H;
                uint64_t mnb = nb;
                while (mnb) {
                    int w = __builtin_ctzll(mnb);
                    mnb &= mnb - 1;
                    C |= (out[w] & H);
                }
                H &= ~((1ULL << best_b) | nb);
                C &= H;
                cur_d += 1 - best_deg;
            }
            return cur_d;
        };

        DeficitRes res;
        res.delta1 = d1;
        res.delta_star = run_peel(true, false);
        res.delta_star_min = run_peel(false, false);
        res.delta_star2 = run_peel(true, true);
        return res;
    }

    int min_singleton_delta_star(int* out_min_d1 = nullptr, int* out_min_dstar2 = nullptr) const {
        int best_ds = 1000000;
        int best_d1 = 1000000;
        int best_ds2 = 1000000;
        for (int v = 0; v < n; ++v) {
            auto r = compute_deficit(1ULL << v);
            int ds = min(r.delta_star, r.delta_star_min);
            if (ds < best_ds) best_ds = ds;
            if (r.delta1 < best_d1) best_d1 = r.delta1;
            if (r.delta_star2 < best_ds2) best_ds2 = r.delta_star2;
        }
        if (out_min_d1) *out_min_d1 = best_d1;
        if (out_min_dstar2) *out_min_dstar2 = best_ds2;
        return best_ds;
    }
};

struct DigraphGen {
    int n;
    vector<vector<int>> out, in;
    DigraphGen(int n_) : n(n_), out(n_), in(n_) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        for (int x : out[u]) if (x == v) return;
        out[u].push_back(v);
        in[v].push_back(u);
    }
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in[v].empty()) return false;
        return true;
    }
    bool is_unblocked() const {
        vector<int> vis(n, -1);
        for (int v = 0; v < n; ++v) {
            vis[v] = v;
            for (int u : out[v]) {
                vis[u] = v;
                for (int w : out[u]) vis[w] = v;
            }
            for (int u : in[v]) if (vis[u] != v) return false;
        }
        return true;
    }
    pair<int, int> singleton_deficit(int s) const {
        vector<int> inX(n, 0), inNpp(n, 0), inU(n, 0), inA(n, 0), inH(n, 0);
        inX[s] = 1;
        inNpp[s] = 1;
        for (int u : out[s]) {
            inX[u] = 1;
            inNpp[u] = 1;
            for (int w : out[u]) inNpp[w] = 1;
        }
        for (int u : in[s]) inX[u] = 1;

        int cntX = 0, cntU = 0, cntA = 0, cntI = 0;
        for (int v = 0; v < n; ++v) if (inX[v]) ++cntX;

        for (int v = 0; v < n; ++v) {
            if (inX[v]) continue;
            bool src = true;
            for (int u : in[v]) if (!inX[u]) { src = false; break; }
            if (src && !inNpp[v]) { inU[v] = 1; ++cntU; }
        }
        for (int v = 0; v < n; ++v) {
            if (!inU[v]) continue;
            for (int w : out[v]) {
                if (!inX[w] && !inU[w] && !inA[w]) { inA[w] = 1; ++cntA; }
            }
        }
        for (int v = 0; v < n; ++v) {
            if (!inX[v] && !inU[v] && !inA[v]) inH[v] = 1;
        }
        vector<int> iso;
        for (int v = 0; v < n; ++v) {
            if (!inH[v]) continue;
            bool has_in = false, has_out = false;
            for (int u : in[v]) if (inH[u]) { has_in = true; break; }
            for (int w : out[v]) if (inH[w]) { has_out = true; break; }
            if (!has_in && !has_out) { iso.push_back(v); ++cntI; }
        }
        for (int v : iso) inH[v] = 0;

        int d1 = 2 - cntX + cntU - cntA - cntI;
        int ds = d1;
        while (true) {
            bool changed = true;
            while (changed) {
                changed = false;
                for (int v = 0; v < n; ++v) {
                    if (!inH[v]) continue;
                    bool has_in = false, has_out = false;
                    for (int u : in[v]) if (inH[u]) { has_in = true; break; }
                    for (int w : out[v]) if (inH[w]) { has_out = true; break; }
                    if (!has_in && !has_out) { inH[v] = 0; ds -= 1; changed = true; }
                }
            }
            int best_b = -1, best_deg = -1;
            for (int v = 0; v < n; ++v) {
                if (!inH[v]) continue;
                bool has_in = false;
                for (int u : in[v]) if (inH[u]) { has_in = true; break; }
                if (!has_in) {
                    int deg = 0;
                    for (int w : out[v]) if (inH[w]) ++deg;
                    if (deg > best_deg) { best_deg = deg; best_b = v; }
                }
            }
            if (best_b == -1) break;
            vector<int> rem;
            rem.push_back(best_b);
            for (int w : out[best_b]) if (inH[w]) rem.push_back(w);
            for (int x : rem) inH[x] = 0;
            ds += 1 - best_deg;
        }
        return {d1, ds};
    }
};

void print_graph64(const Digraph64& D) {
    cout << "WITNESS n=" << D.n << " arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.has_arc(u, v)) {
                if (!first) cout << ",";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
        }
    }
    cout << "]\n";
}

void test_structured_families() {
    cout << "=== STRUCTURED UNBLOCKED FAMILIES (n=20..108) ===\n";
    for (int r : {2, 4, 6, 7, 9, 11}) {
        int m = 9;
        DigraphGen D(m * (1 + r));
        int jumps[3] = {1, 4, 7};
        for (int i = 0; i < m; ++i) {
            for (int j : jumps) D.add_arc(i, (i + j) % m);
            for (int t = 0; t < r; ++t) {
                int b = m + i * r + t;
                D.add_arc(i, b);
                D.add_arc(b, (i + 2) % m);
            }
        }
        int min_d1 = 1e9, min_ds = 1e9;
        for (int v = 0; v < D.n; ++v) {
            auto [d1, ds] = D.singleton_deficit(v);
            min_d1 = min(min_d1, d1);
            min_ds = min(min_ds, ds);
        }
        int thr = 1 - (D.n % 2);
        cout << "  U_{C9(1,4,7), r=" << r << "} n=" << D.n << " unblk=" << D.is_unblocked()
             << " thr=" << thr << " min_d1=" << min_d1 << " min_ds=" << min_ds << "\n";
    }

    for (int r : {4, 6, 7, 9}) {
        int m = 9;
        DigraphGen D(m * (1 + r));
        int jumps[3] = {1, 4, 7};
        int back[3] = {2, 5, 8};
        for (int i = 0; i < m; ++i) {
            for (int j : jumps) D.add_arc(i, (i + j) % m);
            for (int t = 0; t < r; ++t) {
                int b = m + i * r + t;
                D.add_arc(i, b);
                for (int bk : back) D.add_arc(b, (i + bk) % m);
            }
        }
        int min_d1 = 1e9, min_ds = 1e9;
        for (int v = 0; v < D.n; ++v) {
            auto [d1, ds] = D.singleton_deficit(v);
            min_d1 = min(min_d1, d1);
            min_ds = min(min_ds, ds);
        }
        int thr = 1 - (D.n % 2);
        cout << "  U_3back_{C9, r=" << r << "} n=" << D.n << " unblk=" << D.is_unblocked()
             << " thr=" << thr << " min_d1=" << min_d1 << " min_ds=" << min_ds << "\n";
    }

    for (int m : {9, 12, 15}) {
        for (int r : {3, 5, 7}) {
            DigraphGen D(m * (1 + r));
            for (int i = 0; i < m; ++i) {
                for (int j = 1; j < m; j += 3) D.add_arc(i, (i + j) % m);
                for (int t = 0; t < r; ++t) {
                    int b = m + i * r + t;
                    D.add_arc(i, b);
                    D.add_arc(b, (i + 2) % m);
                    for (int d = 1; d <= (r - 1) / 2; ++d) {
                        D.add_arc(b, m + i * r + (t + d) % r);
                    }
                }
            }
            if (D.is_unblocked()) {
                int min_d1 = 1e9, min_ds = 1e9;
                for (int v = 0; v < D.n; ++v) {
                    auto [d1, ds] = D.singleton_deficit(v);
                    min_d1 = min(min_d1, d1);
                    min_ds = min(min_ds, ds);
                }
                int thr = 1 - (D.n % 2);
                cout << "  U_tourn_{C" << m << ", r=" << r << "} n=" << D.n
                     << " thr=" << thr << " min_d1=" << min_d1 << " min_ds=" << min_ds << "\n";
            }
        }
    }

    // Also test: what if we take a tournament T on m vertices (all arcs in 3-cycles, e.g. Paley_7 or RegT_9)
    // and attach r twins B_i to each vertex a_i with N^-(B_i) = {a_i}, N^+(B_i) = {one in-neighbor of a_i}?
    for (int r : {2, 4, 6, 8, 10}) {
        int m = 7;
        DigraphGen D(m * (1 + r));
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < m; ++i) {
            for (int j : qr) D.add_arc(i, (i + j) % m);
            for (int t = 0; t < r; ++t) {
                int b = m + i * r + t;
                D.add_arc(i, b);
                D.add_arc(b, (i + 3) % m); // 3 is non-QR, so (i+3) -> i in Paley_7!
            }
        }
        int min_d1 = 1e9, min_ds = 1e9;
        for (int v = 0; v < D.n; ++v) {
            auto [d1, ds] = D.singleton_deficit(v);
            min_d1 = min(min_d1, d1);
            min_ds = min(min_ds, ds);
        }
        int thr = 1 - (D.n % 2);
        cout << "  U_{Paley7, r=" << r << "} n=" << D.n << " unblk=" << D.is_unblocked()
             << " thr=" << thr << " min_d1=" << min_d1 << " min_ds=" << min_ds << "\n";
    }

    mt19937 rng(42);
    for (int trial = 0; trial < 200; ++trial) {
        int m = 7;
        vector<int> sz(m);
        int tot = 0;
        for (int i = 0; i < m; ++i) { sz[i] = 1 + (rng() % 8); tot += sz[i]; }
        DigraphGen D(tot);
        vector<int> off(m + 1, 0);
        for (int i = 0; i < m; ++i) off[i + 1] = off[i] + sz[i];
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < m; ++i) {
            for (int j : qr) {
                int k = (i + j) % m;
                for (int u = off[i]; u < off[i + 1]; ++u)
                    for (int v = off[k]; v < off[k + 1]; ++v)
                        D.add_arc(u, v);
            }
        }
        int min_ds = 1e9;
        for (int i = 0; i < m; ++i) {
            auto [d1, ds] = D.singleton_deficit(off[i]);
            min_ds = min(min_ds, ds);
        }
        int thr = 1 - (D.n % 2);
        if (min_ds > thr) {
            cout << "  !!! FOUND Paley_7 blowup CE: n=" << D.n << " min_ds=" << min_ds << " > thr=" << thr << "\n";
        }
    }
}

int main() {
    test_structured_families();

    cout << "\n=== SA ATTACK ON UNBLOCKED DIGRAPHS (n=6..18, oriented & general) ===\n";
    mt19937_64 rng(20261204ULL);

    for (int allow_digons : {0, 1}) {
        cout << (allow_digons ? "\n--- GENERAL (digons allowed) ---\n" : "\n--- ORIENTED (no digons) ---\n");
        for (int n = 6; n <= 18; ++n) {
            int thr = 1 - (n % 2);
            int global_best_ds = -1000;
            int global_best_d1 = -1000;
            Digraph64 best_D(n);
            bool found_ce = false;

            int restarts = (n <= 12) ? 35 : 20;
            int steps = (n <= 12) ? 3500 : 2500;

            for (int r = 0; r < restarts && !found_ce; ++r) {
                Digraph64 D(n);
                vector<int> cls(n);
                for (int i = 0; i < n; ++i) cls[i] = i % 3;
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j)
                        if (cls[j] == (cls[i] + 1) % 3) D.add_arc(i, j);

                int cur_blk = D.blocked_count();
                int cur_d1 = -1000, cur_ds2 = -1000;
                int cur_ds = (cur_blk == 0 && D.is_source_free()) ? D.min_singleton_delta_star(&cur_d1, &cur_ds2) : -100;
                double cur_score = (cur_blk == 0 && D.is_source_free()) ? (double)cur_ds + 0.05 * cur_d1 : -50.0 * cur_blk - 100.0 * (!D.is_source_free());

                for (int st = 0; st < steps; ++st) {
                    double T = 1.5 * pow(0.05, (double)st / steps);
                    int u = rng() % n;
                    int v = rng() % (n - 1);
                    if (v >= u) ++v;

                    int move_type = rng() % 2;
                    bool had_uv = D.has_arc(u, v);
                    bool had_vu = D.has_arc(v, u);

                    if (move_type == 0) {
                        if (had_uv) D.del_arc(u, v);
                        else {
                            if (!allow_digons && had_vu) D.del_arc(v, u);
                            D.add_arc(u, v);
                        }
                    } else {
                        if (had_uv && !had_vu) { D.del_arc(u, v); D.add_arc(v, u); }
                        else if (!had_uv && had_vu) { D.del_arc(v, u); D.add_arc(u, v); }
                        else if (!had_uv && !had_vu) { D.add_arc(u, v); }
                        else { D.del_arc(u, v); }
                    }

                    bool sf = D.is_source_free();
                    int blk = D.blocked_count();
                    double new_score;
                    int new_ds = -100, new_d1 = -100, new_ds2 = -100;
                    if (sf && blk == 0) {
                        new_ds = D.min_singleton_delta_star(&new_d1, &new_ds2);
                        new_score = (double)new_ds + 0.05 * new_d1;
                        if (new_ds > global_best_ds || (new_ds == global_best_ds && new_d1 > global_best_d1)) {
                            global_best_ds = new_ds;
                            global_best_d1 = new_d1;
                            best_D = D;
                        }
                        if (new_ds > thr) {
                            found_ce = true;
                            cout << "!!! COUNTEREXAMPLE FOUND at n=" << n << " (allow_digons=" << allow_digons
                                 << "): min_ds=" << new_ds << " > thr=" << thr
                                 << " min_d1=" << new_d1 << " min_ds2=" << new_ds2 << "\n";
                            print_graph64(D);
                            break;
                        }
                    } else {
                        new_score = -10.0 * blk - 30.0 * (!sf) - 5.0;
                    }

                    double diff = new_score - cur_score;
                    if (diff >= 0 || exp(diff / T) > (double)(rng() % 1000000) / 1000000.0) {
                        cur_score = new_score;
                        cur_blk = blk;
                        cur_ds = new_ds;
                    } else {
                        if (had_uv) D.add_arc(u, v); else D.del_arc(u, v);
                        if (had_vu) D.add_arc(v, u); else D.del_arc(v, u);
                    }
                }
            }
            if (!found_ce) {
                cout << "  n=" << n << " (thr=" << thr << "): 0 CEs | best min_ds=" << global_best_ds
                     << " best min_d1=" << global_best_d1 << "\n";
            }
        }
    }
    return 0;
}
