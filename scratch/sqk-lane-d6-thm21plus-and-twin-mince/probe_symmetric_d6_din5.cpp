#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out0, out1, in0, in1;
    vector<int> dout, din;

    Digraph(int n_ = 0) : n(n_), out0(n_, 0), out1(n_, 0), in0(n_, 0), in1(n_, 0), dout(n_, 0), din(n_, 0) {}

    inline bool has_arc(int u, int v) const {
        return (v < 64) ? ((out0[u] >> v) & 1ULL) : ((out1[u] >> (v - 64)) & 1ULL);
    }
    inline void add_arc(int u, int v) {
        if (u == v || has_arc(u, v)) return;
        if (v < 64) out0[u] |= (1ULL << v); else out1[u] |= (1ULL << (v - 64));
        if (u < 64) in0[v] |= (1ULL << u); else in1[v] |= (1ULL << (u - 64));
        dout[u]++; din[v]++;
    }
    bool is_oriented() const {
        for (int u = 0; u < n; u++)
            if ((out0[u] & in0[u]) || (out1[u] & in1[u])) return false;
        return true;
    }
    bool is_sf_and_srcf() const {
        for (int u = 0; u < n; u++) if (dout[u] == 0 || din[u] == 0) return false;
        return true;
    }
    int max_dout() const { return *max_element(dout.begin(), dout.end()); }
    int max_din() const { return *max_element(din.begin(), din.end()); }

    int eval_M(int v) const {
        if (dout[v] == 0) return 999;
        uint64_t rem0 = (n >= 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        uint64_t rem1 = (n > 64) ? ((n == 128) ? ~0ULL : ((1ULL << (n - 64)) - 1ULL)) : 0ULL;
        uint64_t del0 = out0[v], del1 = out1[v];
        if (v < 64) del0 |= (1ULL << v); else del1 |= (1ULL << (v - 64));
        rem0 &= ~del0; rem1 &= ~del1;

        uint64_t sv0 = 0, sv1 = 0;
        uint64_t x = rem0;
        while (x) {
            int u = __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) sv0 |= (1ULL << u);
        }
        x = rem1;
        while (x) {
            int u = 64 + __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) sv1 |= (1ULL << (u - 64));
        }

        int q0_cnt = 0, p0_cnt = 0;
        while (true) {
            int pick = -1;
            x = rem0;
            while (x) {
                int u = __builtin_ctzll(x); x &= x - 1;
                if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                    if ((out0[u] & rem0) != 0 || (out1[u] & rem1) != 0) { pick = u; break; }
                }
            }
            if (pick == -1) {
                x = rem1;
                while (x) {
                    int u = 64 + __builtin_ctzll(x); x &= x - 1;
                    if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                        if ((out0[u] & rem0) != 0 || (out1[u] & rem1) != 0) { pick = u; break; }
                    }
                }
            }
            if (pick == -1) break;
            q0_cnt++;
            uint64_t o0 = out0[pick] & rem0;
            uint64_t o1 = out1[pick] & rem1;
            p0_cnt += __builtin_popcountll(o0) + __builtin_popcountll(o1);
            rem0 &= ~o0; rem1 &= ~o1;
            if (pick < 64) rem0 &= ~(1ULL << pick); else rem1 &= ~(1ULL << (pick - 64));
        }

        int s_iso = 0, i_cov = 0;
        x = rem0;
        while (x) {
            int u = __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                if ((sv0 >> u) & 1ULL) s_iso++; else i_cov++;
            }
        }
        x = rem1;
        while (x) {
            int u = 64 + __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                if ((sv1 >> (u - 64)) & 1ULL) s_iso++; else i_cov++;
            }
        }
        return s_iso - dout[v] - (p0_cnt - q0_cnt) - i_cov;
    }

    int min_M_all() const {
        int mn = 999;
        for (int v = 0; v < n; v++) mn = min(mn, eval_M(v));
        return mn;
    }
    // Fast min_M for cyclic symmetry (only check 1 representative per orbit)
    int min_M_reps(const vector<int>& reps) const {
        int mn = 999;
        for (int v : reps) mn = min(mn, eval_M(v));
        return mn;
    }
};

// Build cyclic Z_k quotient graph with t types of vertices per layer,
// where type a has multiplicity mult[a], and we specify directed block-arcs (a, b, shift)
// meaning every vertex of type a in layer c points to every vertex of type b in layer (c+shift)%k
// (or if a==b && shift==0: non-self arcs, or matching, etc.)
int main() {
    mt19937_64 rng(424242);

    cout << "=== 1. Random Z_k-symmetric multi-orbit oriented SF search (Delta+ <= 6) ===\n";
    // Each layer c in Z_k has B blocks of sizes s_0, ..., s_{B-1} (sum = S, n = k*S <= 120).
    // Between block (c, a) and block ((c+d)%k, b), we can put:
    //   0 = no arcs
    //   1 = complete bipartite (all -> all)
    //   2 = 1-to-1 matching (if s_a == s_b)
    //   3 = anti-matching (all except i->i, if s_a == s_b)
    //   4 = hub-to-leaves (if s_b = L * s_a: hub j -> its L leaves)
    //   5 = leaves-to-other-hubs (if s_a = L * s_b: leaf (j,t) -> all hubs j2 != j)
    //   6 = leaves-to-same-hub (if s_a = L * s_b: leaf (j,t) -> hub j)
    int best_M_d6 = -999;
    int best_M_din5_ori = -999;
    int best_M_din5_dig = -999;
    int tested_d6 = 0, tested_din5_ori = 0, tested_din5_dig = 0;

    // Test 2-block and 3-block cyclic templates
    // Template A: k layers, each has m hubs and m*L leaves (generalized G with arbitrary shifts & cross-layer arcs)
    for (int k : {3, 4, 5, 6, 7}) {
        for (int m = 1; m <= 5; m++) {
            for (int L = 1; L <= 5; L++) {
                int n = k * (m + m * L);
                if (n > 120) continue;
                // Try random valid oriented arc patterns on the 2-orbit (hub, leaf) template
                for (int trial = 0; trial < 400; trial++) {
                    Digraph D(n);
                    int per = m + m * L;
                    auto hub = [&](int c, int j) { return ((c % k + k) % k) * per + j; };
                    auto leaf = [&](int c, int j, int t) { return ((c % k + k) % k) * per + m + j * L + t; };
                    // Hub -> hub shifts
                    int hh_mode = rng() % 4;
                    int hh_shift1 = 1 + rng() % (k - 1);
                    int hh_shift2 = (rng() % 2) ? (1 + rng() % (k - 1)) : -1;
                    for (int c = 0; c < k; c++) {
                        for (int j = 0; j < m; j++) {
                            if (hh_mode == 0) {
                                for (int j2 = 0; j2 < m; j2++) D.add_arc(hub(c, j), hub(c + hh_shift1, j2));
                            } else if (hh_mode == 1) {
                                D.add_arc(hub(c, j), hub(c + hh_shift1, j));
                                if (m >= 2) D.add_arc(hub(c, j), hub(c + hh_shift1, (j + 1) % m));
                            } else if (hh_mode == 2) {
                                D.add_arc(hub(c, j), hub(c + hh_shift1, j));
                                if (hh_shift2 >= 0) D.add_arc(hub(c, j), hub(c + hh_shift2, j));
                            } else {
                                for (int j2 = 0; j2 < m; j2++) if (j2 != j) D.add_arc(hub(c, j), hub(c + hh_shift1, j2));
                            }
                            // Hub -> leaves
                            int hl_shift = rng() % k;
                            for (int t = 0; t < L; t++) D.add_arc(hub(c, j), leaf(c + hl_shift, j, t));
                            // Leaves -> hubs
                            int lh_shift = rng() % k;
                            int lh_mode = rng() % 4;
                            for (int t = 0; t < L; t++) {
                                int lf = leaf(c, j, t);
                                if (lh_mode == 0) {
                                    for (int j2 = 0; j2 < m; j2++) if (j2 != j) D.add_arc(lf, hub(c + lh_shift, j2));
                                } else if (lh_mode == 1) {
                                    D.add_arc(lf, hub(c + lh_shift, j));
                                } else if (lh_mode == 2) {
                                    for (int j2 = 0; j2 < m; j2++) D.add_arc(lf, hub(c + lh_shift, j2));
                                } else {
                                    D.add_arc(lf, hub(c + lh_shift, (j + 1) % m));
                                    if (m >= 3) D.add_arc(lf, hub(c + lh_shift, (j + 2) % m));
                                }
                                // Optional leaf -> leaf or extra leaf -> hub
                                if (rng() % 3 == 0) {
                                    int lh2 = rng() % k;
                                    D.add_arc(lf, hub(c + lh2, (j + t) % m));
                                }
                            }
                        }
                    }
                    if (!D.is_sf_and_srcf()) continue;
                    bool ori = D.is_oriented();
                    int mdo = D.max_dout();
                    int mdi = D.max_din();
                    vector<int> reps = {hub(0, 0), leaf(0, 0, 0)};
                    if (L >= 2) reps.push_back(leaf(0, 0, 1));
                    if (ori && mdo <= 6) {
                        tested_d6++;
                        int mm = D.min_M_reps(reps);
                        if (mm > best_M_d6) {
                            int mm_full = D.min_M_all();
                            if (mm_full > best_M_d6) {
                                best_M_d6 = mm_full;
                                cout << "  [NEW BEST D+<=6 Ori] n=" << n << " k=" << k << " m=" << m << " L=" << L
                                     << " D+=" << mdo << " D-=" << mdi << " minM=" << mm_full << "\n";
                            }
                        }
                    }
                    if (mdi <= 5) {
                        if (ori) {
                            tested_din5_ori++;
                            int mm = D.min_M_reps(reps);
                            if (mm > best_M_din5_ori) {
                                int mm_full = D.min_M_all();
                                if (mm_full > best_M_din5_ori) {
                                    best_M_din5_ori = mm_full;
                                    cout << "  [NEW BEST D-<=5 Ori] n=" << n << " k=" << k << " m=" << m << " L=" << L
                                         << " D+=" << mdo << " D-=" << mdi << " minM=" << mm_full << "\n";
                                }
                            }
                        } else {
                            tested_din5_dig++;
                            int mm = D.min_M_reps(reps);
                            if (mm > best_M_din5_dig) {
                                int mm_full = D.min_M_all();
                                if (mm_full > best_M_din5_dig) {
                                    best_M_din5_dig = mm_full;
                                    cout << "  [NEW BEST D-<=5 Dig] n=" << n << " k=" << k << " m=" << m << " L=" << L
                                         << " D+=" << mdo << " D-=" << mdi << " minM=" << mm_full << "\n";
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "Template A done: tested_d6=" << tested_d6 << " best_M_d6=" << best_M_d6
         << " | tested_din5_ori=" << tested_din5_ori << " best_M_din5_ori=" << best_M_din5_ori
         << " | tested_din5_dig=" << tested_din5_dig << " best_M_din5_dig=" << best_M_din5_dig << "\n";

    cout << "\n=== 2. 3-Type (Hub + Buffer + Leaf) Cyclic Search (Delta+ <= 6 & Delta- <= 5) ===\n";
    // k layers, each has m hubs, b buffers, L leaves per hub (or per layer)
    // In particular: hubs -> next hubs & buffers & leaves; buffers -> hubs/leaves; leaves -> buffers/hubs
    int tested3_d6 = 0, tested3_din5 = 0;
    int best3_d6 = -999, best3_din5 = -999;
    for (int k : {3, 4, 5}) {
        for (int m = 1; m <= 4; m++) {
            for (int b = 1; b <= 4; b++) {
                for (int L = 2; L <= 5; L++) {
                    int per = m + b + L;
                    int n = k * per;
                    if (n > 120) continue;
                    for (int trial = 0; trial < 300; trial++) {
                        Digraph D(n);
                        auto H = [&](int c, int j) { return ((c % k + k) % k) * per + j; };
                        auto B = [&](int c, int j) { return ((c % k + k) % k) * per + m + j; };
                        auto LF = [&](int c, int j) { return ((c % k + k) % k) * per + m + b + j; };
                        // Random block-level arcs (3x3 block pairs x shifts)
                        for (int t1 = 0; t1 < 3; t1++) {
                            for (int t2 = 0; t2 < 3; t2++) {
                                if (rng() % 3 != 0) continue;
                                int sh = rng() % k;
                                if (t1 == t2 && sh == 0) continue;
                                int s1 = (t1 == 0 ? m : (t1 == 1 ? b : L));
                                int s2 = (t2 == 0 ? m : (t2 == 1 ? b : L));
                                int mode = rng() % 3; // 0=all, 1=mod-match, 2=mod-2
                                for (int c = 0; c < k; c++) {
                                    for (int i = 0; i < s1; i++) {
                                        int u = (t1 == 0 ? H(c, i) : (t1 == 1 ? B(c, i) : LF(c, i)));
                                        if (mode == 0) {
                                            for (int j = 0; j < s2; j++) {
                                                int v = (t2 == 0 ? H(c + sh, j) : (t2 == 1 ? B(c + sh, j) : LF(c + sh, j)));
                                                D.add_arc(u, v);
                                            }
                                        } else if (mode == 1) {
                                            int j = i % s2;
                                            int v = (t2 == 0 ? H(c + sh, j) : (t2 == 1 ? B(c + sh, j) : LF(c + sh, j)));
                                            D.add_arc(u, v);
                                        } else {
                                            for (int j = 0; j < s2; j++) if (j != i % s2) {
                                                int v = (t2 == 0 ? H(c + sh, j) : (t2 == 1 ? B(c + sh, j) : LF(c + sh, j)));
                                                D.add_arc(u, v);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if (!D.is_sf_and_srcf() || !D.is_oriented()) continue;
                        int mdo = D.max_dout(), mdi = D.max_din();
                        vector<int> reps = {H(0, 0), B(0, 0), LF(0, 0)};
                        if (mdo <= 6) {
                            tested3_d6++;
                            int mm = D.min_M_reps(reps);
                            if (mm > best3_d6) {
                                int mm_full = D.min_M_all();
                                if (mm_full > best3_d6) {
                                    best3_d6 = mm_full;
                                    cout << "  [NEW BEST 3-Type D+<=6 Ori] n=" << n << " k=" << k << " m=" << m << " b=" << b << " L=" << L
                                         << " D+=" << mdo << " D-=" << mdi << " minM=" << mm_full << "\n";
                                }
                            }
                        }
                        if (mdi <= 5) {
                            tested3_din5++;
                            int mm = D.min_M_reps(reps);
                            if (mm > best3_din5) {
                                int mm_full = D.min_M_all();
                                if (mm_full > best3_din5) {
                                    best3_din5 = mm_full;
                                    cout << "  [NEW BEST 3-Type D-<=5 Ori] n=" << n << " k=" << k << " m=" << m << " b=" << b << " L=" << L
                                         << " D+=" << mdo << " D-=" << mdi << " minM=" << mm_full << "\n";
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "Template B done: tested3_d6=" << tested3_d6 << " best3_d6=" << best3_d6
         << " | tested3_din5=" << tested3_din5 << " best3_din5=" << best3_din5 << "\n";
    return 0;
}
