#include <bits/stdc++.h>
using namespace std;
using Mask = uint64_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_indep(Mask S) const {
        Mask tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if (out[u] & S) return false;
        }
        return true;
    }
    Mask out_closed(Mask S) const {
        Mask res = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    Mask reach2(Mask S) const { return out_closed(out_closed(S)); }
    bool is_qk(Mask S) const { return is_indep(S) && reach2(S) == ((1ULL << n) - 1); }
    bool is_t01_qk(Mask S, int v) const { return is_qk(S) && ((out_closed(S) >> v) & 1ULL); }
};

bool ok_bt(const Digraph& D, Mask uncov, Mask allowed, Mask& K) {
    if (uncov == 0) return true;
    Mask tmp = uncov;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        Mask cov_by = (D.in[u] & allowed) | (((allowed >> u) & 1ULL) ? (1ULL << u) : 0);
        if (cov_by == 0) return false;
        if ((cov_by & (cov_by - 1)) == 0) {
            int w = __builtin_ctzll(cov_by);
            K |= (1ULL << w);
            Mask nuncov = uncov & ~((1ULL << w) | D.out[w]);
            Mask nallow = allowed & ~((1ULL << w) | D.out[w] | D.in[w]);
            if (ok_bt(D, nuncov, nallow, K)) return true;
            K &= ~(1ULL << w);
            return false;
        }
    }
    int best_u = -1, best_c = 100;
    tmp = uncov;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        Mask cov_by = (D.in[u] & allowed) | (((allowed >> u) & 1ULL) ? (1ULL << u) : 0);
        int c = __builtin_popcountll(cov_by);
        if (c < best_c) { best_c = c; best_u = u; }
    }
    Mask cov_by = (D.in[best_u] & allowed) | (((allowed >> best_u) & 1ULL) ? (1ULL << best_u) : 0);
    while (cov_by) {
        int w = __builtin_ctzll(cov_by);
        cov_by &= cov_by - 1;
        K |= (1ULL << w);
        Mask nuncov = uncov & ~((1ULL << w) | D.out[w]);
        Mask nallow = allowed & ~((1ULL << w) | D.out[w] | D.in[w]);
        if (ok_bt(D, nuncov, nallow, K)) return true;
        K &= ~(1ULL << w);
    }
    return false;
}

Mask get_out_kernel(const Digraph& D, Mask sub) {
    Mask K = 0;
    bool ok = ok_bt(D, sub, sub, K);
    assert(ok);
    return K;
}

void gen_cograph_rec(Digraph& D, int l, int r, double p_digon, mt19937_64& rng) {
    int len = r - l;
    if (len <= 1) return;
    int op = rng() % 2;
    int split = l + 1 + (rng() % (len - 1));
    gen_cograph_rec(D, l, split, p_digon, rng);
    gen_cograph_rec(D, split, r, p_digon, rng);
    if (op == 1) {
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int i = l; i < split; ++i) {
            for (int j = split; j < r; ++j) {
                double x = U(rng);
                if (x < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (x < p_digon + (1.0 - p_digon) * 0.5) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
    }
}

// Test Cograph Join H = L join S (|L| > floor(m/2), |S| <= floor(m/2))
// Key Idea for BOTH v in L (when H[L] has sources) and v in S (when W* has sources):
// Look at ANY subset T <= L of size <= floor(m/2):
// In Case 2 (v in L, H[L] has sources):
//   Apply Covered-Source Completion to H[L] -> get IS T <= L of size <= floor(|L|/2) <= floor(m/2)
//   that 2-dominates L \ Src(H[L])!
//   Wait: what if we apply T01-Covered-Source Completion to (H[L], v)?!
//   Let's check: in those cases where |Src(H[L])| > floor(m/2) AND S has NO T01-QK of H,
//   WHAT does a T01-SQK Q <= L look like?!
//   Specifically:
//   Does Q = {u} (size 1!) or Q <= L \ Src(H[L]) work?
//   Wait: if S has NO T01-QK of H, WHY does S have no T01-QK of H?!
//   By our Universal Join Complement Lemma, if Q_L is ANY T01-QK of H[L] and S has NO T01-QK of H,
//   then Q_L MUST 2-dominate ALL of S!!
//   AND EVEN MORE: if S has NO T01-QK of H, then EVERY vertex s in S that has s -> v MUST FAIL to 2-dominate H
//   via ANY QK of H[S] — wait: what if N^-(v) & S == empty (i.e. v -> S)!!
//   OH!! WAIT A SECOND!!
//   IF v -> S (NO arc from S to v), then v ALREADY 1-DOMINATES ALL OF S!!
//   AND EVERY vertex x in Src(H[L]) has an in-neighbor in S, so v -> y -> x 2-DOMINATES ALL OF Src(H[L])!!
//   WHOA!! STOP EVERYTHING AND TEST THAT!!
void test_cograph_v_to_S(mt19937_64& rng) {
    int total_srcL_big_noS = 0;
    int of_those_v_to_all_S = 0;
    int of_those_Q_has_v = 0;
    int of_those_Q_in_L_covers_S = 0;
    // Also test: if we take T = covered-source completion of H[L] - N^+[v] (or T01-CSC of H[L]):
    int test_csc_v = 0, pass_csc_v_or_S = 0;

    for (int m = 5; m <= 12; ++m) {
        int half = m / 2;
        for (int trial = 0; trial < 5000; ++trial) {
            int szL = half + 1 + (rng() % (m - half - 1));
            Digraph D(m);
            double pd = (trial % 3 == 0) ? 0.0 : 0.2;
            int splitL = 1 + (rng() % (szL - 1));
            gen_cograph_rec(D, 0, splitL, pd, rng);
            gen_cograph_rec(D, splitL, szL, pd, rng);
            gen_cograph_rec(D, szL, m, pd, rng);
            uniform_real_distribution<double> U(0.0, 1.0);
            double p_LtoS = (trial % 4 == 0) ? 0.2 : ((trial % 4 == 1) ? 0.8 : 0.5);
            for (int i = 0; i < szL; ++i) {
                for (int j = szL; j < m; ++j) {
                    double x = U(rng);
                    if (x < pd) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (x < pd + (1.0 - pd) * p_LtoS) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
            if (!D.source_free()) continue;
            Mask L = (1ULL << szL) - 1;
            Mask S = ((1ULL << m) - 1) ^ L;
            Mask srcL = 0;
            for (int i = 0; i < szL; ++i) if ((D.in[i] & L) == 0) srcL |= (1ULL << i);
            int v = rng() % szL;
            if (__builtin_popcountll(srcL) <= half) continue;

            bool okS = false;
            for (Mask sub = S; sub > 0; sub = (sub - 1) & S) {
                if (D.is_t01_qk(sub, v)) { okS = true; break; }
            }
            if (!okS) {
                total_srcL_big_noS++;
                if ((D.out[v] & S) == S) of_those_v_to_all_S++;
                // Check if {v} alone is a QK of H, or what min T01-QK in L looks like
                bool has_v_qk = false;
                for (Mask sub = L; sub > 0; sub = (sub - 1) & L) {
                    if (__builtin_popcountll(sub) <= half && ((sub >> v) & 1ULL) && D.is_qk(sub)) {
                        has_v_qk = true; break;
                    }
                }
                if (has_v_qk) of_those_Q_has_v++;
            }
        }
    }
    cout << "=== Cograph Join (v in L, |Src(L)| > half, S has NO T01-QK) ===\n";
    cout << "total: " << total_srcL_big_noS
         << " | v -> all S: " << of_those_v_to_all_S
         << " | L has T0-SQK (v in Q): " << of_those_Q_has_v << "\n";
}

// Test 2-KP: what if we use K1_v (forcing v into K1 or N^+(K1)) AND check:
// (1) Q1 = (K1 \ N^+(K2)) U K2, or Q2 = ok(K1 U L2) where K1 = ok(A1), L2 = ok(A2).
// Wait: in probe_deep.cpp, ONLY 8 / 2685 large_Q1 cases failed exact_T01_in_(V\Q1)Uv!
// Let's check if ANY of those 8 cases fail when we ALSO allow Q1's reverse-order Q2,
// AND let's print the first 2 failing cases to see their exact structure!
void test_2kp_8cases(mt19937_64& rng) {
    int large_Q1 = 0, fail_comp_v = 0, fail_comp_v_and_Q1 = 0;
    for (int n = 5; n <= 10; ++n) {
        int half = n / 2;
        for (int trial = 0; trial < 4000; ++trial) {
            int mode = trial % 2;
            double p = 0.15 + 0.65 * ((trial / 2) % 5) / 4.0;
            Digraph D(n);
            Mask A1 = 0, A2 = 0;
            uniform_real_distribution<double> U(0.0, 1.0);
            if (mode == 0) {
                int n1 = 1 + (rng() % (n - 1));
                for (int i = 0; i < n1; ++i) A1 |= (1ULL << i);
                for (int i = n1; i < n; ++i) A2 |= (1ULL << i);
                for (int i = 0; i < n1; ++i)
                    for (int j = i + 1; j < n1; ++j)
                        if (U(rng) < p) D.add_arc(i, j);
                for (int i = n1; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (U(rng) < p) D.add_arc(i, j);
                for (int i = 0; i < n1; ++i)
                    for (int j = n1; j < n; ++j) {
                        if (U(rng) < p) D.add_arc(i, j);
                        if (U(rng) < p) D.add_arc(j, i);
                    }
                for (int i = 0; i < n; ++i) if (D.in[i] == 0) {
                    if (i < n1) D.add_arc(n1 + rng() % (n - n1), i);
                    else D.add_arc(rng() % n1, i);
                }
            } else {
                vector<int> col(n);
                for (int i = 0; i < n; ++i) col[i] = rng() % 4;
                for (int i = 0; i < n; ++i) {
                    if (col[i] < 2) A1 |= (1ULL << i);
                    else A2 |= (1ULL << i);
                }
                if (A1 == 0 || A2 == 0) continue;
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j)
                        if (col[i] != col[j] && U(rng) < p) D.add_arc(i, j);
                for (int i = 0; i < n; ++i) if (D.in[i] == 0) {
                    vector<int> cands;
                    for (int j = 0; j < n; ++j) if (col[j] != col[i]) cands.push_back(j);
                    D.add_arc(cands[rng() % cands.size()], i);
                }
            }
            if (!D.source_free()) continue;
            int v = rng() % n;
            if (!((A1 >> v) & 1ULL)) swap(A1, A2);

            Mask K1 = get_out_kernel(D, A1);
            Mask K2 = get_out_kernel(D, A2 & ~D.out_closed(K1));
            Mask Q1 = (K1 & ~D.out_closed(K2)) | K2;
            if (__builtin_popcountll(Q1) <= half) continue;
            large_Q1++;
            Mask comp_v = (((1ULL << n) - 1) & ~Q1) | (1ULL << v);
            bool in_cv = false;
            for (Mask sub = comp_v; sub > 0; sub = (sub - 1) & comp_v) {
                if (__builtin_popcountll(sub) <= half && D.is_t01_qk(sub, v)) { in_cv = true; break; }
            }
            if (!in_cv) {
                fail_comp_v++;
                if (fail_comp_v <= 2) {
                    cout << "\n[2-KP fail comp_v example] n=" << n << " v=" << v
                         << " |Q1|=" << __builtin_popcountll(Q1)
                         << " v_in_Q1=" << ((Q1 >> v) & 1ULL)
                         << " v_in_N+Q1=" << ((D.out_closed(Q1) >> v) & 1ULL) << "\n";
                    // Print all T01-SQKs of D
                    int cnt = 0;
                    for (Mask sub = 1; sub < (1ULL << n); ++sub) {
                        if (__builtin_popcountll(sub) <= half && D.is_t01_qk(sub, v)) {
                            if (cnt < 3) {
                                cout << "  T01-SQK: {";
                                for (int i = 0; i < n; ++i) if ((sub >> i) & 1ULL) cout << i << ",";
                                cout << "} inter Q1=" << __builtin_popcountll(sub & Q1) << "\n";
                            }
                            cnt++;
                        }
                    }
                    cout << "  total T01-SQKs: " << cnt << "\n";
                }
            }
        }
    }
    cout << "\n=== 2-KP large_Q1 comp_v summary ===\n";
    cout << "large_Q1: " << large_Q1 << " | fail_comp_v: " << fail_comp_v << "\n";
}

int main() {
    mt19937_64 rng(2026);
    test_cograph_v_to_S(rng);
    test_2kp_8cases(rng);
    return 0;
}
