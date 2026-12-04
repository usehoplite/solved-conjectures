#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>

using namespace std;

static bool is_valid_d3_alpha2(int n, const vector<uint32_t>& out) {
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> M(n, 0);
    for (int i = 0; i < n; ++i) {
        uint32_t adj = (1u << i) | out[i];
        for (int j = 0; j < n; ++j) if ((out[j] >> i) & 1u) adj |= (1u << j);
        M[i] = full ^ adj;
        if (__builtin_popcount(M[i]) > 3) return false;
    }
    for (int i = 0; i < n; ++i) {
        uint32_t mi = M[i];
        while (mi) {
            int j = __builtin_ctz(mi);
            mi &= mi - 1;
            if (j <= i) continue;
            if (M[i] & M[j]) return false;
        }
    }
    return true;
}

// Construct a planted multi-T Delta(D_bar)<=3 graph with t vertices in T!
// Variant A: t vertices u_0..u_{t-1}, each has its own C3 M_k = {m_{k,0}, m_{k,1}, m_{k,2}} (disjoint),
// and shared X of size xsize (xsize <= 3), where for each u_k:
//   M(u_k) = M_k (deg 3 in D_bar),
//   b in B(u_k) beats u_k, has M_k cap N^-[b] = {single vertex}, and is non-adjacent to X (deg <= 3 in D_bar!).
//Wait: if b in B(u_k) is non-adjacent to X (size 3), then b has deg 3 in D_bar!
//Variant B: Can B(u_k) be INSIDE T?!
// Try t = 4..7 where u_0..u_{t-1} have M(u_k) = M_k (3 vertices each, disjoint -> 4t vertices),
// and u_j beats u_k for 3 values of j (the blockers of u_k!).
static void test_planted_B_in_T() {
    cout << "=== Testing planted B(u) <= T constructions ===" << endl;
    // Try t = 4, 5, 6, 7: vertices 0..t-1 are T, vertices t..4t-1 are M_0..M_{t-1} (each a C3).
    // Wait: for n <= 24, t <= 6 (4*6 = 24)!
    // Even smaller: can M_k be SHARED (K_{3,3} non-edges)?!
    // If U_1 (size 3) has M = M_1 (size 3) and U_2 (size 3) has M = M_2 (size 3),
    // total vertices = 12!
    // Let U_1 = {0,1,2} (C3), M_1 = {3,4,5} (C3), U_2 = {6,7,8} (C3), M_2 = {9,10,11} (C3).
    // Non-edges: U_1 x M_1 and U_2 x M_2 (every vertex has deg 3 in D_bar!).
    // Now we want U_2 to be B(u) for EVERY u in U_1, AND U_1 to be B(v) for EVERY v in U_2?!
    // Wait: if U_2 beats U_1, then U_1 cannot beat U_2 (unless digons, which ruins B(u) since b in B(u) => u not-> b!).
    // So use 3 groups of 3: U_0, U_1, U_2 (9 vertices in T!) with M_0, M_1, M_2 (9 vertices) -> n = 18!
    // U_0 -> U_1 -> U_2 -> U_0!
    // Wait: for u in U_0:
    //   N^+(u) contains {u' in U_0} union U_1.
    //   We want U_2 to be B(u): so NO vertex in N^+(u) beats U_2!
    //   WAIT: U_1 -> U_2! So U_1 beats U_2!! That means U_2 is in N^+(N^+(u))!! So U_2 is NOT in B(u)!!
    // WHOA!! DID YOU JUST SEE THAT?!
    // If b in B(u) and v in N^+(u), then v CANNOT beat b!
    // Let's test if a 4-cycle of groups U_0 -> U_1 -> U_2 -> U_3 -> U_0 works? No, U_0 -> U_1 -> U_2 -> U_3,
    // then U_3 beats U_0, and U_1 beats U_2 (not U_3), so U_3 IS in B(U_0) as long as U_1 does NOT beat U_3 (i.e. U_3 -> U_1)!
    // Let's build 4 groups of 3 (U_0..U_3) + 4 M-groups? That's 24 vertices!
    // WAIT: We can make U_k of size 1, 2, or 3! Wait: we need 3 blockers for each u in U_0!
    // If U_0, U_1, U_2, U_3 are each size 3, and M_0, M_1, M_2, M_3 are each size 3 -> n = 24!
    // Even smaller: what if M_k IS U_{k+2}?!
    // WAIT A SECOND!!
    // 4 groups of 3: A_0={0,1,2}, A_1={3,4,5}, A_2={6,7,8}, A_3={9,10,11} (n = 12!!)!
    // Non-edges: A_0 x A_2 and A_1 x A_3 (each vertex has deg 3 in D_bar, triangle-free!!)!
    // Inside each A_k: oriented C3 (0->1->2->0)!
    // Between adjacent groups: A_0 -> A_1 -> A_2 -> A_3 -> A_0?
    // Check A_0: M(A_0) = A_2. N^+(a) for a in A_0 has 1 vertex in A_0 and all of A_1.
    // For b in A_3: b -> A_0, and A_1 is NON-ADJACENT to A_3!! So NO vertex in A_1 beats A_3!
    // And in A_0: b -> A_0, so NO vertex in A_0 beats b!
    // THEREFORE A_3 <= B(a) for ALL a in A_0!!
    // And between A_2 (= M(a)) and A_3 (= B(a)): set m_{i-1} -> b_i and b_i -> m_i, m_{i+1}!
    // WAIT A SECOND!! THAT'S ONLY 12 VERTICES, AND WHAT IS S_ok(D) FOR THAT 12-VERTEX GRAPH?!
    // BY 4-FOLD SYMMETRY: ALL 12 VERTICES MIGHT BE IN T (S_ok = EMPTY)!!
    // WAIT: Check if A_2 -> A_3 has m_{i-1} -> b_i and b_i -> m_i, m_{i+1}: then for b_i in A_3,
    // b_i beats A_0 AND two vertices of A_2, so A_2 is NOT in B(b_i)!
    // Let's test ALL orientations on 12 vertices!
    int n = 12;
    vector<uint32_t> out(n, 0);
    // Groups A0={0,1,2}, A1={3,4,5}, A2={6,7,8}, A3={9,10,11}
    // Non-edges: A0-A2, A1-A3.
    // Inside each Ak: C3
    for (int g = 0; g < 4; ++g) {
        int b = 3 * g;
        out[b+0] |= (1u << (b+1));
        out[b+1] |= (1u << (b+2));
        out[b+2] |= (1u << (b+0));
    }
    // A0 -> A1 (all), A3 -> A0 (all), A1 -> A2 (all), A2 <-> A3?
    // Wait: for A0 to be in T: A3 -> A0, A0 -> A1, and between A2 and A3: m_{i-1} -> b_i, b_i -> m_i, m_{i+1}.
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) {
            out[0+i] |= (1u << (3+j)); // A0 -> A1
            out[9+i] |= (1u << (0+j)); // A3 -> A0
            out[3+i] |= (1u << (6+j)); // A1 -> A2
        }
    // Between A2={6,7,8} and A3={9,10,11}:
    for (int i = 0; i < 3; ++i) {
        int m_prev = 6 + (i + 2) % 3;
        int m_cur = 6 + i;
        int m_nxt = 6 + (i + 1) % 3;
        int bi = 9 + i;
        out[m_prev] |= (1u << bi);
        out[bi] |= (1u << m_cur) | (1u << m_nxt);
    }
    auto info = analyze_alpha2(n, out);
    auto vlp = solve_vsok_lp(n, out, info);
    cout << "4-group n=12: valid_d3=" << is_valid_d3_alpha2(n, out)
         << " bcov=" << info.num_bcov << " |T|=" << info.num_T
         << " vsok_lp=" << fixed << setprecision(6) << vlp.val << endl;
    cout << "  T vertices:";
    for (int i = 0; i < n; ++i) if (!info.is_sok[i]) cout << " " << i;
    cout << endl;

    // Now test ALL-T (5 groups of 3 = 15 vertices? Wait: C_5[K_3] complement? No, non-edges = C_5?
    // Wait: in 12 vertices, if we want BOTH A0 and A1 in T:
    // For A0 in T: A3 -> A0, A0 -> A1, A2-A3 has 1-arc-per-b.
    // For A1 in T: M(A1) = A3, need B(A1) in A0! Wait: A0 -> A1 already!
    // What is N^+(A1)? A1 has 1 vertex in A1, plus A2!
    // Between A2 and A0: NON-ADJACENT! So NO vertex in A2 beats A0!
    // So A0 <= B(A1) AUTOMATICALLY!!
    // And for A1 to be in T, we just need A3 -> A0 to be 1-arc-per-a0 (instead of all A3 -> A0)!!
    // Wait: if A3 -> A0 has only 1 arc per a0, then A3 does NOT all beat A0, so A3 is NOT all in B(A0)!
    // Let's run SA on n=9..18 specifically optimizing: FIRST num_bcov == 0, SECOND maximize |T|, THIRD minimize vsok_lp!
}

int main() {
    test_planted_B_in_T();

    mt19937 rng(777);
    double global_min_lp = 1.0;
    int global_max_T = 0;
    int count_Tge2 = 0, count_B_in_T = 0, count_T_nonedge = 0;
    int best_n = 0;
    vector<uint32_t> best_out;
    vector<double> best_w;

    // Phase 1: Aggressive SA specifically targeting high |T| and low V x S_ok LP on Delta(D_bar) <= 3!
    // Start from the 12-vertex 4-group graph and variations for n = 9..16!
    for (int n : {9, 10, 11, 12, 13, 14, 15, 16}) {
        int restarts = (n <= 13) ? 80 : 40;
        for (int rep = 0; rep < restarts; ++rep) {
            vector<uint32_t> out(n, 0);
            vector<uint32_t> nonedge(n, 0);
            int mode = rep % 4;
            if (mode == 0 && n >= 12) {
                // 4-group seed: A0-A2 and A1-A3 non-edges
                for (int i = 0; i < 3; ++i)
                    for (int j = 0; j < 3; ++j) {
                        nonedge[i] |= (1u << (6+j)); nonedge[6+j] |= (1u << i);
                        nonedge[3+i] |= (1u << (9+j)); nonedge[9+j] |= (1u << (3+i));
                    }
            } else if (mode == 1 && n >= 10) {
                // Plant K_{3,3} on {0,1,2}-{3,4,5} AND K_{1,3} or K_{2,3} on rest
                for (int i = 0; i < 3; ++i)
                    for (int j = 3; j < 6; ++j) {
                        nonedge[i] |= (1u << j); nonedge[j] |= (1u << i);
                    }
                if (n >= 12) {
                    for (int i = 6; i < 9; ++i)
                        for (int j = 9; j < 12; ++j) {
                            nonedge[i] |= (1u << j); nonedge[j] |= (1u << i);
                        }
                }
            } else if (mode == 2 && n >= 9) {
                // Plant K_{3,3} on {0,1,2}-{3,4,5}, leave {6..n-1} as blockers/extra
                for (int i = 0; i < 3; ++i)
                    for (int j = 3; j < 6; ++j) {
                        nonedge[i] |= (1u << j); nonedge[j] |= (1u << i);
                    }
            } else {
                // Plant multiple K_{1,3} stars
                int stars = min(n / 4, 4);
                for (int s = 0; s < stars; ++s) {
                    int u = 4 * s;
                    for (int k = 1; k <= 3; ++k) {
                        nonedge[u] |= (1u << (u+k)); nonedge[u+k] |= (1u << u);
                    }
                }
            }

            // Orient non-nonedges
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    if ((nonedge[i] >> j) & 1u) continue;
                    int r = rng() % 10;
                    if (r < 4) out[i] |= (1u << j);
                    else if (r < 8) out[j] |= (1u << i);
                    else { out[i] |= (1u << j); out[j] |= (1u << i); }
                }
            // If mode == 0 and n >= 12, seed the exact 4-group orientation on 0..11!
            if (mode == 0 && n >= 12) {
                for (int i = 0; i < 12; ++i) out[i] &= ~((1u << 12) - 1u);
                for (int g = 0; g < 4; ++g) {
                    int b = 3 * g;
                    out[b+0] |= (1u << (b+1));
                    out[b+1] |= (1u << (b+2));
                    out[b+2] |= (1u << (b+0));
                }
                for (int i = 0; i < 3; ++i)
                    for (int j = 0; j < 3; ++j) {
                        out[0+i] |= (1u << (3+j));
                        out[9+i] |= (1u << (0+j));
                        out[3+i] |= (1u << (6+j));
                    }
                for (int i = 0; i < 3; ++i) {
                    int m_prev = 6 + (i + 2) % 3;
                    int m_cur = 6 + i;
                    int m_nxt = 6 + (i + 1) % 3;
                    int bi = 9 + i;
                    out[m_prev] |= (1u << bi);
                    out[bi] |= (1u << m_cur) | (1u << m_nxt);
                }
            }

            // Score function: strongly reward |T| >= 2, then minimize lp!
            auto eval = [&](const vector<uint32_t>& g, Alpha2Info& info, double& lpval) -> double {
                info = analyze_alpha2(n, g);
                if (info.num_bcov > 0) {
                    lpval = 1.0;
                    return 3.0 + 0.3 * info.num_bcov - 0.1 * info.num_T;
                }
                auto lp = solve_vsok_lp(n, g, info);
                lpval = lp.val;
                if (info.num_T >= 2) {
                    count_Tge2++;
                    if (info.num_T > global_max_T) {
                        global_max_T = info.num_T;
                        cout << "[NEW MAX |T|] n=" << n << " |T|=" << info.num_T
                             << " lp=" << fixed << setprecision(6) << lpval << endl;
                    }
                    uint32_t Tmask = 0;
                    for (int u = 0; u < n; ++u) if (!info.is_sok[u]) Tmask |= (1u << u);
                    for (int u = 0; u < n; ++u) if (!info.is_sok[u]) {
                        if ((info.B[u] & Tmask) == info.B[u] && info.B[u] != 0) count_B_in_T++;
                        if (info.M[u] & Tmask) count_T_nonedge++;
                    }
                }
                if (lpval < global_min_lp) {
                    global_min_lp = lpval;
                    best_n = n; best_out = g; best_w = lp.w;
                    cout << "[NEW MIN LP] n=" << n << " |T|=" << info.num_T
                         << " lp=" << fixed << setprecision(6) << lpval << endl;
                }
                // Strongly encourage |T| >= 2 when rep is odd, or purely minimize lp when rep is even
                double bonus = (rep % 2 == 1) ? (0.04 * min(info.num_T, 6)) : (0.01 * min(info.num_T, 6));
                return lpval - bonus;
            };

            Alpha2Info ci; double clp = 1.0;
            double cs = eval(out, ci, clp);
            int steps = (n <= 13) ? 800 : 400;
            for (int st = 0; st < steps; ++st) {
                int i = rng() % n, j = rng() % n;
                if (i == j) continue;
                if (i > j) swap(i, j);
                uint32_t oi = out[i], oj = out[j];
                int cur_state = (((out[i] >> j) & 1u) << 1) | ((out[j] >> i) & 1u);
                int ns = rng() % 4;
                if (ns == cur_state) continue;
                out[i] = (out[i] & ~(1u << j)) | (((ns >> 1) & 1u) << j);
                out[j] = (out[j] & ~(1u << i)) | ((ns & 1u) << i);
                if (ns == 0 && !is_valid_d3_alpha2(n, out)) {
                    out[i] = oi; out[j] = oj; continue;
                }
                Alpha2Info ni; double nlp = 1.0;
                double ns_val = eval(out, ni, nlp);
                double temp = 0.06 * pow(0.03, (double)st / steps);
                if (ns_val <= cs || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cs - ns_val) / temp)) {
                    cs = ns_val; ci = ni; clp = nlp;
                } else {
                    out[i] = oi; out[j] = oj;
                }
            }
        }
    }
    cout << "=== Multi-T Delta(D_bar)<=3 Summary ===" << endl;
    cout << "global_max_T=" << global_max_T << " count_Tge2=" << count_Tge2
         << " count_B_in_T=" << count_B_in_T << " count_T_nonedge=" << count_T_nonedge << endl;
    cout << "global_min_lp=" << fixed << setprecision(8) << global_min_lp << endl;
    if (!best_out.empty()) {
        cout << "Best graph n=" << best_n << ":" << endl;
        auto info = analyze_alpha2(best_n, best_out);
        cout << "  T vertices:";
        for (int i = 0; i < best_n; ++i) if (!info.is_sok[i]) cout << " " << i;
        cout << endl;
        for (int i = 0; i < best_n; ++i) {
            cout << "  " << i << " ->";
            for (int j = 0; j < best_n; ++j) if ((best_out[i] >> j) & 1u) cout << " " << j;
            cout << "  (w=" << setprecision(5) << (i < (int)best_w.size() ? best_w[i] : 0.0) << ")" << endl;
        }
    }
    return 0;
}
