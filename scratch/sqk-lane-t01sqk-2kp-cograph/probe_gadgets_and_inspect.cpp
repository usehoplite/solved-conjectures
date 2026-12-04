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
    Mask reach2(Mask S) const {
        return out_closed(out_closed(S));
    }
    bool is_qk(Mask S) const {
        Mask all = (1ULL << n) - 1;
        return is_indep(S) && reach2(S) == all;
    }
    bool is_t01_qk(Mask S, int v) const {
        return is_qk(S) && ((out_closed(S) >> v) & 1ULL);
    }
};

// Part 1: Search 2-vertex gadgets H** = H U {z1, z2} for T01-SQK+1!
// A gadget specification chooses:
// - arcs between z1 and z2: 4 choices (none, z1->z2, z2->z1, z1<->z2) -> by symmetry 3 choices (none, z1->z2, z1<->z2)
// - for each of z1, z2 and each of the 4 sets {v}, N+(v)\N-(v), N-(v)\N+(v), N+(v)&N-(v), W:
//   actually let's parameterize by (to_v, from_v, to_N+, from_N+, to_N-, from_N-, to_W, from_W) for z1 and z2!
// Wait: to avoid huge search, first check the 1-vertex gadget (z1 only) for ALL 2^8 = 256 patterns,
// and for 2-vertex gadgets test the most structured patterns (e.g. z1->z2 or z1<->z2, with z2 only touching {v, z1, N+, N-} and z1 touching {v, z2, N+, N-}).
// What does "gadget succeeds" mean for a given (H, v)?
// For EVERY SQK Q** of H** (size <= floor((m+k)/2)):
//   Either Q0 = Q** & V(H) is ALREADY a T01-QK of H,
//   OR (Q0 \ N+(v)) U {v} is a T01-QK of H (note size <= |Q0|+1; if Q** hit {z1,z2} then |Q0|+1 <= |Q**|!),
//   OR Q0 U {v} is a T01-QK of H (if Q0 & (N+(v) U N-(v)) == 0).
// Wait: even more generally, check if Q** ALWAYS yields a T01-QK of H by a local rule (Q0, or Q0 U {v}, or (Q0 \ N+(v)) U {v}) of size <= floor(m/2) + 1!
void search_gadgets() {
    // Build a diverse test suite of 120 small source-free digraphs (m=5..8, oriented & digon, including Type-2-heavy ones)
    mt19937_64 rng(777);
    vector<pair<Digraph, int>> suite;
    for (int m = 5; m <= 8; ++m) {
        for (int t = 0; t < 30; ++t) {
            Digraph D(m);
            double p = 0.25 + 0.5 * (t % 3) / 2.0;
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < m; ++i)
                for (int j = 0; j < m; ++j)
                    if (i != j && U(rng) < p) D.add_arc(i, j);
            for (int i = 0; i < m; ++i) if (D.in[i] == 0) D.add_arc((i + 1) % m, i);
            suite.push_back({D, 0});
        }
    }

    auto eval_1v_gadget = [&](int mask) -> bool {
        // 8 bits:
        // 0: v->z, 1: z->v
        // 2: N+(v)->z, 3: z->N+(v)
        // 4: N-(v)->z, 5: z->N-(v)
        // 6: W->z, 7: z->W
        for (auto& [H, v] : suite) {
            int m = H.n;
            Digraph G(m + 1);
            for (int i = 0; i < m; ++i) {
                G.out[i] = H.out[i];
                G.in[i] = H.in[i];
            }
            int z = m;
            Mask Np = H.out[v], Nm = H.in[v];
            Mask allH = (1ULL << m) - 1;
            Mask W = allH & ~((1ULL << v) | Np | Nm);
            if (mask & 1) G.add_arc(v, z);
            if (mask & 2) G.add_arc(z, v);
            for (int u = 0; u < m; ++u) {
                if (u == v) continue;
                bool inP = (Np >> u) & 1ULL;
                bool inM = (Nm >> u) & 1ULL;
                bool inW = (W >> u) & 1ULL;
                if (inP && (mask & 4)) G.add_arc(u, z);
                if (inP && (mask & 8)) G.add_arc(z, u);
                if (inM && (mask & 16)) G.add_arc(u, z);
                if (inM && (mask & 32)) G.add_arc(z, u);
                if (inW && (mask & 64)) G.add_arc(u, z);
                if (inW && (mask & 128)) G.add_arc(z, u);
            }
            if (!G.source_free()) return false;
            int limG = (m + 1) / 2;
            int limH = m / 2 + 1;
            // Check ALL SQKs Q* of G of size <= limG!
            // Does EVERY Q* yield a T01-QK of H of size <= limH via Q0, Q0 U {v}, or (Q0 \ N+(v)) U {v}?
            int total_masks = 1 << (m + 1);
            for (int s = 1; s < total_masks; ++s) {
                if (__builtin_popcount(s) > limG) continue;
                if (!G.is_qk(s)) continue;
                Mask Q0 = s & allH;
                bool ok = false;
                if (Q0 && __builtin_popcountll(Q0) <= limH && H.is_t01_qk(Q0, v)) ok = true;
                if (!ok) {
                    Mask Q1 = Q0 | (1ULL << v);
                    if (__builtin_popcountll(Q1) <= limH && H.is_t01_qk(Q1, v)) ok = true;
                }
                if (!ok) {
                    Mask Q2 = (Q0 & ~Np) | (1ULL << v);
                    if (__builtin_popcountll(Q2) <= limH && H.is_t01_qk(Q2, v)) ok = true;
                }
                if (!ok) return false;
            }
        }
        return true;
    };

    int pass1 = 0;
    for (int mask = 0; mask < 256; ++mask) {
        if (eval_1v_gadget(mask)) {
            pass1++;
            cout << "1-vertex gadget PASSES all 120 graphs! mask=" << mask << "\n";
        }
    }
    cout << "1-vertex gadgets passing all 120 graphs: " << pass1 << " / 256\n";

    // Also test 2-vertex gadgets with z1, z2 where arcs only involve {v, N+, N-, z1, z2} (no W arcs, or W->z)
    // Wait: let's test structured 2-vertex gadgets:
    // z1 pattern (6 bits: v->z1, z1->v, N+->z1, z1->N+, N-->z1, z1->N-)
    // z2 pattern (6 bits: same)
    // z1-z2 relation: z1->z2 (1), z1<->z2 (2), none (0)
    // Only test on first 30 graphs of m=5,6 first for speed!
    vector<pair<Digraph, int>> small_suite(suite.begin(), suite.begin() + 30);
    int pass2 = 0;
    for (int rel = 0; rel < 3; ++rel) {
        for (int m1 = 0; m1 < 64; ++m1) {
            // Require z1 to have at least one in-neighbor (either v->z1, N+->z1, N-->z1, or z2->z1)
            if ((m1 & (1 | 4 | 16)) == 0 && rel != 2) continue;
            for (int m2 = 0; m2 < 64; ++m2) {
                if (rel != 1 && m2 < m1) continue; // symmetry
                if ((m2 & (1 | 4 | 16)) == 0 && rel == 0) continue;
                bool all_ok = true;
                for (auto& [H, v] : small_suite) {
                    int m = H.n;
                    Digraph G(m + 2);
                    for (int i = 0; i < m; ++i) { G.out[i] = H.out[i]; G.in[i] = H.in[i]; }
                    int z1 = m, z2 = m + 1;
                    if (rel == 1) G.add_arc(z1, z2);
                    else if (rel == 2) { G.add_arc(z1, z2); G.add_arc(z2, z1); }
                    Mask Np = H.out[v], Nm = H.in[v];
                    Mask allH = (1ULL << m) - 1;
                    auto apply = [&](int z, int pat) {
                        if (pat & 1) G.add_arc(v, z);
                        if (pat & 2) G.add_arc(z, v);
                        for (int u = 0; u < m; ++u) {
                            if (u == v) continue;
                            if (((Np >> u) & 1ULL) && (pat & 4)) G.add_arc(u, z);
                            if (((Np >> u) & 1ULL) && (pat & 8)) G.add_arc(z, u);
                            if (((Nm >> u) & 1ULL) && (pat & 16)) G.add_arc(u, z);
                            if (((Nm >> u) & 1ULL) && (pat & 32)) G.add_arc(z, u);
                        }
                    };
                    apply(z1, m1);
                    apply(z2, m2);
                    if (!G.source_free()) { all_ok = false; break; }
                    int limG = (m + 2) / 2;
                    int limH = m / 2 + 1;
                    int total_masks = 1 << (m + 2);
                    for (int s = 1; s < total_masks; ++s) {
                        if (__builtin_popcount(s) > limG) continue;
                        if (!G.is_qk(s)) continue;
                        Mask Q0 = s & allH;
                        bool ok = false;
                        if (Q0 && __builtin_popcountll(Q0) <= limH && H.is_t01_qk(Q0, v)) ok = true;
                        if (!ok) {
                            Mask Q1 = Q0 | (1ULL << v);
                            if (__builtin_popcountll(Q1) <= limH && H.is_t01_qk(Q1, v)) ok = true;
                        }
                        if (!ok) {
                            Mask Q2 = (Q0 & ~Np) | (1ULL << v);
                            if (__builtin_popcountll(Q2) <= limH && H.is_t01_qk(Q2, v)) ok = true;
                        }
                        if (!ok) { all_ok = false; break; }
                    }
                    if (!all_ok) break;
                }
                if (all_ok) {
                    pass2++;
                    if (pass2 <= 10) {
                        cout << "2-vertex gadget PASSES all 30 small graphs! rel=" << rel
                             << " m1=" << m1 << " m2=" << m2 << "\n";
                    }
                }
            }
        }
    }
    cout << "2-vertex gadgets passing all 30 small graphs: " << pass2 << "\n";
}

// Part 2: Stress test Cograph Join "R != empty => S has T01-QK of H hitting R"
void stress_test_join_R() {
    mt19937_64 rng(999);
    int cases_R = 0, fail_S_t01 = 0, fail_S_hitR = 0;
    // Notice: our Join-Residual Lemma didn't even assume L or S are cographs!
    // Let's test ARBITRARY complete joins H = L join S with |S| <= 7, |L| <= 8!
    for (int trial = 0; trial < 30000; ++trial) {
        int szL = 3 + (rng() % 5);
        int szS = 2 + (rng() % 5);
        int m = szL + szS;
        Digraph D(m);
        uniform_real_distribution<double> U(0.0, 1.0);
        double p_in = 0.25 + 0.5 * (trial % 3) / 2.0;
        double p_LtoS = 0.2 + 0.6 * ((trial / 3) % 3) / 2.0;
        double pd = (trial % 2 == 0) ? 0.0 : 0.2;
        for (int i = 0; i < szL; ++i)
            for (int j = 0; j < szL; ++j)
                if (i != j && U(rng) < p_in) D.add_arc(i, j);
        for (int i = szL; i < m; ++i)
            for (int j = szL; j < m; ++j)
                if (i != j && U(rng) < p_in) D.add_arc(i, j);
        for (int i = 0; i < szL; ++i)
            for (int j = szL; j < m; ++j) {
                double x = U(rng);
                if (x < pd) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (x < pd + (1.0 - pd) * p_LtoS) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        if (!D.source_free()) continue;
        Mask L = (1ULL << szL) - 1;
        Mask S = ((1ULL << m) - 1) ^ L;
        int v = 0; // in L
        // Build a T01-QK of D[L]
        function<Mask(Mask, int)> get_t01 = [&](Mask sub, int tv) -> Mask {
            Mask nv = ((1ULL << tv) | D.out[tv]) & sub;
            Mask R = sub & ~nv;
            if (R == 0) return (1ULL << tv);
            int r0 = __builtin_ctzll(R);
            Mask QR = get_t01(R, r0);
            if (D.in[tv] & QR) return QR;
            return QR | (1ULL << tv);
        };
        Mask QL = get_t01(L, v);
        Mask R = S & ~D.reach2(QL);
        if (R == 0) continue;
        cases_R++;
        bool anyS = false, hitR = false;
        for (Mask sub = S; sub > 0; sub = (sub - 1) & S) {
            if (D.is_t01_qk(sub, v)) {
                anyS = true;
                if (sub & R) { hitR = true; break; }
            }
        }
        if (!anyS) fail_S_t01++;
        if (!hitR) fail_S_hitR++;
    }
    cout << "\n=== Arbitrary Join H = L join S Stress Test (R != empty) ===\n";
    cout << "cases_R: " << cases_R << " | fail_S_t01: " << fail_S_t01
         << " | fail_S_hitR: " << fail_S_hitR << "\n";
}

int main() {
    search_gadgets();
    stress_test_join_R();
    return 0;
}
