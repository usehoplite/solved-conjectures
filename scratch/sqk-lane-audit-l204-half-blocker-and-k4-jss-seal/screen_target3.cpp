#include <bits/stdc++.h>
using namespace std;

static inline int popc(uint32_t x) { return __builtin_popcount(x); }

bool is_sc(int n, const uint32_t* out) {
    uint32_t full = (1u << n) - 1u;
    for (int s = 0; s < n; ++s) {
        uint32_t vis = 1u << s, q = 1u << s;
        while (q) {
            int u = __builtin_ctz(q);
            q ^= (1u << u);
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != full) return false;
    }
    return true;
}

void build_in(int n, const uint32_t* out, uint32_t* in) {
    for (int i = 0; i < n; ++i) in[i] = 0;
    for (int u = 0; u < n; ++u) {
        uint32_t m = out[u];
        while (m) {
            int v = __builtin_ctz(m);
            in[v] |= (1u << u);
            m ^= (1u << v);
        }
    }
}

// Check if H = D - k is source-free
bool is_sf_minus(int n, const uint32_t* in, uint32_t del_mask) {
    for (int v = 0; v < n; ++v) {
        if ((del_mask >> v) & 1u) continue;
        if ((in[v] & ~del_mask) == 0) return false;
    }
    return true;
}

// Check Thm 3.1 (Half-Blocker) for single vertex k (oriented or general)
bool check_thm31_single(int n, const uint32_t* out, const uint32_t* in) {
    for (int k = 0; k < n; ++k) {
        uint32_t km = 1u << k;
        if (!is_sf_minus(n, in, km)) continue;
        uint32_t Ak = in[k];
        uint32_t Bk = out[k] & ~Ak;
        if (Bk == 0) return true; // digon/sink lift
        // Check B_k subseteq N^-_H(A_k)
        uint32_t n_minus_Ak = 0;
        for (uint32_t m = Ak; m; m &= m - 1) {
            int a = __builtin_ctz(m);
            n_minus_Ak |= (in[a] & ~km);
        }
        if (Bk & ~n_minus_Ak) continue;
        if (popc(Bk) == 1) return true; // |B_k|=1 unconditionally has beta_k <= Pr[b in Q] <= 1/2
        // Check if exists c_k in H with U_k = N^-_H[c_k] \ A_k disjoint from and complete to B_k
        for (int c = 0; c < n; ++c) {
            if (c == k) continue;
            uint32_t Uk = ((in[c] & ~km) | (1u << c)) & ~Ak;
            if (Uk & Bk) continue;
            bool ok = true;
            for (uint32_t mb = Bk; mb; mb &= mb - 1) {
                int b = __builtin_ctz(mb);
                uint32_t adj_b = (out[b] | in[b]) & ~km;
                if (Uk & ~adj_b) { ok = false; break; }
            }
            if (ok) return true;
        }
    }
    return false;
}

// Check Thm 3.1+ (Relaxed 2-reach Half-Blocker): b in B_k either in N^-_H(A_k) OR exists a in A_k with N^{--}_H(a)\N^-_H[a] subseteq N_H[b] and b not in N^{--}_H(a)
bool check_thm31_plus(int n, const uint32_t* out, const uint32_t* in) {
    for (int k = 0; k < n; ++k) {
        uint32_t km = 1u << k;
        if (!is_sf_minus(n, in, km)) continue;
        uint32_t Ak = in[k];
        uint32_t Bk = out[k] & ~Ak;
        if (Bk == 0) return true;
        uint32_t n_minus_Ak = 0;
        for (uint32_t m = Ak; m; m &= m - 1) {
            int a = __builtin_ctz(m);
            n_minus_Ak |= (in[a] & ~km);
        }
        // Check relaxed 2-reach for every b in Bk
        bool reach_ok = true;
        for (uint32_t mb = Bk; mb; mb &= mb - 1) {
            int b = __builtin_ctz(mb);
            if ((n_minus_Ak >> b) & 1u) continue;
            // Try to find a in Ak with N^{--}_H(a) \ N^-_H[a] subseteq N_H[b] and b not in N^{--}_H(a)
            bool b_ok = false;
            uint32_t adj_b = ((out[b] | in[b]) & ~km) | (1u << b);
            for (uint32_t ma = Ak; ma; ma &= ma - 1) {
                int a = __builtin_ctz(ma);
                uint32_t nm_a = (in[a] & ~km) | (1u << a);
                uint32_t nmm_a = 0;
                for (uint32_t my = in[a] & ~km; my; my &= my - 1) {
                    int y = __builtin_ctz(my);
                    nmm_a |= (in[y] & ~km);
                }
                if ((nmm_a >> b) & 1u) continue;
                uint32_t diff = nmm_a & ~nm_a;
                if ((diff & ~adj_b) == 0) { b_ok = true; break; }
            }
            if (!b_ok) { reach_ok = false; break; }
        }
        if (!reach_ok) continue;
        if (popc(Bk) == 1) return true; // |B_k|=1 unconditionally has beta_k <= Pr[b in Q] <= 1/2
        // Same half-blocker check
        for (int c = 0; c < n; ++c) {
            if (c == k) continue;
            uint32_t Uk = ((in[c] & ~km) | (1u << c)) & ~Ak;
            if (Uk & Bk) continue;
            bool ok = true;
            for (uint32_t mb = Bk; mb; mb &= mb - 1) {
                int b = __builtin_ctz(mb);
                uint32_t adj_b = (out[b] | in[b]) & ~km;
                if (Uk & ~adj_b) { ok = false; break; }
            }
            if (ok) return true;
        }
    }
    return false;
}

// Check Thm 3.2 (Serial-Star): exists k with |A_k|=1 (say a), S_k = {s : N^-(s)={k}}, N^+(k) subseteq {a} U S_k, N^+(s) subseteq {a}, H = D - ({k} U S_k) SF & non-empty
bool check_thm32(int n, const uint32_t* out, const uint32_t* in) {
    for (int k = 0; k < n; ++k) {
        if (popc(in[k]) != 1) continue;
        int a = __builtin_ctz(in[k]);
        uint32_t Sk = 0;
        for (int s = 0; s < n; ++s) {
            if (in[s] == (1u << k)) Sk |= (1u << s);
        }
        if (out[k] & ~((1u << a) | Sk)) continue;
        bool s_ok = true;
        for (uint32_t ms = Sk; ms; ms &= ms - 1) {
            int s = __builtin_ctz(ms);
            if (out[s] & ~(1u << a)) { s_ok = false; break; }
        }
        if (!s_ok) continue;
        uint32_t del = (1u << k) | Sk;
        if (popc(del) == n) continue;
        if (is_sf_minus(n, in, del)) return true;
    }
    return false;
}

// Check New Thm 3.3 (Half-Blocker Serial-Star Lift):
// Star T = {k} U S (S = {s : N^-(s) = {k}}, non-empty), H = D - T SF & non-empty,
// N^+(k) subseteq A_k U S, B_S = (U_{s in S} N^+(s)) \ A_k.
// Cond 1: |A_k| == 1 OR exists c in H with N^-_H[c] disjoint from & complete to A_k.
// Cond 2: exists d in A_k with W = N^-_H[d] \ A_k disjoint from & complete to B_S.
bool check_thm33(int n, const uint32_t* out, const uint32_t* in) {
    for (int k = 0; k < n; ++k) {
        uint32_t Sk = 0;
        for (int s = 0; s < n; ++s) {
            if (in[s] == (1u << k)) Sk |= (1u << s);
        }
        if (Sk == 0) continue;
        uint32_t del = (1u << k) | Sk;
        if (popc(del) == n) continue;
        if (!is_sf_minus(n, in, del)) continue;
        uint32_t Ak = in[k];
        if (Ak & del) continue; // Ak must be in H
        if (out[k] & ~(Ak | Sk)) continue;
        // Check Cond 1
        bool cond1 = (popc(Ak) == 1);
        if (!cond1) {
            for (int c = 0; c < n; ++c) {
                if ((del >> c) & 1u) continue;
                uint32_t nm_c = (in[c] & ~del) | (1u << c);
                if (nm_c & Ak) continue;
                bool ok = true;
                for (uint32_t ma = Ak; ma; ma &= ma - 1) {
                    int a = __builtin_ctz(ma);
                    uint32_t adj_a = (out[a] | in[a]) & ~del;
                    if (nm_c & ~adj_a) { ok = false; break; }
                }
                if (ok) { cond1 = true; break; }
            }
        }
        if (!cond1) continue;
        // Compute B_S = (U_{s in S} out[s]) \ (Ak U del)
        uint32_t BS = 0;
        bool s_ok = true;
        for (uint32_t ms = Sk; ms; ms &= ms - 1) {
            int s = __builtin_ctz(ms);
            if (out[s] & del) { s_ok = false; break; } // no arcs from s to k or another s'
            BS |= (out[s] & ~Ak);
        }
        if (!s_ok) continue;
        // Check Cond 2
        bool cond2 = false;
        for (uint32_t md = Ak; md; md &= md - 1) {
            int d = __builtin_ctz(md);
            uint32_t W = ((in[d] & ~del) | (1u << d)) & ~Ak;
            if (W & BS) continue;
            bool ok = true;
            for (uint32_t mb = BS; mb; mb &= mb - 1) {
                int b = __builtin_ctz(mb);
                uint32_t adj_b = (out[b] | in[b]) & ~del;
                if (W & ~adj_b) { ok = false; break; }
            }
            if (ok) { cond2 = true; break; }
        }
        if (cond2) return true;
    }
    return false;
}

// Check non-trivial module (size 2 .. n-1): for all x in V\M, x has identical out-arcs to M and identical in-arcs from M
bool has_nontrivial_module(int n, const uint32_t* out, const uint32_t* in) {
    // Check pairs {u, v} (size 2 modules) or general modules via simple closure from every pair {u, v}
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            uint32_t M = (1u << u) | (1u << v);
            bool changed = true;
            while (changed && popc(M) < n) {
                changed = false;
                for (int x = 0; x < n; ++x) {
                    if ((M >> x) & 1u) continue;
                    uint32_t ox = out[x] & M;
                    uint32_t ix = in[x] & M;
                    if ((ox != 0 && ox != M) || (ix != 0 && ix != M)) {
                        M |= (1u << x);
                        changed = true;
                    }
                }
            }
            if (popc(M) < n) return true;
        }
    }
    return false;
}

// Check Pair-5050 (Lane 196): two disjoint non-empty independent sets A1, A2 of size <= 2
// such that H1 = D - N^+[A1] and H2 = D - N^+[A2] are BOTH source-free (or empty),
// and N^+[A1] U N^+[A2] covers all vertices that are blocked in the other branch (specifically,
// for Pair-5050: every v in V has: if v in N^-(A1)\N^+[A1] then v in N^+[A2], and vice versa,
// AND every v in H1\H2 ... wait: in Gen-5050, H_i = D - (N^+[A_i] U N^-(A_i)) must be SF,
// and every vertex blocked by A_1 (in N^-(A_1)\N^+[A_1]) must be 1-covered by A_2 (in N^+[A_2])
// AND 2-reached by A_1 U H_1! Wait: in Gen-5050, we also need A_1 U Q_1 to 2-reach N^-(A_1)\N^+[A_1]!)
// Let's implement the exact Pair-5050 condition from Lane 196:
// A1, A2 disjoint independent sets (1 <= |A1|, |A2| <= 2):
// Let C_i = N^+[A_i], B_i = N^-(A_i) \ C_i (blocked by A_i), H_i = V \ (C_i U B_i).
// Conditions:
// 1. B_1 subseteq C_2 and B_2 subseteq C_1 (so blocked in branch 1 => 1-covered in branch 2, giving cov >= 1/2!)
// 2. B_1 subseteq N^{++}(A_1) and B_2 subseteq N^{++}(A_2) (so A_i U Q_i is ALWAYS a valid QK of D for any QK Q_i of H_i!)
// 3. H_1 and H_2 are source-free (or empty)!
bool check_pair5050(int n, const uint32_t* out, const uint32_t* in) {
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> cands;
    for (int u = 0; u < n; ++u) cands.push_back(1u << u);
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            if (!((out[u] >> v) & 1u) && !((out[v] >> u) & 1u))
                cands.push_back((1u << u) | (1u << v));

    struct Info { uint32_t A, C, B, H; };
    vector<Info> valid;
    for (uint32_t A : cands) {
        uint32_t C = A, Nm = 0;
        for (uint32_t m = A; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            C |= out[u];
            Nm |= in[u];
        }
        uint32_t B = Nm & ~C;
        // Check B subseteq N^{++}(A)
        uint32_t C2 = C;
        for (uint32_t m = C; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            C2 |= out[u];
        }
        if (B & ~C2) continue;
        uint32_t H = full & ~(C | B);
        if (H != 0 && !is_sf_minus(n, in, C | B)) continue;
        valid.push_back({A, C, B, H});
    }
    for (size_t i = 0; i < valid.size(); ++i) {
        for (size_t j = i + 1; j < valid.size(); ++j) {
            if (valid[i].A & valid[j].A) continue;
            if ((valid[i].B & ~valid[j].C) == 0 && (valid[j].B & ~valid[i].C) == 0)
                return true;
        }
    }
    return false;
}

// Generate random oriented SC digraph with max out-deg <= 3 (or max in-deg <= 3)
bool gen_ori_sc(int n, bool bound_out, int max_deg, mt19937& rng, uint32_t* out) {
    for (int attempt = 0; attempt < 200; ++attempt) {
        for (int i = 0; i < n; ++i) out[i] = 0;
        // Start with a random Hamiltonian cycle (guarantees SC, deg 1)
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        vector<int> deg(n, 1);
        for (int i = 0; i < n; ++i) {
            int u = perm[i], v = perm[(i + 1) % n];
            out[u] |= (1u << v);
        }
        // Add random oriented arcs respecting max_deg
        int target_extra = uniform_int_distribution<int>(n / 2, n * (max_deg - 1))(rng);
        for (int e = 0; e < target_extra * 3; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (((out[u] >> v) & 1u) || ((out[v] >> u) & 1u)) continue;
            int d_idx = bound_out ? u : v;
            if (deg[d_idx] >= max_deg) continue;
            out[u] |= (1u << v);
            deg[d_idx]++;
        }
        return true;
    }
    return false;
}

int main() {
    mt19937 rng(206206);
    for (bool bound_out : {true, false}) {
        cout << "=== Oriented SC " << (bound_out ? "Delta^+ <= 3" : "Delta^- <= 3") << " (N=2000 per n) ===\n";
        cout << "n  | Thm3.1 | Thm3.1+ | Thm3.2 | Thm3.3 | Pair5050 | Mod | ANY_COMB | Escapers\n";
        for (int n = 7; n <= 12; ++n) {
            int N = 2000;
            int c31 = 0, c31p = 0, c32 = 0, c33 = 0, cp50 = 0, cmod = 0, cany = 0, cesc = 0;
            int printed_esc = 0;
            for (int t = 0; t < N; ++t) {
                uint32_t out[16], in[16];
                gen_ori_sc(n, bound_out, 3, rng, out);
                build_in(n, out, in);
                bool h31 = check_thm31_single(n, out, in);
                bool h31p = h31 || check_thm31_plus(n, out, in);
                bool h32 = check_thm32(n, out, in);
                bool h33 = check_thm33(n, out, in);
                bool hp50 = check_pair5050(n, out, in);
                bool hmod = has_nontrivial_module(n, out, in);
                bool hany = h31p || h32 || h33 || hp50 || hmod;
                c31 += h31; c31p += h31p; c32 += h32; c33 += h33; cp50 += hp50; cmod += hmod; cany += hany;
                if (!hany) {
                    cesc++;
                    if (n == 8 && printed_esc < 2) {
                        printed_esc++;
                        cout << "  [Escaper n=" << n << "]: ";
                        for (int u = 0; u < n; ++u) {
                            cout << u << "->{";
                            bool f = true;
                            for (int v = 0; v < n; ++v) if ((out[u] >> v) & 1u) { if (!f) cout << ","; cout << v; f = false; }
                            cout << "} ";
                        }
                        cout << "\n";
                    }
                }
            }
            printf("%2d | %5.1f%% |  %5.1f%% | %5.1f%% | %5.1f%% |   %5.1f%% |%4.1f%%|   %5.1f%% | %d\n",
                   n, 100.0*c31/N, 100.0*c31p/N, 100.0*c32/N, 100.0*c33/N, 100.0*cp50/N, 100.0*cmod/N, 100.0*cany/N, cesc);
        }
    }
    return 0;
}
