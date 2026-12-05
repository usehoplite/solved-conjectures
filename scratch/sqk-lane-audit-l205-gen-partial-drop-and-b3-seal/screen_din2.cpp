#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <random>
#include <chrono>
#include <string>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
    uint32_t all;
};

inline bool is_sc(const Digraph &D) {
    uint32_t vis = 1u;
    uint32_t q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != D.all) return false;
    vis = 1u;
    q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == D.all;
}

inline bool is_sf_sub(const Digraph &D, uint32_t mask) {
    uint32_t m = mask;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        if ((D.in[u] & mask) == 0) return false;
    }
    return true;
}

inline uint32_t open_out(const Digraph &D, uint32_t S) {
    uint32_t res = 0;
    uint32_t m = S;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        res |= D.out[u];
    }
    return res;
}

inline uint32_t closed_out(const Digraph &D, uint32_t S) {
    return S | open_out(D, S);
}

inline bool is_indep(const Digraph &D, uint32_t S) {
    return (open_out(D, S) & S) == 0;
}

// R2: Digon + 1-Triangle + Half-Blocker Independent-Set JSS Lift (single vertex k)
bool check_r2_vertex(const Digraph &D) {
    for (int k = 0; k < D.n; ++k) {
        uint32_t Vm = D.all ^ (1u << k);
        if (!is_sf_sub(D, Vm)) continue;
        uint32_t Ak = D.in[k];
        uint32_t Bk = D.out[k] & ~Ak;
        if (Bk == 0) return true; // Digon-kernel
        if (__builtin_popcount(Bk) == 1) {
            int b = __builtin_ctz(Bk);
            if ((D.out[b] & Ak) != 0) return true; // 1-Triangle (L202)
        }
        bool all_b_2cov_k = true;
        for (uint32_t bm = Bk; bm; bm &= bm - 1) {
            int b = __builtin_ctz(bm);
            if ((D.out[b] & Ak) == 0) { all_b_2cov_k = false; break; }
        }
        if (all_b_2cov_k) {
            for (int c = 0; c < D.n; ++c) {
                if (c == k) continue;
                uint32_t U = ((D.in[c] | (1u << c)) & Vm) & ~Ak;
                if ((U & Bk) != 0) continue;
                bool complete = true;
                for (uint32_t um = U; um; um &= um - 1) {
                    int u = __builtin_ctz(um);
                    if (((D.out[u] | D.in[u]) & Bk) != Bk) { complete = false; break; }
                }
                if (complete) return true;
            }
        }
    }
    return false;
}

bool has_din1(const Digraph &D) {
    for (int u = 0; u < D.n; ++u)
        if (__builtin_popcount(D.in[u]) == 1) return true;
    return false;
}

// R3: Source-Absorbed Serial-Star JSS Lift (L204 Thm 3.2):
// Vertex k where D-k has non-empty source set S_k (so in[s]=={k} for s in S_k),
// D' = D - {k} - S_k is SF, and B_k \ S_k (non-reciprocated out-neighbors of k outside S_k) is empty
// (or every s in S_k has N^+(s) <= N^-(k), Wait: in L204 Thm 3.2, k has S_k != 0, D - {k} - S_k SF,
// B_k = N^+(k)\N^-(k) == S_k, and every s in S_k has N^+(s) <= N^-(k) [serial-star]!).
bool check_r3_serial_star(const Digraph &D) {
    int n = D.n;
    for (int k = 0; k < n; ++k) {
        uint32_t Vm = D.all ^ (1u << k);
        uint32_t Sk = 0;
        for (uint32_t m = Vm; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & Vm) == 0) Sk |= (1u << v);
        }
        if (Sk == 0) continue;
        uint32_t Dp = Vm & ~Sk;
        if (!is_sf_sub(D, Dp)) continue;
        uint32_t Ak = D.in[k] & Dp;
        uint32_t Bk_rem = (D.out[k] & Dp) & ~Ak;
        if (Bk_rem != 0) continue; // all non-reciprocated out-neighbors of k are in Sk
        bool ok = true;
        for (uint32_t m = Sk; m; m &= m - 1) {
            int s = __builtin_ctz(m);
            if ((D.out[s] & Dp & ~Ak) != 0) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}

// Candidate generalization: Two-Sided Covered-Source Generalized Partial-Drop (A1, A2)
// Allows BOTH D - N^+[A1] and D - N^+[A2] to have source sets S1, S2 (possibly empty!),
// with D_i = (D - N^+[A_i]) - S_i SF, |N^-(a) cap V(D_i)| <= 1 for all a in A_i,
// S2 <= N^+(A1_safe) and every s in S2 has in-neighbor in N^+(A2_safe),
// S1 <= N^+(A2_safe) and every s in S1 has in-neighbor in N^+(A1_safe).
bool check_new_twosided_cov_gen_pd(const Digraph &D) {
    int n = D.n;
    uint32_t lim = 1u << n;
    struct Side {
        uint32_t A, outA, S, Dsub, safe_out;
    };
    vector<Side> sides;
    for (uint32_t A = 1; A < lim; ++A) {
        if (!is_indep(D, A)) continue;
        uint32_t outA = open_out(D, A);
        uint32_t rem = D.all & ~(A | outA);
        uint32_t S = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) S |= (1u << v);
        }
        uint32_t Dsub = rem & ~S;
        if (!is_sf_sub(D, Dsub)) continue;
        bool ok_deg = true;
        uint32_t safe_out = 0;
        for (uint32_t x = A; x; x &= x - 1) {
            int a = __builtin_ctz(x);
            uint32_t ext = D.in[a] & Dsub;
            int pc = __builtin_popcount(ext);
            if (pc > 1) { ok_deg = false; break; }
            if (pc == 0) safe_out |= D.out[a];
        }
        if (!ok_deg) continue;
        // Check every s in S has an in-neighbor in safe_out (so 2-covered by A_safe)
        bool ok_2cov = true;
        for (uint32_t m = S; m; m &= m - 1) {
            int s = __builtin_ctz(m);
            if ((D.in[s] & safe_out) == 0) { ok_2cov = false; break; }
        }
        if (!ok_2cov) continue;
        sides.push_back({A, outA, S, Dsub, safe_out});
    }
    int m = (int)sides.size();
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            const auto &s1 = sides[i], &s2 = sides[j];
            if (s1.A & s2.A) continue;
            if ((s2.A & s1.outA) != s2.A) continue;
            if ((s1.A & s2.outA) != s1.A) continue;
            if ((s2.S & s1.safe_out) != s2.S) continue;
            if ((s1.S & s2.safe_out) != s1.S) continue;
            return true;
        }
    }
    return false;
}

// R4: Generalized Partial-Drop (A1, A2) JSS Lift (L205 Thm 2.A)
bool check_r4_gen_pd(const Digraph &D, bool &has_digon_pd, bool &has_cycle_pd) {
    has_digon_pd = false;
    has_cycle_pd = false;
    int n = D.n;
    vector<uint32_t> valid_A, valid_out;
    uint32_t lim = 1u << n;
    for (uint32_t A = 1; A < lim; ++A) {
        if (!is_indep(D, A)) continue;
        uint32_t outA = open_out(D, A);
        uint32_t rem = D.all & ~(A | outA);
        if (!is_sf_sub(D, rem)) continue;
        valid_A.push_back(A);
        valid_out.push_back(outA);
    }
    int m = (int)valid_A.size();
    bool found = false;
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            uint32_t A1 = valid_A[i], A2 = valid_A[j];
            if (A1 & A2) continue;
            if ((A2 & valid_out[i]) != A2) continue;
            if ((A1 & valid_out[j]) != A1) continue;
            bool ok = true;
            uint32_t Np1 = A1 | valid_out[i];
            for (uint32_t x = A1; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                if (__builtin_popcount(D.in[a] & ~Np1) > 1) { ok = false; break; }
            }
            if (!ok) continue;
            uint32_t Np2 = A2 | valid_out[j];
            for (uint32_t x = A2; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                if (__builtin_popcount(D.in[a] & ~Np2) > 1) { ok = false; break; }
            }
            if (!ok) continue;
            found = true;
            if (__builtin_popcount(A1) == 1 && __builtin_popcount(A2) == 1)
                has_digon_pd = true;
            else
                has_cycle_pd = true;
        }
    }
    return found;
}

// R5: Covered-Source Partial-Drop Digon Lift (L205 Thm 2.B)
bool check_r5_cov_src_digon(const Digraph &D) {
    int n = D.n;
    for (int a1 = 0; a1 < n; ++a1) {
        for (int a2 = 0; a2 < n; ++a2) {
            if (a1 == a2) continue;
            if (!((D.out[a1] >> a2) & 1) || !((D.out[a2] >> a1) & 1)) continue;
            uint32_t Np1 = D.out[a1] | (1u << a1);
            uint32_t rem1 = D.all & ~Np1;
            if (!is_sf_sub(D, rem1)) continue;
            if ((D.in[a1] & ~Np1) != 0) continue;
            uint32_t Np2 = D.out[a2] | (1u << a2);
            uint32_t rem2 = D.all & ~Np2;
            uint32_t S2 = 0;
            for (uint32_t m = rem2; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if ((D.in[v] & rem2) == 0) S2 |= (1u << v);
            }
            if (S2 == 0) continue;
            if ((S2 & D.out[a1]) != S2) continue;
            uint32_t D2 = rem2 & ~S2;
            if (!is_sf_sub(D, D2)) continue;
            uint32_t ext2 = D.in[a2] & D2;
            if (__builtin_popcount(ext2) > 1) continue;
            if (ext2 == 0) return true;
            int u2 = __builtin_ctz(ext2);
            uint32_t Nu2_open = (D.out[u2] | D.in[u2]) & D2;
            if ((open_out(D, S2) & D2 & ~Nu2_open) == 0) return true;
        }
    }
    return false;
}

// Candidate generalization: Covered-Source Generalized Partial-Drop (A1, A2)
bool check_new_cov_src_gen_pd(const Digraph &D) {
    int n = D.n;
    uint32_t lim = 1u << n;
    vector<uint32_t> sf_A, sf_out, sf_safe_out;
    vector<uint32_t> cs_A, cs_out, cs_S, cs_D2;
    for (uint32_t A = 1; A < lim; ++A) {
        if (!is_indep(D, A)) continue;
        uint32_t outA = open_out(D, A);
        uint32_t Np = A | outA;
        uint32_t rem = D.all & ~Np;
        if (is_sf_sub(D, rem)) {
            uint32_t safe_out = 0;
            for (uint32_t x = A; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                if ((D.in[a] & ~Np) == 0) safe_out |= D.out[a];
            }
            sf_A.push_back(A);
            sf_out.push_back(outA);
            sf_safe_out.push_back(safe_out);
        } else {
            uint32_t S = 0;
            for (uint32_t m = rem; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if ((D.in[v] & rem) == 0) S |= (1u << v);
            }
            uint32_t D2 = rem & ~S;
            if (!is_sf_sub(D, D2)) continue;
            uint32_t safe_A2_out = 0;
            for (uint32_t x = A; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                if ((D.in[a] & D2) == 0) safe_A2_out |= D.out[a];
            }
            bool s_always_2cov = true;
            for (uint32_t m = S; m; m &= m - 1) {
                int s = __builtin_ctz(m);
                if ((D.in[s] & safe_A2_out) == 0) { s_always_2cov = false; break; }
            }
            if (s_always_2cov) {
                cs_A.push_back(A);
                cs_out.push_back(outA);
                cs_S.push_back(S);
                cs_D2.push_back(D2);
            }
        }
    }
    for (size_t i = 0; i < sf_A.size(); ++i) {
        uint32_t A1 = sf_A[i];
        uint32_t Np1 = A1 | sf_out[i];
        for (size_t j = 0; j < cs_A.size(); ++j) {
            uint32_t A2 = cs_A[j];
            if (A1 & A2) continue;
            if ((A2 & sf_out[i]) != A2) continue;
            if ((A1 & cs_out[j]) != A1) continue;
            if ((cs_S[j] & sf_safe_out[i]) != cs_S[j]) continue;
            bool ok = true;
            for (uint32_t x = A1; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                if (__builtin_popcount(D.in[a] & ~Np1) > 1) { ok = false; break; }
            }
            if (!ok) continue;
            uint32_t D2 = cs_D2[j];
            for (uint32_t x = A2; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                if (__builtin_popcount(D.in[a] & D2) > 1) { ok = false; break; }
            }
            if (ok) return true;
        }
    }
    return false;
}

struct Stats {
    long long sc = 0;
    long long hit_r2 = 0;
    long long hit_r3 = 0;
    long long hit_r4 = 0;
    long long hit_r4_digon = 0;
    long long hit_r4_cycle = 0;
    long long hit_r5 = 0;
    long long hit_comb = 0;
    long long esc = 0;
    long long esc_ori = 0;
    long long esc_2reg = 0;
    long long esc_din1 = 0;
    long long esc_hit_new = 0;
    long long esc_2reg_hit_new = 0;
    vector<Digraph> sample_escs;
    vector<Digraph> sample_2reg_escs;
};

void dfs_exh(int n, int v, Digraph &D, const vector<vector<uint32_t>> &choices, Stats &st) {
    if (v == n) {
        for (int u = 0; u < n; ++u) D.out[u] = 0;
        for (int u = 0; u < n; ++u) {
            uint32_t m = D.in[u];
            while (m) {
                int p = __builtin_ctz(m);
                m &= m - 1;
                D.out[p] |= (1u << u);
            }
        }
        if (!is_sc(D)) return;
        st.sc++;
        bool r2 = check_r2_vertex(D);
        bool r3 = check_r3_serial_star(D);
        bool r4_d = false, r4_c = false;
        bool r4 = check_r4_gen_pd(D, r4_d, r4_c);
        bool r5 = check_r5_cov_src_digon(D);
        if (r2) st.hit_r2++;
        if (r3) st.hit_r3++;
        if (r4) st.hit_r4++;
        if (r4_d) st.hit_r4_digon++;
        if (r4_c) st.hit_r4_cycle++;
        if (r5) st.hit_r5++;
        if (r2 || r3 || r4 || r5) {
            st.hit_comb++;
        } else {
            st.esc++;
            bool ori = true;
            for (int u = 0; u < n; ++u)
                if ((D.out[u] & D.in[u]) != 0) { ori = false; break; }
            bool d1 = has_din1(D);
            if (ori) st.esc_ori++;
            if (!d1) st.esc_2reg++;
            if (d1) st.esc_din1++;
            bool hit_new = check_new_twosided_cov_gen_pd(D);
            if (hit_new) {
                st.esc_hit_new++;
                if (!d1) st.esc_2reg_hit_new++;
            } else if (!d1 && st.sample_2reg_escs.size() < 4) {
                st.sample_2reg_escs.push_back(D);
            }
            if (st.sample_escs.size() < 3) st.sample_escs.push_back(D);
        }
        return;
    }
    for (uint32_t mask : choices[v]) {
        D.in[v] = mask;
        dfs_exh(n, v + 1, D, choices, st);
    }
}

void run_exhaustive(int n) {
    vector<vector<uint32_t>> choices(n);
    choices[0].push_back(1u << 1);
    if (n >= 3) choices[0].push_back((1u << 1) | (1u << 2));
    for (int v = 1; v < n; ++v) {
        for (int a = 0; a < n; ++a) {
            if (a == v) continue;
            choices[v].push_back(1u << a);
            for (int b = a + 1; b < n; ++b) {
                if (b == v) continue;
                choices[v].push_back((1u << a) | (1u << b));
            }
        }
    }
    Digraph D;
    D.n = n;
    D.all = (1u << n) - 1;
    Stats st;
    dfs_exh(n, 0, D, choices, st);
    cout << "EXH n=" << n << " (sym-broken): SC=" << st.sc
         << " | R2=" << st.hit_r2 << " R3=" << st.hit_r3
         << " R4(GenPD)=" << st.hit_r4 << " (digon=" << st.hit_r4_digon << ", cycle=" << st.hit_r4_cycle << ")"
         << " R5(CovDigon)=" << st.hit_r5
         << " | COMB=" << st.hit_comb
         << " | ESC=" << st.esc << " (" << (st.sc ? 100.0 * st.esc / st.sc : 0.0) << "%)"
         << " [ori=" << st.esc_ori << ", 2reg=" << st.esc_2reg << ", din1=" << st.esc_din1
         << " | NEW_2SIDED_COV_GENPD kills " << st.esc_hit_new << "/" << st.esc
         << " (2reg: " << st.esc_2reg_hit_new << "/" << st.esc_2reg << ")]\n";
    for (size_t i = 0; i < st.sample_2reg_escs.size(); ++i) {
        const auto &E = st.sample_2reg_escs[i];
        cout << "  2reg-Esc#" << i << " arcs: ";
        for (int u = 0; u < n; ++u)
            for (int w = 0; w < n; ++w)
                if ((E.out[u] >> w) & 1) cout << u << "->" << w << " ";
        cout << "\n";
    }
}

void run_random_ori_2reg(int n, int trials, uint64_t seed) {
    mt19937_64 rng(seed);
    Stats st;
    int got = 0;
    int attempts = 0;
    while (got < trials && attempts < trials * 50) {
        attempts++;
        Digraph D;
        D.n = n;
        D.all = (1u << n) - 1;
        for (int u = 0; u < n; ++u) { D.in[u] = 0; D.out[u] = 0; }
        bool ok = true;
        for (int v = 0; v < n; ++v) {
            vector<int> cand;
            for (int u = 0; u < n; ++u) {
                if (u == v) continue;
                if ((D.out[v] >> u) & 1) continue;
                cand.push_back(u);
            }
            if (cand.size() < 2) { ok = false; break; }
            int i1 = rng() % cand.size();
            int u1 = cand[i1];
            cand.erase(cand.begin() + i1);
            int u2 = cand[rng() % cand.size()];
            D.in[v] = (1u << u1) | (1u << u2);
            D.out[u1] |= (1u << v);
            D.out[u2] |= (1u << v);
        }
        if (!ok || !is_sc(D)) continue;
        got++;
        st.sc++;
        bool r2 = check_r2_vertex(D);
        bool r3 = check_r3_serial_star(D);
        bool r4_d = false, r4_c = false;
        bool r4 = check_r4_gen_pd(D, r4_d, r4_c);
        bool r5 = check_r5_cov_src_digon(D);
        if (r2) st.hit_r2++;
        if (r4) st.hit_r4++;
        if (r5) st.hit_r5++;
        if (r2 || r3 || r4 || r5) st.hit_comb++;
        else {
            st.esc++;
            if (check_new_twosided_cov_gen_pd(D)) st.esc_hit_new++;
            if (st.sample_escs.size() < 2) st.sample_escs.push_back(D);
        }
    }
    cout << "RAND_ORI_2REG n=" << n << ": SC=" << st.sc
         << " | R2=" << st.hit_r2 << " R4(GenPD)=" << st.hit_r4
         << " | COMB=" << st.hit_comb
         << " | ESC=" << st.esc << " (" << (st.sc ? 100.0 * st.esc / st.sc : 0.0) << "%)"
         << " [NEW_2SIDED kills " << st.esc_hit_new << "/" << st.esc << " -> rem " << (st.esc - st.esc_hit_new)
         << " (" << (st.sc ? 100.0 * (st.esc - st.esc_hit_new) / st.sc : 0.0) << "%)]\n";
}

int main() {
    for (int n = 3; n <= 6; ++n) {
        run_exhaustive(n);
    }
    for (int n = 7; n <= 10; ++n) {
        run_random_ori_2reg(n, 300, 1000 + n);
    }
    run_random_ori_2reg(11, 100, 1011);
    run_random_ori_2reg(12, 50, 1012);
    return 0;
}
