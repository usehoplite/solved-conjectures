#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

bool is_sc(const Digraph& D) {
    int n = D.n;
    if (n <= 1) return true;
    uint32_t all = (1u << n) - 1;
    uint32_t vis = 1u, q = 1u;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != all) return false;
    vis = 1u; q = 1u;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == all;
}

bool is_sf_sub(const Digraph& D, uint32_t mask) {
    uint32_t m = mask;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        if ((D.in[u] & mask) == 0) return false;
    }
    return true;
}

pair<uint32_t, uint32_t> peel_sources(const Digraph& D, uint32_t mask) {
    uint32_t core = mask, peeled = 0;
    while (true) {
        uint32_t srcs = 0, m = core;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if ((D.in[u] & core) == 0) srcs |= (1u << u);
        }
        if (!srcs) break;
        core &= ~srcs;
        peeled |= srcs;
    }
    return {core, peeled};
}

bool has_hb_in_sub(const Digraph& D, uint32_t H, uint32_t A) {
    if (A == 0 || __builtin_popcount(A) == 1) return true;
    uint32_t m = H;
    while (m) {
        int b = __builtin_ctz(m); m &= m - 1;
        uint32_t cl = (1u << b) | (D.in[b] & H);
        if (cl & A) continue;
        bool ok = true;
        uint32_t c = cl;
        while (c) {
            int y = __builtin_ctz(c); c &= c - 1;
            if (((D.out[y] | D.in[y]) & H & A) != A) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}

bool has_module(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            uint32_t M = (1u << u) | (1u << v);
            while (true) {
                uint32_t add = 0, outm = all & ~M;
                while (outm) {
                    int x = __builtin_ctz(outm); outm &= outm - 1;
                    uint32_t ox = D.out[x] & M, ix = D.in[x] & M;
                    if ((ox != 0 && ox != M) || (ix != 0 && ix != M)) add |= (1u << x);
                }
                if (!add) break;
                M |= add;
                if (M == all) break;
            }
            if (M != all) return true;
        }
    }
    return false;
}

// L209 T2.1: delete k with H = D - k SF
bool has_l209_t21(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int k = 0; k < n; ++k) {
        uint32_t H = all & ~(1u << k);
        if (!is_sf_sub(D, H)) continue;
        uint32_t out_only = D.out[k] & ~D.in[k];
        bool ok = true;
        uint32_t m = out_only;
        while (m) {
            int y = __builtin_ctz(m); m &= m - 1;
            if ((D.out[y] & D.in[k]) == 0) { ok = false; break; }
        }
        if (!ok) continue;
        if (__builtin_popcount(out_only) <= 1) return true;
        if (has_hb_in_sub(D, H, out_only)) return true;
        uint32_t mh = H;
        while (mh) {
            int v = __builtin_ctz(mh); mh &= mh - 1;
            uint32_t cl = (1u << v) | (D.in[v] & H);
            if ((cl & D.in[k]) == cl) return true;
        }
    }
    return false;
}

// L213 T2.D+ (Iterative-Peeling k-Branch HB+ Partial-Drop, independent sets A_i of size 1 or 2)
struct Branch {
    uint32_t A;     // independent set forced/partial-dropped
    uint32_t H;     // SF core
    uint32_t Np;    // N^+(A)
    uint32_t S;     // peeled sources
    uint32_t p_full;// vertices with p_ub = 1 (in A)
    uint32_t c_full;// vertices with c_lb = 1 (in A, or Np if pure)
    uint32_t c_half;// vertices with c_lb = 1/2 (in H, or Np if hb-drop)
};

bool has_l213_tdplus(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<uint32_t> cand_A;
    for (int i = 0; i < n; ++i) cand_A.push_back(1u << i);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (!D.has_arc(i, j) && !D.has_arc(j, i))
                cand_A.push_back((1u << i) | (1u << j));
        }
    }
    vector<Branch> br;
    for (uint32_t A : cand_A) {
        uint32_t Np = 0, m = A;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; Np |= D.out[u]; }
        uint32_t Z = A | Np;
        auto [H, S] = peel_sources(D, all & ~Z);
        // Check every s in S is 2-reached by A (i.e. has in-neighbor in Np)
        bool ok_s = true;
        uint32_t ms = S;
        while (ms) {
            int s = __builtin_ctz(ms); ms &= ms - 1;
            if ((D.in[s] & Np) == 0) { ok_s = false; break; }
        }
        if (!ok_s) continue;
        // Check if each a in A has M(a) = N^-(a) cap H == 0 (pure) or has HB in H + 2-reaches N^+(a) U S_a
        bool all_pure = true;
        bool all_ok = true;
        uint32_t c_full = A, c_half = H;
        uint32_t Np_pure = 0, Np_hb = 0;
        m = A;
        while (m) {
            int a = __builtin_ctz(m); m &= m - 1;
            uint32_t Ma = D.in[a] & H;
            if (Ma == 0) {
                Np_pure |= D.out[a];
            } else {
                all_pure = false;
                if (H == 0 || !has_hb_in_sub(D, H, Ma)) { all_ok = false; break; }
                // If a is dropped when Q hits Ma, every w in (N^+(a) U S) not covered by other pure a' in A
                // must be 2-reached by every x in Ma! (Sufficient: every x in Ma 2-reaches N^+(a) U S)
                uint32_t target = D.out[a] | S;
                bool reach = true;
                uint32_t xm = Ma;
                while (xm) {
                    int x = __builtin_ctz(xm); xm &= xm - 1;
                    uint32_t r1 = D.out[x], r2 = r1;
                    uint32_t r1m = r1;
                    while (r1m) { int y = __builtin_ctz(r1m); r1m &= r1m - 1; r2 |= D.out[y]; }
                    if ((r2 & target) != target) { reach = false; break; }
                }
                if (!reach) { all_ok = false; break; }
                Np_hb |= D.out[a];
            }
        }
        if (!all_ok) continue;
        c_full |= Np_pure;
        c_half |= (Np_hb & ~c_full);
        br.push_back({A, H, Np, S, A, c_full, c_half});
    }
    int B = (int)br.size();
    auto p_ub = [](const Branch& b, int v) -> int {
        if ((b.p_full >> v) & 1u) return 2;
        if ((b.H >> v) & 1u) return 1;
        return 0;
    };
    auto c_lb = [](const Branch& b, int v) -> int {
        if ((b.c_full >> v) & 1u) return 2;
        if ((b.c_half >> v) & 1u) return 1;
        return 0;
    };
    // 2-branch uniform (1/2, 1/2)
    for (int i = 0; i < B; ++i) {
        for (int j = i + 1; j < B; ++j) {
            bool ok = true;
            for (int v = 0; v < n; ++v) {
                if (p_ub(br[i], v) + p_ub(br[j], v) > 2) { ok = false; break; }
                if (c_lb(br[i], v) + c_lb(br[j], v) < 2) { ok = false; break; }
            }
            if (ok) return true;
        }
    }
    // 3-branch uniform (1/3, 1/3, 1/3)
    int lim3 = min(B, 35);
    for (int i = 0; i < lim3; ++i) {
        for (int j = i + 1; j < lim3; ++j) {
            for (int k = j + 1; k < lim3; ++k) {
                bool ok = true;
                for (int v = 0; v < n; ++v) {
                    if (p_ub(br[i], v) + p_ub(br[j], v) + p_ub(br[k], v) > 3) { ok = false; break; }
                    if (c_lb(br[i], v) + c_lb(br[j], v) + c_lb(br[k], v) < 3) { ok = false; break; }
                }
                if (ok) return true;
            }
        }
    }
    return false;
}

bool has_thm_A(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int u1 = 0; u1 < n; ++u1) {
        uint32_t m2 = D.out[u1];
        while (m2) {
            int u2 = __builtin_ctz(m2); m2 &= m2 - 1;
            uint32_t W = D.out[u2] & ~(1u << u1);
            uint32_t Z = (1u << u1) | (1u << u2) | W;
            uint32_t H = all & ~Z;
            if (H == 0) continue;
            if ((D.out[u1] & H) != 0 || (D.in[u2] & H) != 0) continue;
            if (!is_sf_sub(D, H)) continue;
            uint32_t A1 = D.in[u1] & H;
            if (A1 != 0 && has_hb_in_sub(D, H, A1)) return true;
        }
    }
    return false;
}

bool has_thm_B(const Digraph& D) {
    int n = D.n;
    vector<bool> is11(n, false);
    for (int u = 0; u < n; ++u)
        if (__builtin_popcount(D.in[u]) == 1 && __builtin_popcount(D.out[u]) == 1) is11[u] = true;
    for (int u1 = 0; u1 < n; ++u1) {
        if (!is11[u1]) continue;
        int u2 = __builtin_ctz(D.out[u1]);
        if (!is11[u2] || u2 == u1) continue;
        int u3 = __builtin_ctz(D.out[u2]);
        if (!is11[u3] || u3 == u1 || u3 == u2) continue;
        int p = __builtin_ctz(D.in[u1]);
        int w = __builtin_ctz(D.out[u3]);
        if (p == w || p == u2 || p == u3 || w == u1 || w == u2) continue;
        return true;
    }
    return false;
}

bool has_thm_A_plus(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int u1 = 0; u1 < n; ++u1) {
        uint32_t m2 = D.out[u1];
        while (m2) {
            int u2 = __builtin_ctz(m2); m2 &= m2 - 1;
            uint32_t W = D.out[u2] & ~(1u << u1);
            uint32_t Z = (1u << u1) | (1u << u2) | W;
            auto [H, S] = peel_sources(D, all & ~Z);
            if (H == 0 || S == 0) continue;
            if ((D.out[u1] & H) != 0 || (D.in[u2] & H) != 0) continue;
            uint32_t A1 = D.in[u1] & H;
            if (A1 == 0 || !has_hb_in_sub(D, H, A1)) continue;
            bool digon = D.has_arc(u2, u1);
            uint32_t S_add = 0;
            bool ok = true;
            uint32_t ms = S;
            while (ms) {
                int s = __builtin_ctz(ms); ms &= ms - 1;
                bool r2_u2 = ((D.in[s] & W) != 0) || (digon && D.has_arc(u1, s));
                if (!r2_u2) { ok = false; break; }
                if (!D.has_arc(u1, s)) {
                    if ((D.out[s] & (H | (1u << u1))) != 0) { ok = false; break; }
                    S_add |= (1u << s);
                }
            }
            if (!ok) continue;
            if (S_add == 0) return true;
            vector<int> vs;
            uint32_t sa = S_add;
            while (sa) { vs.push_back(__builtin_ctz(sa)); sa &= sa - 1; }
            int k = (int)vs.size();
            if (k <= 12) {
                for (int mask = 1; mask < (1 << k); ++mask) {
                    uint32_t R = 0;
                    for (int i = 0; i < k; ++i) if ((mask >> i) & 1) R |= (1u << vs[i]);
                    bool ind = true;
                    uint32_t rm = R;
                    while (rm) { int x = __builtin_ctz(rm); rm &= rm - 1; if (D.out[x] & R) { ind = false; break; } }
                    if (!ind) continue;
                    uint32_t cov = R;
                    rm = R;
                    while (rm) { int x = __builtin_ctz(rm); rm &= rm - 1; cov |= D.out[x]; }
                    if ((cov & S_add) == S_add) return true;
                }
            }
        }
    }
    return false;
}

// Generalized Thm C: 2-vertex (1,1)-path p -> u1 -> u2 -> w (p != w),
// exists v in V' \ {w} such that N^-_{D'}[v] subset (N^-_D[p] \ {w}) AND every y in N^-_{D'}[v] is adjacent to w in D'
bool has_thm_C_2sub(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<bool> is11(n, false);
    for (int u = 0; u < n; ++u)
        if (__builtin_popcount(D.in[u]) == 1 && __builtin_popcount(D.out[u]) == 1) is11[u] = true;
    for (int u1 = 0; u1 < n; ++u1) {
        if (!is11[u1]) continue;
        int u2 = __builtin_ctz(D.out[u1]);
        if (!is11[u2] || u2 == u1) continue;
        int p = __builtin_ctz(D.in[u1]);
        int w = __builtin_ctz(D.out[u2]);
        if (p == w || p == u2 || w == u1) continue;
        uint32_t Vp = all & ~((1u << u1) | (1u << u2));
        uint32_t target = ((1u << p) | (D.in[p] & Vp)) & ~(1u << w);
        uint32_t adj_w_Dp = ((D.out[w] | D.in[w]) & Vp) | (1u << p); // p->w is added in D'
        // Check if exists v in Vp \ {w} with N^-_{D'}[v] subset target cap adj_w_Dp
        uint32_t good = target & adj_w_Dp;
        uint32_t m = Vp & ~(1u << w);
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            uint32_t cl = (1u << v) | (D.in[v] & Vp); // in-neighbors of v != w are unchanged in D'
            if ((cl & good) == cl) return true;
        }
    }
    return false;
}

bool is_hb_vertex(const Digraph& D, uint32_t H, uint32_t A, int b) {
    uint32_t cl = (1u << b) | (D.in[b] & H);
    if (cl & A) return false;
    uint32_t c = cl;
    while (c) {
        int y = __builtin_ctz(c); c &= c - 1;
        if (((D.out[y] | D.in[y]) & H & A) != A) return false;
    }
    return true;
}

// NEW Thm D: 2-Step Non-Isolated Bridge (allows A2 = N^-(u2) cap H != empty!)
bool has_thm_D(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int u1 = 0; u1 < n; ++u1) {
        uint32_t m2 = D.out[u1];
        while (m2) {
            int u2 = __builtin_ctz(m2); m2 &= m2 - 1;
            uint32_t W = D.out[u2] & ~(1u << u1);
            uint32_t Z = (1u << u1) | (1u << u2) | W;
            uint32_t H = all & ~Z;
            if (H == 0) continue;
            if ((D.out[u1] & H) != 0) continue;
            uint32_t A2 = D.in[u2] & H;
            if (A2 == 0) continue; // already Thm A
            if (!is_sf_sub(D, H)) continue;
            uint32_t A1 = D.in[u1] & H;
            if (A1 == 0 || !has_hb_in_sub(D, H, A1)) continue;
            // Check (i): u2 ->^{<=2} u1 in Z and A2 has HB in H
            bool u2_r2_u1 = D.has_arc(u2, u1) || ((W & D.in[u1]) != 0);
            if (u2_r2_u1 && has_hb_in_sub(D, H, A2)) return true;
            // Check (ii): exists v in A1 which is an HB of A2 in H
            uint32_t ma1 = A1;
            while (ma1) {
                int v = __builtin_ctz(ma1); ma1 &= ma1 - 1;
                if (is_hb_vertex(D, H, A2, v)) return true;
            }
        }
    }
    return false;
}

Digraph gen_rand_ori_sc(int n, int dplus_max, int dminus_max, mt19937_64& rng) {
    while (true) {
        Digraph D(n);
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        double p = uniform_real_distribution<double>(0.35, 0.85)(rng);
        uniform_real_distribution<double> U(0.0, 1.0);
        for (auto [u, v] : pairs) {
            if (U(rng) > p) continue;
            if (rng() & 1) swap(u, v);
            if (__builtin_popcount(D.out[u]) < dplus_max && __builtin_popcount(D.in[v]) < dminus_max) {
                D.add_arc(u, v);
            } else if (__builtin_popcount(D.out[v]) < dplus_max && __builtin_popcount(D.in[u]) < dminus_max) {
                D.add_arc(v, u);
            }
        }
        if (is_sc(D)) return D;
    }
}

int main() {
    mt19937_64 rng(20261205ULL);
    int N = 2000;
    cout << "=== OriSC Delta^+ <= 2 (N=" << N << "/n) ===\n";
    vector<Digraph> n7_escapers;
    for (int n = 7; n <= 12; ++n) {
        int hit_base = 0, hit_l215 = 0, hit_new = 0;
        int c_A = 0, c_B = 0, c_Ap = 0, c_C = 0, c_D = 0;
        for (int t = 0; t < N; ++t) {
            Digraph D = gen_rand_ori_sc(n, 2, n, rng);
            bool base = has_module(D) || has_l209_t21(D) || has_l213_tdplus(D);
            bool b_A = has_thm_A(D);
            bool b_B = has_thm_B(D);
            bool b_Ap = has_thm_A_plus(D);
            bool b_C = has_thm_C_2sub(D);
            bool b_D = has_thm_D(D);
            if (b_A) c_A++;
            if (b_B) c_B++;
            if (b_Ap) c_Ap++;
            if (b_C) c_C++;
            if (b_D) c_D++;
            bool l215 = base || b_A || b_B;
            bool all_ok = l215 || b_Ap || b_C || b_D;
            if (base) hit_base++;
            if (l215) hit_l215++;
            if (all_ok) hit_new++;
            if (n == 7 && !all_ok && (int)n7_escapers.size() < 20) {
                n7_escapers.push_back(D);
            }
        }
        cout << "n=" << n
             << " base=" << hit_base << "/" << N << " (" << fixed << setprecision(1) << (100.0*hit_base/N) << "%)"
             << " l215=" << hit_l215 << "/" << N << " (" << (100.0*hit_l215/N) << "%)"
             << " l217=" << hit_new << "/" << N << " (" << (100.0*hit_new/N) << "%)"
             << " esc=" << (N - hit_new)
             << " [A=" << c_A << " B=" << c_B << " A+=" << c_Ap << " C2=" << c_C << " D=" << c_D << "]\n";
    }

    cout << "\n=== OriSC Delta^+- <= 3 (N=" << N << "/n) ===\n";
    for (int n = 8; n <= 12; ++n) {
        int hit_base = 0, hit_l215 = 0, hit_new = 0;
        int c_A = 0, c_B = 0, c_Ap = 0, c_C = 0, c_D = 0;
        for (int t = 0; t < N; ++t) {
            Digraph D = gen_rand_ori_sc(n, 3, 3, rng);
            bool base = has_module(D) || has_l209_t21(D) || has_l213_tdplus(D);
            bool b_A = has_thm_A(D);
            bool b_B = has_thm_B(D);
            bool b_Ap = has_thm_A_plus(D);
            bool b_C = has_thm_C_2sub(D);
            bool b_D = has_thm_D(D);
            if (b_A) c_A++;
            if (b_B) c_B++;
            if (b_Ap) c_Ap++;
            if (b_C) c_C++;
            if (b_D) c_D++;
            bool l215 = base || b_A || b_B;
            bool all_ok = l215 || b_Ap || b_C || b_D;
            if (base) hit_base++;
            if (l215) hit_l215++;
            if (all_ok) hit_new++;
        }
        cout << "n=" << n
             << " base=" << hit_base << "/" << N << " (" << fixed << setprecision(1) << (100.0*hit_base/N) << "%)"
             << " l215=" << hit_l215 << "/" << N << " (" << (100.0*hit_l215/N) << "%)"
             << " l217=" << hit_new << "/" << N << " (" << (100.0*hit_new/N) << "%)"
             << " esc=" << (N - hit_new)
             << " [A=" << c_A << " B=" << c_B << " A+=" << c_Ap << " C2=" << c_C << " D=" << c_D << "]\n";
    }

    cout << "\n=== Surviving n=7 Delta^+ <= 2 Escapers (" << n7_escapers.size() << ") ===\n";
    for (int idx = 0; idx < min(12, (int)n7_escapers.size()); ++idx) {
        const auto& D = n7_escapers[idx];
        cout << "Esc #" << idx << ": ";
        for (int u = 0; u < D.n; ++u) {
            cout << u << "->[";
            bool first = true;
            for (int v = 0; v < D.n; ++v) {
                if (D.has_arc(u, v)) { if (!first) cout << ","; cout << v; first = false; }
            }
            cout << "] ";
        }
        cout << "\n";
    }
    return 0;
}
