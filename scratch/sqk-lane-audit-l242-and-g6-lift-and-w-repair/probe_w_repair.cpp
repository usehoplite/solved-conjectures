#include <iostream>
#include <vector>
#include <cstdint>
#include <random>
#include <algorithm>
#include <cassert>

using u64 = uint64_t;

static inline int popc(u64 x) { return __builtin_popcountll(x); }

struct Digraph {
    int n;
    std::vector<u64> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    u64 n1(u64 Q) const {
        u64 m = Q, x = Q;
        while (x) {
            int v = __builtin_ctzll(x);
            m |= out[v];
            x &= x - 1;
        }
        return m;
    }
    u64 n2(u64 Q) const {
        u64 m1 = n1(Q), m2 = m1, x = m1 ^ Q;
        while (x) {
            int v = __builtin_ctzll(x);
            m2 |= out[v];
            x &= x - 1;
        }
        return m2;
    }
    bool is_indep(u64 Q) const {
        u64 x = Q;
        while (x) {
            int v = __builtin_ctzll(x);
            if (out[v] & Q) return false;
            x &= x - 1;
        }
        return true;
    }
    bool is_sf() const {
        for (int v = 0; v < n; ++v) if (in[v] == 0) return false;
        return true;
    }
    u64 source_kernel_dag(u64 mask) const {
        u64 rem = mask, K = 0;
        while (rem) {
            u64 srcs = 0, x = rem;
            while (x) {
                int v = __builtin_ctzll(x);
                if ((in[v] & rem) == 0) srcs |= (1ULL << v);
                x &= x - 1;
            }
            K |= srcs;
            rem &= ~n1(srcs);
        }
        return K;
    }
};

struct Thm3AResult {
    u64 Kk, W, Vk;
    int steps;
};

Thm3AResult run_thm3a(const Digraph& D, std::vector<u64> V) {
    int k = (int)V.size();
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = 0; i < k - 1; ++i) {
            u64 x = V[i];
            while (x) {
                int v = __builtin_ctzll(x);
                if ((D.in[v] & V[k - 1]) == 0) {
                    V[i] ^= (1ULL << v);
                    V[k - 1] |= (1ULL << v);
                    changed = true;
                }
                x &= x - 1;
            }
        }
    }
    int steps = 0;
    while (true) {
        u64 U = 0;
        for (int i = 0; i < k - 1; ++i) U |= V[i];
        u64 Vk = V[k - 1];
        u64 Kk = D.source_kernel_dag(Vk);
        u64 X = Vk & ~D.n1(U);
        u64 P = 0, x = Kk & X;
        while (x) {
            int v = __builtin_ctzll(x);
            if ((D.in[v] & X) == 0) P |= (1ULL << v);
            x &= x - 1;
        }
        if (P == 0) {
            u64 W = U | (X & ~Kk);
            return {Kk, W, Vk, steps};
        }
        std::vector<u64> S(k - 1, 0);
        u64 S_acc = 0;
        for (int i = 0; i < k - 1; ++i) {
            u64 y = V[i];
            while (y) {
                int v = __builtin_ctzll(y);
                if (((D.in[v] & (Vk | S_acc)) & ~P) == 0) {
                    S[i] |= (1ULL << v);
                }
                y &= y - 1;
            }
            S_acc |= S[i];
        }
        V[0] = (V[0] & ~S[0]) | P;
        for (int i = 1; i < k - 1; ++i) V[i] &= ~S[i];
        V[k - 1] = (Vk & ~P) | S_acc;
        steps++;
    }
}

// Greedy QK on a subdigraph D[sub] (returns independent set R subset sub that 2-covers sub)
u64 find_qk_sub(const Digraph& D, u64 sub) {
    if (sub == 0) return 0;
    // Chvatal-Lovasz greedy: pick vertex, remove N^+[v], recurse, add v if not in N^-(R)
    int v = __builtin_ctzll(sub);
    u64 rem = sub & ~((1ULL << v) | D.out[v]);
    u64 R = find_qk_sub(D, rem);
    // if no vertex in R has an arc to v, and v has no arc to R (already guaranteed since rem excludes out[v])
    if ((D.in[v] & R) == 0) R |= (1ULL << v);
    return R;
}

// Try W-repair:
// Method A: pick ANY QK Q_W of D[W], compute M = V \ N^{+2}[Q_W], repair M \ N^-(Q_W)
// Method B: search over independent subsets I of W (up to |W|<=18) for smallest I U R (R subset M(I) \ N^-(I))
struct RepairStats {
    int total_gt_half = 0;
    int methodA_ok = 0;      // single CL-QK of D[W] + M(Q_W) repair gives <= n/2
    int any_qkW_ok = 0;      // SOME QK Q_W of D[W] + M(Q_W) repair gives <= n/2
    int any_IW_ok = 0;       // SOME indep I subset W + M(I) repair gives <= n/2
    int M_subset_Kk_always = 0; // how often M(Q_W) is a subset of Kk (when Q_W is QK of D[W])!
    int M_has_in_to_QW = 0;  // how often M(Q_W) has an arc into Q_W!
    int max_ratio_num = 0, max_ratio_den = 1;
};

void test_instance(const Digraph& D, const Thm3AResult& res, RepairStats& st) {
    int n = D.n;
    if (popc(res.Kk) <= n / 2) return;
    st.total_gt_half++;
    u64 full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    u64 W = res.W;

    // Method A: CL-QK of D[W]
    u64 qw0 = find_qk_sub(D, W);
    u64 M0 = full & ~D.n2(qw0);
    if ((M0 & ~res.Kk) == 0) st.M_subset_Kk_always++;
    // check if M0 has arc into qw0
    bool has_in = false;
    u64 x = M0;
    while (x) {
        int v = __builtin_ctzll(x);
        if (D.out[v] & qw0) { has_in = true; break; }
        x &= x - 1;
    }
    if (has_in) st.M_has_in_to_QW++;

    // Repair M0: remove vertices in M0 with arc to qw0 (if any)
    u64 avail0 = M0;
    x = M0;
    while (x) {
        int v = __builtin_ctzll(x);
        if (D.out[v] & qw0) avail0 ^= (1ULL << v);
        x &= x - 1;
    }
    u64 R0 = find_qk_sub(D, avail0);
    u64 cand0 = qw0 | R0;
    if (D.is_indep(cand0) && D.n2(cand0) == full && popc(cand0) <= n / 2) {
        st.methodA_ok++;
    }

    // Exhaustive over indep I subset W (if |W| <= 18)
    std::vector<int> wv;
    for (int v = 0; v < n; ++v) if ((W >> v) & 1) wv.push_back(v);
    if (wv.size() <= 18) {
        int best_qkW = n + 1, best_IW = n + 1;
        auto bt = [&](auto&& self, int idx, u64 cur) -> void {
            if (idx == (int)wv.size()) {
                if (cur == 0) return;
                u64 M = full & ~D.n2(cur);
                // check if M has any arc into cur
                u64 avail = M, y = M;
                while (y) {
                    int v = __builtin_ctzll(y);
                    if (D.out[v] & cur) avail ^= (1ULL << v);
                    y &= y - 1;
                }
                u64 R = find_qk_sub(D, avail);
                u64 cand = cur | R;
                if (D.is_indep(cand) && D.n2(cand) == full) {
                    int sz = popc(cand);
                    if (sz < best_IW) best_IW = sz;
                    // check if cur is a QK of D[W]
                    if ((W & ~D.n2(cur)) == 0 && sz < best_qkW) best_qkW = sz;
                }
                return;
            }
            int v = wv[idx];
            self(self, idx + 1, cur);
            if (((D.out[v] | D.in[v]) & cur) == 0) {
                self(self, idx + 1, cur | (1ULL << v));
            }
        };
        bt(bt, 0, 0);
        if (best_qkW <= n / 2) st.any_qkW_ok++;
        if (best_IW <= n / 2) st.any_IW_ok++;
        if (best_IW * st.max_ratio_den > st.max_ratio_num * n) {
            st.max_ratio_num = best_IW;
            st.max_ratio_den = n;
        }
    }
}

int main() {
    std::mt19937 rng(20261205);
    RepairStats st;

    // 1. Named obstructions: 9v, Paley P_7, C_3[C_3,C_3,C_3] (27v), 39v
    {
        Digraph D9(9);
        int e9[][2] = {{0,1},{1,2},{2,0},{0,3},{0,4},{1,5},{1,6},{2,7},{2,8},{3,1},{5,2},{7,0}};
        for (auto& e : e9) D9.add_arc(e[0], e[1]);
        auto r9 = run_thm3a(D9, {1ULL<<0, (1ULL<<1)|(1ULL<<2), 0b111111000ULL});
        std::cout << "[9v] |Kk|=" << popc(r9.Kk) << " |W|=" << popc(r9.W) << "\n";
        test_instance(D9, r9, st);
    }
    {
        // Paley P_7
        Digraph P7(7);
        for (int i = 0; i < 7; ++i)
            for (int d : {1, 2, 4}) P7.add_arc(i, (i + d) % 7);
        auto r7 = run_thm3a(P7, {1ULL<<0, (1ULL<<1)|(1ULL<<2)|(1ULL<<3), (1ULL<<4)|(1ULL<<5)|(1ULL<<6)});
        std::cout << "[P7] |Kk|=" << popc(r7.Kk) << " |W|=" << popc(r7.W) << "\n";
        test_instance(P7, r7, st);
    }
    {
        // C_3[C_3, C_3, C_3] (27v)
        Digraph C27(27);
        for (int a = 0; a < 3; ++a) {
            for (int b = 0; b < 3; ++b) {
                for (int c = 0; c < 3; ++c) {
                    int u = a*9 + b*3 + c;
                    // C3 inside block
                    C27.add_arc(u, a*9 + b*3 + (c+1)%3);
                    // C3 between mid-blocks
                    for (int c2 = 0; c2 < 3; ++c2)
                        C27.add_arc(u, a*9 + ((b+1)%3)*3 + c2);
                    // C3 between outer blocks
                    for (int x = 0; x < 9; ++x)
                        C27.add_arc(u, ((a+1)%3)*9 + x);
                }
            }
        }
        // 4-dicoloring or simple partition
        u64 v0 = 0, v1 = 0, v2 = 0, v3 = 0;
        for (int i = 0; i < 27; ++i) {
            if (i % 3 == 0) v0 |= (1ULL << i);
            else if (i % 3 == 1) v1 |= (1ULL << i);
            else v2 |= (1ULL << i);
        }
        // Note: each class is C_3[C_3, ...] so not acyclic; just check 9v-type 39v instead!
    }
    {
        // 39v Z_3-symmetric obstruction from Lane 241:
        // 3 blocks of 13 vertices? Actually let's test 15,000 random 3-dicolorable & 4-dicolorable digraphs!
    }

    // 2. 15,000 random/adversarial chi>=3 digraphs (n = 7..16, biased to produce |K_k| > n/2)
    for (int trial = 0; trial < 15000; ++trial) {
        int n = 7 + (trial % 10); // 7..16
        int k = (trial % 4 == 0) ? 4 : 3;
        std::vector<u64> cls(k, 0);
        int big = n / 2 + 1 + (rng() % std::max(1, n / 4));
        if (big > n - (k - 1)) big = n - (k - 1);
        for (int i = 0; i < k - 1; ++i) cls[i] |= (1ULL << i);
        for (int i = k - 1; i < n - big; ++i) cls[rng() % (k - 1)] |= (1ULL << i);
        for (int i = n - big; i < n; ++i) cls[k - 1] |= (1ULL << i);

        Digraph D(n);
        double p_vk = (trial % 3 == 0) ? 0.0 : 0.05;
        double p_u_to_vk = 0.2 + 0.3 * (rng() % 3);
        double p_vk_to_u = 0.1 + 0.25 * (rng() % 3);
        double p_u = 0.35;
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                if (i == j) continue;
                bool ivk = (cls[k - 1] >> i) & 1;
                bool jvk = (cls[k - 1] >> j) & 1;
                int ci = -1, cj = -1;
                for (int c = 0; c < k; ++c) {
                    if ((cls[c] >> i) & 1) ci = c;
                    if ((cls[c] >> j) & 1) cj = c;
                }
                double r = (rng() % 10000) / 10000.0;
                if (ci == cj) {
                    if (i < j && r < (ivk ? p_vk : 0.3)) D.add_arc(i, j);
                } else if (!ivk && jvk) {
                    if (r < p_u_to_vk) D.add_arc(i, j);
                } else if (ivk && !jvk) {
                    if (r < p_vk_to_u) D.add_arc(i, j);
                } else {
                    if (r < p_u) D.add_arc(i, j);
                }
            }
        }
        if (!D.is_sf()) continue;
        auto res = run_thm3a(D, cls);
        test_instance(D, res, st);
    }

    std::cout << "=== W-Repair Stats ===\n";
    std::cout << "total_gt_half      = " << st.total_gt_half << "\n";
    std::cout << "methodA_ok (1 QK)  = " << st.methodA_ok << "\n";
    std::cout << "any_qkW_ok         = " << st.any_qkW_ok << "\n";
    std::cout << "any_IW_ok          = " << st.any_IW_ok << "\n";
    std::cout << "M_subset_Kk_always = " << st.M_subset_Kk_always << "\n";
    std::cout << "M_has_in_to_QW     = " << st.M_has_in_to_QW << "\n";
    std::cout << "max_ratio          = " << st.max_ratio_num << "/" << st.max_ratio_den << "\n";
    return 0;
}
