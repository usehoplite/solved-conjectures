#include <iostream>
#include <vector>
#include <cstdint>
#include <random>
#include <algorithm>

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
        while (x) { int v = __builtin_ctzll(x); m |= out[v]; x &= x - 1; }
        return m;
    }
    u64 n2(u64 Q) const {
        u64 m1 = n1(Q), m2 = m1, x = m1 ^ Q;
        while (x) { int v = __builtin_ctzll(x); m2 |= out[v]; x &= x - 1; }
        return m2;
    }
    bool is_indep(u64 Q) const {
        u64 x = Q;
        while (x) { int v = __builtin_ctzll(x); if (out[v] & Q) return false; x &= x - 1; }
        return true;
    }
    bool is_sf() const {
        for (int v = 0; v < n; ++v) if (in[v] == 0) return false;
        return true;
    }
    bool is_sf_sub(u64 sub) const {
        u64 x = sub;
        while (x) {
            int v = __builtin_ctzll(x);
            if ((in[v] & sub) == 0) return false;
            x &= x - 1;
        }
        return true;
    }
    u64 source_kernel_dag(u64 mask) const {
        u64 rem = mask, K = 0;
        while (rem) {
            u64 srcs = 0, x = rem;
            while (x) { int v = __builtin_ctzll(x); if ((in[v] & rem) == 0) srcs |= (1ULL << v); x &= x - 1; }
            K |= srcs;
            rem &= ~n1(srcs);
        }
        return K;
    }
};

struct Thm3AResult { u64 Kk, W, Vk; std::vector<u64> V; int steps; };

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
        while (x) { int v = __builtin_ctzll(x); if ((D.in[v] & X) == 0) P |= (1ULL << v); x &= x - 1; }
        if (P == 0) return {Kk, U | (X & ~Kk), Vk, V, steps};
        std::vector<u64> S(k - 1, 0);
        u64 S_acc = 0;
        for (int i = 0; i < k - 1; ++i) {
            u64 y = V[i];
            while (y) {
                int v = __builtin_ctzll(y);
                if (((D.in[v] & (Vk | S_acc)) & ~P) == 0) S[i] |= (1ULL << v);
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

// Run Theorem B on a 2-dicolorable SF subdigraph D[W] with 2-dicoloring (A, B)
std::pair<u64, u64> run_thmB_sub(const Digraph& D, u64 A, u64 B) {
    // CIC init inside W = A | B
    bool changed = true;
    while (changed) {
        changed = false;
        u64 x = A;
        while (x) {
            int v = __builtin_ctzll(x);
            if ((D.in[v] & B) == 0) { A ^= (1ULL << v); B |= (1ULL << v); changed = true; }
            x &= x - 1;
        }
    }
    while (true) {
        u64 K2 = D.source_kernel_dag(B);
        u64 X = B & ~D.n1(A);
        u64 P = 0, x = K2 & X;
        while (x) { int v = __builtin_ctzll(x); if ((D.in[v] & X) == 0) P |= (1ULL << v); x &= x - 1; }
        if (P == 0) {
            u64 Q1 = K2;
            u64 Q2 = D.source_kernel_dag(A | (X & ~K2));
            return {Q1, Q2};
        }
        u64 S = 0, y = A;
        while (y) {
            int v = __builtin_ctzll(y);
            if (((D.in[v] & B) & ~P) == 0) S |= (1ULL << v);
            y &= y - 1;
        }
        A = (A & ~S) | P;
        B = (B & ~P) | S;
    }
}

u64 find_qk_sub(const Digraph& D, u64 sub) {
    if (sub == 0) return 0;
    int v = __builtin_ctzll(sub);
    u64 rem = sub & ~((1ULL << v) | D.out[v]);
    u64 R = find_qk_sub(D, rem);
    if ((D.in[v] & R) == 0) R |= (1ULL << v);
    return R;
}

int main() {
    std::mt19937 rng(20261205);
    int total_k3_gt = 0, sf_W = 0, non_sf_W = 0;
    int thm61_disj_ok = 0;
    int thm61_clean_repair = 0; // smaller i has M_i cap N^-(Q_W^i) == 0
    int thm61_either_clean = 0; // either i has clean repair <= n/2
    int thm61_blocked = 0;      // smaller i had arc M_i -> Q_W^i!

    for (int trial = 0; trial < 15000; ++trial) {
        int n = 7 + (trial % 10);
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
                int ci = -1, cj = -1;
                for (int c = 0; c < k; ++c) {
                    if ((cls[c] >> i) & 1) ci = c;
                    if ((cls[c] >> j) & 1) cj = c;
                }
                bool ivk = (ci == k - 1), jvk = (cj == k - 1);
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
        if (popc(res.Kk) <= n / 2) continue;
        u64 full = (1ULL << n) - 1ULL;

        // Print the 1 failure from earlier if found!
        if (k == 3) {
            total_k3_gt++;
            u64 W = res.W;
            if (D.is_sf_sub(W)) {
                sf_W++;
                // 2-dicoloring of D[W]: (V[0], V[1] | (X \ Kk)) — wait: is V[1] | (X\Kk) acyclic?
                // Every v in X \ Kk has NO in-neighbor in U = V[0]|V[1], so adding X\Kk to V[1] is acyclic!
                u64 A = res.V[0];
                u64 B = res.V[1] | (W & ~(res.V[0] | res.V[1]));
                auto [Q1, Q2] = run_thmB_sub(D, A, B);
                u64 M1 = full & ~D.n2(Q1);
                u64 M2 = full & ~D.n2(Q2);
                if ((M1 & M2) == 0 && (Q1 & Q2) == 0 && std::min(popc(Q1|M1), popc(Q2|M2)) <= n / 2) {
                    thm61_disj_ok++;
                }
                // check clean repair (no arc M_i -> Q_i)
                auto check_clean = [&](u64 Q, u64 M) -> bool {
                    u64 x = M;
                    while (x) { int v = __builtin_ctzll(x); if (D.out[v] & Q) return false; x &= x - 1; }
                    return true;
                };
                bool c1 = check_clean(Q1, M1), c2 = check_clean(Q2, M2);
                int s1 = popc(Q1) + popc(M1), s2 = popc(Q2) + popc(M2);
                bool smaller_clean = (s1 <= s2) ? c1 : c2;
                if (smaller_clean) thm61_clean_repair++;
                else thm61_blocked++;
                if ((c1 && s1 <= n/2) || (c2 && s2 <= n/2)) thm61_either_clean++;
            } else {
                non_sf_W++;
            }
        }
    }

    std::cout << "=== Theorem 6.1 Stats (k=3, |K_3| > n/2) ===\n";
    std::cout << "total_k3_gt        = " << total_k3_gt << "\n";
    std::cout << "sf_W               = " << sf_W << " (non_sf_W = " << non_sf_W << ")\n";
    std::cout << "thm61_disj_ok      = " << thm61_disj_ok << "/" << sf_W << "\n";
    std::cout << "thm61_clean_repair = " << thm61_clean_repair << "/" << sf_W << "\n";
    std::cout << "thm61_either_clean = " << thm61_either_clean << "/" << sf_W << "\n";
    std::cout << "thm61_blocked      = " << thm61_blocked << "/" << sf_W << "\n";
    return 0;
}
