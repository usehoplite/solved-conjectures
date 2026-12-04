#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using u64 = uint64_t;
static inline int popc(u64 x) { return __builtin_popcountll(x); }
static inline int ctz(u64 x) { return __builtin_ctzll(x); }

struct Digraph {
    int n = 0;
    std::vector<u64> out, inn;
    Digraph(int n_) : n(n_), out(n_, 0), inn(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); inn[v] |= (1ULL << u); } }
    u64 all_mask() const { return (1ULL << n) - 1ULL; }
};

u64 reach2_set(const Digraph& D, u64 I) {
    u64 cov = I, o1 = 0, t = I;
    while (t) { int u = ctz(t); t &= t - 1; o1 |= D.out[u]; }
    cov |= o1; t = o1;
    while (t) { int u = ctz(t); t &= t - 1; cov |= D.out[u]; }
    return cov;
}

bool is_qk(const Digraph& D, u64 Q) {
    u64 t = Q;
    while (t) { int u = ctz(t); t &= t - 1; if (D.out[u] & Q) return false; }
    return reach2_set(D, Q) == D.all_mask();
}

void enum_qks_induced(const Digraph& D, u64 S, std::vector<u64>& out_qks, int cap = 512) {
    std::vector<int> verts;
    u64 t = S;
    while (t) { int v = ctz(t); t &= t - 1; verts.push_back(v); }
    int k = (int)verts.size();
    std::vector<u64> r2(k, 0), adj(k, 0);
    for (int i = 0; i < k; ++i) {
        int u = verts[i];
        u64 o = D.out[u] & S, r = (1ULL << u) | o, o2 = o;
        while (o2) { int v = ctz(o2); o2 &= o2 - 1; r |= (D.out[v] & S); }
        r2[i] = r; adj[i] = (1ULL << u) | (D.out[u] & S) | (D.inn[u] & S);
    }
    auto dfs = [&](auto&& self, int idx, u64 cur, u64 cov, u64 avail) -> void {
        if ((int)out_qks.size() >= cap) return;
        if (cov == S) { out_qks.push_back(cur); return; }
        if (idx >= k) return;
        u64 mc = cov;
        for (int j = idx; j < k; ++j) if (avail & (1ULL << verts[j])) mc |= r2[j];
        if (mc != S) return;
        int u = verts[idx];
        if (avail & (1ULL << u)) self(self, idx + 1, cur | (1ULL << u), cov | r2[idx], avail & ~adj[idx]);
        self(self, idx + 1, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, S);
}

// Rule A: Does there ALWAYS exist a QK Q_B of D[B] such that Q_B u U_2 (where U_2 = K \ N^{<=2}[Q_B])
//         — wait, what if U_2 has arcs to Q_B? Try deleting Q_B \cap N^+(U_2) or checking if Q_B itself is a QK or Q_B u (U_2 with no arc to Q_B)!
// Rule B: Does there ALWAYS exist a SINGLE vertex b in B (with d^+_{D[B]}(b) >= 1) such that
//         Q = {b} u (K \ N^{<=2}_D[b] ... wait, independent!) or a QK containing ONLY 1 vertex of B?!
// Rule C: Does there ALWAYS exist an independent set S subset B with N^+_{D[B]}(S) != empty
//         such that S u (K \ N^{<=2}_D[S]) is a QK of size <= k-1?
// Rule D: Starting from Q = K, if we take ANY minimal QK of D[B] and greedily add uncovered K?

int main() {
    std::mt19937_64 rng(123456);
    for (int k : {3, 4, 5, 6}) {
        int n = 2 * k;
        u64 Bmask = ((1ULL << k) - 1ULL) << k;
        u64 Kmask = (1ULL << k) - 1ULL;
        int trials = 3000;
        int fail_1B = 0;        // No QK of size <= k-1 with |Q cap B| == 1
        int fail_anyQB_u2 = 0;  // For all Q_B in Q(D[B]), Q_B u (U2) is not a QK of size <= k-1
        int fail_anyS_u2 = 0;   // For all indep S subset B (nonempty), S u U2 is not a QK of size <= k-1
        int fail_allQB_lift = 0;// For all Q_B in Q(D[B]), CL-lift(Q_B) has size == k
        int fail_strict_all = 0;// gamma_QK >= k

        for (int tr = 0; tr < trials; ++tr) {
            Digraph D(n);
            for (int i = 0; i < k; ++i) D.add_arc(i, k + i);
            double pB = 0.05 + 0.30 * ((tr % 5) / 4.0);
            int ba = 0;
            for (int i = 0; i < k; ++i) for (int j = 0; j < k; ++j) if (i != j) {
                if (std::uniform_real_distribution<double>(0, 1)(rng) < pB) { D.add_arc(k + i, k + j); ba++; }
            }
            if (ba == 0) { int i = rng() % k, j = (i + 1 + rng() % (k - 1)) % k; D.add_arc(k + i, k + j); }
            double pBK = 0.05 + 0.30 * (((tr / 5) % 5) / 4.0);
            for (int i = 0; i < k; ++i) for (int j = 0; j < k; ++j) {
                if (std::uniform_real_distribution<double>(0, 1)(rng) < pBK) D.add_arc(k + i, j);
            }
            for (int i = 0; i < k; ++i) if (D.inn[i] == 0) D.add_arc(k + (rng() % k), i);

            std::vector<u64> all_qks;
            enum_qks_induced(D, D.all_mask(), all_qks, 5000);
            bool has_small = false, has_1B = false;
            for (u64 Q : all_qks) {
                if (popc(Q) <= k - 1) {
                    has_small = true;
                    if (popc(Q & Bmask) == 1) has_1B = true;
                }
            }
            if (!has_small) fail_strict_all++;
            if (!has_1B) fail_1B++;

            // Test Rule A: Q_B in Q(D[B]) -> Q = Q_B u (K \ N^{<=2}[Q_B])
            std::vector<u64> qbs;
            enum_qks_induced(D, Bmask, qbs, 500);
            bool ok_qb_u2 = false;
            for (u64 QB : qbs) {
                u64 cov = reach2_set(D, QB);
                u64 U2 = Kmask & ~cov;
                u64 cand = QB | U2;
                if (popc(cand) <= k - 1 && is_qk(D, cand)) { ok_qb_u2 = true; break; }
            }
            if (!ok_qb_u2) fail_anyQB_u2++;

            // Test Rule C: S subset B independent -> S u (K \ N^{<=2}[S])
            bool ok_S = false;
            for (u64 Q : all_qks) {
                if (popc(Q) <= k - 1) {
                    u64 S = Q & Bmask;
                    u64 cov = reach2_set(D, S);
                    u64 U2 = Kmask & ~cov;
                    if (Q == (S | U2)) { ok_S = true; break; }
                }
            }
            if (!ok_S) fail_anyS_u2++;
        }
        std::cout << "k=" << k << ": fail_strict=" << fail_strict_all
                  << " fail_1B=" << fail_1B
                  << " fail_anyQB_u2=" << fail_anyQB_u2
                  << " fail_anyS_u2=" << fail_anyS_u2 << "\n";
    }
    return 0;
}
