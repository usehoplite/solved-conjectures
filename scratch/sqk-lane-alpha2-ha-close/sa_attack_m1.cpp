#include <bits/stdc++.h>
using namespace std;

static mt19937_64 rng(314159265121ULL);

struct Digraph {
    int n;
    uint32_t out[32], in[32], nonadj[32];
    void init(int n_) { n = n_; for (int i = 0; i < n; ++i) out[i] = in[i] = nonadj[i] = 0; }
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    void finalize() {
        uint32_t all = (1u << n) - 1;
        for (int i = 0; i < n; ++i) nonadj[i] = all & ~(out[i] | in[i] | (1u << i));
    }
    bool alpha_le_2() const {
        for (int u = 0; u < n; ++u) {
            uint32_t m = nonadj[u];
            while (m) { int v = __builtin_ctz(m); m &= m - 1; if (v > u && (nonadj[u] & nonadj[v])) return false; }
        }
        return true;
    }
    bool is_sc() const {
        uint32_t all = (1u << n) - 1, vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == all;
    }
};

struct QKInfo {
    uint32_t B[32];
    bool is_king[32], in_any_qk[32];
    vector<pair<int,int>> qks;
    vector<uint32_t> qk_cov;
};

QKInfo analyze(const Digraph& D) {
    QKInfo info;
    int n = D.n; uint32_t all = (1u << n) - 1;
    for (int u = 0; u < n; ++u) {
        uint32_t np = D.out[u] | (1u << u), npp = np, x = D.out[u];
        while (x) { int v = __builtin_ctz(x); x &= x - 1; npp |= D.out[v]; }
        info.B[u] = all & ~npp;
        info.is_king[u] = (info.B[u] == 0);
        info.in_any_qk[u] = info.is_king[u];
        if (info.is_king[u]) { info.qks.push_back({u, -1}); info.qk_cov.push_back(np); }
    }
    for (int u = 0; u < n; ++u) {
        uint32_t m = D.nonadj[u];
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if (v > u && (info.B[u] & info.B[v]) == 0) {
                info.in_any_qk[u] = info.in_any_qk[v] = true;
                info.qks.push_back({u, v});
                info.qk_cov.push_back(D.out[u] | (1u << u) | D.out[v] | (1u << v));
            }
        }
    }
    return info;
}

uint32_t kings_of(const Digraph& D, uint32_t S) {
    uint32_t K = 0, m = S;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        uint32_t np = (D.out[u] & S) | (1u << u), npp = np, x = D.out[u] & S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; npp |= (D.out[v] & S); }
        if ((S & ~npp) == 0) K |= (1u << u);
    }
    return K;
}

// For a fixed IS I with B(I) != empty and D[B(I)] semicomplete:
// Can we find w in Delta(V) such that:
//   I maximizes w(N+[I]) over all IS (at least >= 1/2), AND
//   for every Q intersecting B(I) (or K(B(I))), w(N+[Q]) < 1/2?
// Even simpler: test if there is ANY IS I with B(I) != 0, D[B(I)] semicomplete,
// AND NO vertex in K(B(I)) is in ANY QK (i.e. K(B(I)) <= S_0(D))!
// If K(B(I)) <= S_0(D), then we just need w such that I maximizes w(N+[I])!
// For that, set w uniform on N+[I] (wait: if we put weight 1/|N+[I]| on N+[I], does I maximize w(N+[I])?
// YES! Because w(N+[I]) = 1, the absolute maximum possible!!
// Wait: if some OTHER IS J also has N+[I] <= N+[J], we only need I to be maximal among those with N+[I] <= N+[J],
// which means maximizing |N+[I]|! If NO IS J has N+[J] strictly containing N+[I], then setting w uniform on N+[I]
// GUARANTEES I IS THE UNIQUE MAXIMIZER OF (w(N+[I]), |N+[I]|)!!

int main() {
    // Check directly: can an alpha<=2 digraph have a non-QK IS I whose N+[I] is inclusion-maximal among all ISs,
    // AND every k in K(B(I)) has Phi_w(k) < 1/2 for w = uniform on N+[I]?!
    // Even stronger: check if K(B(I)) <= S_0(D) is POSSIBLE!
    long long found_M1_fail = 0, found_M2_fail = 0, found_KB_in_S0 = 0;

    for (int n : {7, 8, 9, 10, 11, 12}) {
        for (int trial = 0; trial < 40000; ++trial) {
            Digraph D; D.init(n);
            int n1 = n / 2;
            bool cb = (trial % 2 == 0);
            if (cb) {
                for (int i = 0; i < n1; ++i) for (int j = i + 1; j < n1; ++j) if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                for (int i = n1; i < n; ++i) for (int j = i + 1; j < n; ++j) if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                for (int i = 0; i < n1; ++i) for (int j = n1; j < n; ++j) {
                    if (rng() % 3 == 0) continue;
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }
            } else {
                vector<pair<int,int>> pairs;
                for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
                shuffle(pairs.begin(), pairs.end(), rng);
                uint32_t nonadj[32] = {0};
                for (auto [u, v] : pairs) {
                    if ((nonadj[u] & nonadj[v]) == 0 && (rng() % 3 == 0)) { nonadj[u] |= (1u<<v); nonadj[v] |= (1u<<u); }
                    else { if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u); }
                }
            }
            D.finalize();
            QKInfo info = analyze(D);

            // Collect all IS (singletons + non-edges)
            vector<pair<uint32_t, uint32_t>> is_list; // (cov, B)
            for (int u = 0; u < n; ++u) is_list.push_back({D.out[u] | (1u << u), info.B[u]});
            for (int u = 0; u < n; ++u) {
                uint32_t m = D.nonadj[u];
                while (m) {
                    int v = __builtin_ctz(m); m &= m - 1;
                    if (v > u) is_list.push_back({D.out[u] | (1u << u) | D.out[v] | (1u << v), info.B[u] & info.B[v]});
                }
            }

            // Check each non-QK IS whose cov is inclusion-maximal among all ISs
            for (size_t idx = 0; idx < is_list.size(); ++idx) {
                uint32_t cov = is_list[idx].first, Bmask = is_list[idx].second;
                if (Bmask == 0) continue;
                bool strict_sup = false;
                for (size_t j = 0; j < is_list.size(); ++j) {
                    if ((is_list[j].first & cov) == cov && is_list[j].first != cov) { strict_sup = true; break; }
                }
                if (strict_sup) continue;
                // Now w = uniform on cov makes idx a maximizer of (w(N+[I]), |N+[I]|)!
                uint32_t KB = kings_of(D, Bmask);
                // Check if KB <= S_0
                bool kb_s0 = true;
                for (int x = 0; x < n; ++x) if ((KB & (1u << x)) && info.in_any_qk[x]) { kb_s0 = false; break; }
                if (kb_s0) {
                    found_KB_in_S0++;
                    if (found_KB_in_S0 == 1) {
                        cout << "FOUND KB <= S0 AT n=" << n << " sc=" << D.is_sc() << " cov=" << cov << " B=" << Bmask << " KB=" << KB << "\n";
                        for (int u = 0; u < n; ++u) {
                            cout << "  " << u << ":";
                            for (int v = 0; v < n; ++v) if (D.out[u] & (1u << v)) cout << " " << v;
                            cout << "\n";
                        }
                    }
                }
                // Check M1 & M2 on w = uniform on cov
                int sz = __builtin_popcount(cov);
                int best_m1 = 0, best_m2 = 0;
                for (size_t qi = 0; qi < info.qks.size(); ++qi) {
                    int u = info.qks[qi].first, v = info.qks[qi].second;
                    int hit_cnt = __builtin_popcount(info.qk_cov[qi] & cov);
                    if ((KB & (1u << u)) || (v != -1 && (KB & (1u << v)))) best_m1 = max(best_m1, hit_cnt);
                    if ((Bmask & (1u << u)) || (v != -1 && (Bmask & (1u << v)))) best_m2 = max(best_m2, hit_cnt);
                }
                if (2 * best_m1 < sz) found_M1_fail++;
                if (2 * best_m2 < sz) found_M2_fail++;
            }
        }
    }
    cout << "Summary: KB_in_S0=" << found_KB_in_S0 << " M1_fail=" << found_M1_fail << " M2_fail=" << found_M2_fail << "\n";
    return 0;
}
