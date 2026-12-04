#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n,0), in(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    uint32_t reach2_mask(uint32_t Q) const {
        uint32_t r = Q, m = Q;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= out[u]; }
        uint32_t r2 = r;
        m = r & ~Q;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; r2 |= out[u]; }
        return r2;
    }
    bool is_indep(uint32_t Q) const {
        uint32_t m = Q;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; if (out[u] & Q) return false; }
        return true;
    }
    bool is_qk(uint32_t Q) const {
        return is_indep(Q) && reach2_mask(Q) == ((1u << n) - 1);
    }
    uint32_t dag_ok(uint32_t mask) const {
        uint32_t rem = mask, K = 0;
        while (rem) {
            int s = -1;
            for (uint32_t m = rem; m; m &= m - 1) {
                int u = __builtin_ctz(m);
                if ((in[u] & rem) == 0) { s = u; break; }
            }
            if (s == -1) return 0;
            K |= (1u << s);
            rem &= ~((1u << s) | out[s]);
        }
        return K;
    }
    // Lemma 2.2a on 2-acyclic induced subdigraph M (A1=even, A2=odd)
    // mode=0: avoid avoid_mask; mode=1: prefer hit_mask
    uint32_t lemma22a(uint32_t M, uint32_t pref_mask, bool prefer_hit) const {
        uint32_t rem = M, Q = 0;
        while (rem) {
            uint32_t srcs = 0;
            for (uint32_t m = rem; m; m &= m - 1) {
                int u = __builtin_ctz(m);
                if ((in[u] & rem) == 0) srcs |= (1u << u);
            }
            if (srcs == 0) {
                // rem is source-free 2-acyclic! Get two disjoint QKs via OK-shift + DFS
                uint32_t A1 = 0, A2 = 0;
                for (uint32_t m = rem; m; m &= m - 1) {
                    int u = __builtin_ctz(m);
                    if (u % 2 == 0) A1 |= (1u << u); else A2 |= (1u << u);
                }
                auto ok_shift = [&](uint32_t X, uint32_t Y) -> uint32_t {
                    uint32_t kx = dag_ok(X);
                    uint32_t npx = kx;
                    for (uint32_t m = kx; m; m &= m - 1) npx |= out[__builtin_ctz(m)];
                    uint32_t ky = dag_ok(Y & ~npx);
                    uint32_t npy = 0;
                    for (uint32_t m = ky; m; m &= m - 1) npy |= out[__builtin_ctz(m)];
                    return (kx & ~npy) | ky;
                };
                uint32_t q1 = ok_shift(A1, A2);
                uint32_t q2 = ok_shift(A2, A1);
                // Pick best of q1, q2 (or find disjoint q2 if needed)
                int sz1 = __builtin_popcount(q1), sz2 = __builtin_popcount(q2);
                bool h1 = (q1 & pref_mask) != 0, h2 = (q2 & pref_mask) != 0;
                int lim = __builtin_popcount(rem) / 2;
                uint32_t pick = (sz1 <= sz2 ? q1 : q2);
                if (prefer_hit) {
                    if (h1 && sz1 <= lim) pick = q1;
                    else if (h2 && sz2 <= lim) pick = q2;
                } else {
                    if (!h1 && sz1 <= lim) pick = q1;
                    else if (!h2 && sz2 <= lim) pick = q2;
                }
                Q |= pick;
                break;
            }
            int iso = -1, noniso = -1, noniso_pref = -1;
            for (uint32_t m = srcs; m; m &= m - 1) {
                int u = __builtin_ctz(m);
                if ((out[u] & rem) == 0) iso = u;
                else {
                    noniso = u;
                    bool in_p = (pref_mask >> u) & 1;
                    if ((prefer_hit && in_p) || (!prefer_hit && !in_p)) noniso_pref = u;
                }
            }
            if (iso != -1) {
                rem &= ~(1u << iso);
            } else {
                int s = (noniso_pref != -1 ? noniso_pref : noniso);
                Q |= (1u << s);
                rem &= ~((1u << s) | out[s]);
            }
        }
        return Q;
    }
};

int main() {
    mt19937 rng(777);
    int tested = 0, c1_pass = 0, c2_pass = 0, both_fail = 0;
    for (int trial = 0; trial < 30000; trial++) {
        int n = 6 + (rng() % 8);
        Digraph D(n);
        int x = n - 1;
        double p = 0.2 + 0.5 * (rng() % 100) / 100.0;
        bool allow_digons = (rng() & 1);
        for (int i = 0; i < x; i++) {
            for (int j = i + 1; j < x; j++) {
                if ((i % 2) == (j % 2)) {
                    if ((rng() % 1000) / 1000.0 < p) D.add_arc(i, j);
                } else {
                    if ((rng() % 1000) / 1000.0 < p) D.add_arc(i, j);
                    if (allow_digons && (rng() % 1000) / 1000.0 < p * 0.4) D.add_arc(j, i);
                    else if (!((D.out[i] >> j) & 1) && (rng() % 1000) / 1000.0 < p) D.add_arc(j, i);
                }
            }
        }
        uint32_t H = (1u << x) - 1;
        int src_cnt = 0;
        for (int i = 0; i < x; i++) {
            if ((D.in[i] & H) == 0) { D.add_arc(x, i); src_cnt++; }
            else {
                if ((rng() % 100) < 25) D.add_arc(x, i);
                if ((rng() % 100) < 35) D.add_arc(i, x);
            }
        }
        if (src_cnt == 0) continue;
        if (D.in[x] == 0) D.add_arc(rng() % x, x);
        if (!D.is_sf()) continue;
        tested++;

        uint32_t Npx = (1u << x) | D.out[x];
        uint32_t R = ((1u << n) - 1) & ~Npx;

        // Construction 2: Lemma 2.2a on R avoiding N^-(x)
        uint32_t QR = D.lemma22a(R, D.in[x], false);
        bool ok2 = false;
        if ((QR & D.in[x]) == 0) ok2 = D.is_qk(QR | (1u << x)) && (__builtin_popcount(QR | (1u << x)) <= n / 2);
        else ok2 = D.is_qk(QR) && (__builtin_popcount(QR) <= n / 2);
        if (ok2) c2_pass++;

        // Construction 1: Lemma 2.2a on H preferring N^-(x)
        uint32_t QH = D.lemma22a(H, D.in[x], true);
        bool ok1 = D.is_qk(QH) && (__builtin_popcount(QH) <= n / 2);
        if (ok1) c1_pass++;

        if (!ok1 && !ok2) {
            both_fail++;
            if (both_fail <= 3) {
                cout << "BOTH FAIL example n=" << n << ", |R|=" << __builtin_popcount(R)
                     << ", |N^-(x)|=" << __builtin_popcount(D.in[x])
                     << ", |N^+(x)|=" << __builtin_popcount(D.out[x]) << "\n";
            }
        }
    }
    cout << "Almost-2-OKP Case 2 tested=" << tested
         << ", C1_pass=" << c1_pass << ", C2_pass=" << c2_pass
         << ", BOTH_fail=" << both_fail << "\n";
    return 0;
}
