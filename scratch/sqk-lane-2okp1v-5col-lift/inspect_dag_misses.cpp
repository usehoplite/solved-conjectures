#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t Nplus(uint32_t S) const {
        uint32_t res = 0;
        for (uint32_t m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    bool is_source_free(uint32_t sub) const {
        for (uint32_t m = sub; m; m &= m - 1) if ((in[__builtin_ctz(m)] & sub) == 0) return false;
        return true;
    }
    bool is_indep(uint32_t Q) const { return (Nplus(Q) & Q) == 0; }
    bool is_qk(uint32_t Q) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        if (!is_indep(Q)) return false;
        uint32_t d1 = Q | Nplus(Q);
        uint32_t d2 = d1 | Nplus(d1);
        return (d2 & all) == all;
    }
};

bool find_ok_bt(const Digraph& D, uint32_t rem, uint32_t& K) {
    if (rem == 0) return true;
    while (true) {
        uint32_t forced = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) forced |= (1u << v);
        }
        if (!forced) break;
        if (!D.is_indep(K | forced)) return false;
        K |= forced;
        rem &= ~(forced | D.Nplus(forced));
        if (rem == 0) return true;
    }
    int best = -1, best_d = 100;
    for (uint32_t m = rem; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        int d = __builtin_popcount(D.in[v] & rem);
        if (d < best_d) { best_d = d; best = v; }
    }
    if ((D.out[best] & K) == 0 && (D.in[best] & K) == 0) {
        uint32_t K2 = K | (1u << best);
        if (find_ok_bt(D, rem & ~((1u << best) | D.out[best]), K2)) { K = K2; return true; }
    }
    for (uint32_t m = D.in[best] & rem; m; m &= m - 1) {
        int u = __builtin_ctz(m);
        if ((D.out[u] & K) == 0 && (D.in[u] & K) == 0) {
            uint32_t K2 = K | (1u << u);
            if (find_ok_bt(D, rem & ~((1u << u) | D.out[u]), K2)) { K = K2; return true; }
        }
    }
    return false;
}
uint32_t get_ok(const Digraph& D, uint32_t sub) { uint32_t K=0; assert(find_ok_bt(D,sub,K)); return K; }

pair<uint32_t, uint32_t> construct_2okp_IS(const Digraph& D, uint32_t A1, uint32_t A2, uint32_t I) {
    uint32_t X = A2 & ~D.Nplus(A1);
    uint32_t tA1 = A1 | X, tA2 = A2 & ~X;
    uint32_t U = tA1 & ~D.Nplus(tA2);
    uint32_t R1 = 0;
    for (uint32_t m = I; m; m &= m - 1) {
        int r = __builtin_ctz(m);
        if ((D.in[r] & (U | tA2)) == 0) R1 |= (1u << r);
    }
    uint32_t KU = get_ok(D, U & ~D.Nplus(R1));
    uint32_t KW = get_ok(D, tA2 & ~(D.Nplus(R1) | D.Nplus(KU)));
    uint32_t Q1 = R1 | KU | KW;
    uint32_t B1ss = tA1 & ~KU;
    uint32_t Y0ss = tA2 & ~D.Nplus(B1ss);
    uint32_t R2 = 0;
    for (uint32_t m = I & ~R1; m; m &= m - 1) {
        int r = __builtin_ctz(m);
        if ((D.in[r] & (Y0ss | B1ss)) == 0) R2 |= (1u << r);
    }
    uint32_t KY0 = get_ok(D, Y0ss & ~D.Nplus(R2));
    uint32_t KB1 = get_ok(D, B1ss & ~(D.Nplus(R2) | D.Nplus(KY0)));
    uint32_t Q2 = R2 | KY0 | KB1;
    return {Q1, Q2};
}

int main() {
    mt19937 rng(1234567);
    int printed = 0;
    for (int trial = 0; trial < 300000 && printed < 3; trial++) {
        int n1 = 2 + rng() % 5;
        int n2 = 2 + rng() % 5;
        int n = n1 + n2 + 1;
        int r = n - 1;
        bool acyc = (trial % 2 == 0);
        double p = 0.08 + 0.42 * (rng() % 100) / 100.0;
        Digraph D(n);
        int c1a = n1 / 2, c2a = n2 / 2;
        auto ok_arc = [&](int u, int v) {
            if (u == v) return false;
            if (u < n1 && v < n1) return acyc ? (u < v) : ((u < c1a) != (v < c1a));
            if (u >= n1 && u < r && v >= n1 && v < r) return acyc ? (u < v) : ((u - n1 < c2a) != (v - n1 < c2a));
            return true;
        };
        uniform_real_distribution<double> U01(0.0, 1.0);
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (ok_arc(u, v) && U01(rng) < p) D.add_arc(u, v);
        for (int u = 0; u < r; u++) D.del_arc(u, 0);
        D.add_arc(r, 0);
        uint32_t all = (1u << n) - 1u;
        for (int v = 0; v < n; v++) if ((D.in[v] & all) == 0) {
            vector<int> cs;
            for (int u = 0; u < n; u++) if (ok_arc(u, v)) cs.push_back(u);
            D.add_arc(cs[rng() % cs.size()], v);
        }
        uint32_t A1 = (1u << n1) - 1u;
        uint32_t A2 = ((1u << n2) - 1u) << n1;
        if (!D.is_source_free(all) || D.is_source_free(A1 | A2)) continue;
        int lim = n / 2;
        uint32_t I = 1u << r;
        bool ok = false;
        for (int sw = 0; sw < 2; sw++) {
            auto [Q1, Q2] = construct_2okp_IS(D, sw?A2:A1, sw?A1:A2, I);
            if (D.is_qk(Q1) && __builtin_popcount(Q1) <= lim) ok = true;
            if (D.is_qk(Q2) && __builtin_popcount(Q2) <= lim) ok = true;
            uint32_t Qd = I | (Q2 & ~D.out[r]);
            if (D.is_qk(Qd) && __builtin_popcount(Qd) <= lim) ok = true;
        }
        if (!ok) {
            printed++;
            cout << "DAG MISS #" << printed << ": n=" << n << " n1=" << n1 << " n2=" << n2 << " acyc=" << acyc << "\n";
            for (int u = 0; u < n; u++) {
                cout << "  " << u << " -> ";
                for (int v = 0; v < n; v++) if (D.has_arc(u, v)) cout << v << " ";
                cout << "\n";
            }
            for (int sw = 0; sw < 2; sw++) {
                auto [Q1, Q2] = construct_2okp_IS(D, sw?A2:A1, sw?A1:A2, I);
                uint32_t Qd = I | (Q2 & ~D.out[r]);
                uint32_t d1 = Qd | D.Nplus(Qd), d2 = d1 | D.Nplus(d1);
                cout << "  sw=" << sw << " Q1=" << bitset<12>(Q1) << "(" << __builtin_popcount(Q1)
                     << ") Q2=" << bitset<12>(Q2) << "(" << __builtin_popcount(Q2)
                     << ") Qd=" << bitset<12>(Qd) << " missed_by_Qd=" << bitset<12>(all & ~d2) << "\n";
            }
        }
    }
    return 0;
}
