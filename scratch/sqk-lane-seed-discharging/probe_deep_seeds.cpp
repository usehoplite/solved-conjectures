#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using namespace std;

static constexpr int MAXN = 24;

struct Digraph {
    int n;
    uint32_t out[MAXN];
    uint32_t in[MAXN];

    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < MAXN; ++i) out[i] = in[i] = 0;
    }

    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    inline uint32_t all_mask() const { return (n == 32) ? ~0u : ((1u << n) - 1u); }

    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; ++i) if (out[i] & in[i]) return false;
        return true;
    }
    bool is_strongly_connected() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != all_mask()) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == all_mask();
    }
    bool has_strong_indom() const {
        for (int u = 0; u < n; ++u) {
            uint32_t m = out[u];
            while (m) {
                int v = __builtin_ctz(m); m &= m - 1;
                if ((in[u] & ~in[v]) == 0) return true;
            }
        }
        return false;
    }
    inline uint32_t out_set(uint32_t S) const {
        uint32_t r = 0;
        while (S) { int u = __builtin_ctz(S); S &= S - 1; r |= out[u]; }
        return r;
    }
    inline uint32_t in_set(uint32_t S) const {
        uint32_t r = 0;
        while (S) { int u = __builtin_ctz(S); S &= S - 1; r |= in[u]; }
        return r;
    }
    inline uint32_t reach2(uint32_t S) const {
        uint32_t o1 = out_set(S);
        return S | o1 | out_set(o1);
    }
    inline bool is_unblocked(uint32_t S) const {
        return (in_set(S) & ~reach2(S)) == 0;
    }

    pair<int, int> compute_deficits(uint32_t S) const {
        uint32_t ALL = all_mask();
        uint32_t oS = out_set(S);
        uint32_t iS = in_set(S);
        uint32_t r2 = S | oS | out_set(oS);
        uint32_t X = S | oS | iS;
        uint32_t J = ALL & ~X;

        uint32_t U = 0, m = J;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((in[v] & J) == 0 && !((r2 >> v) & 1u)) U |= (1u << v);
        }
        uint32_t A = out_set(U) & J;
        uint32_t F = J & ~(U | A);
        uint32_t I = 0; m = F;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if (((out[v] | in[v]) & F) == 0) I |= (1u << v);
        }
        int delta = 2 * __builtin_popcount(S) - __builtin_popcount(X)
                  + __builtin_popcount(U) - __builtin_popcount(A) - __builtin_popcount(I);

        int p_cnt = __builtin_popcount(S) + __builtin_popcount(U);
        uint32_t H = F & ~I;
        while (H) {
            bool rem = true;
            while (rem && H) {
                rem = false;
                uint32_t hm = H;
                while (hm) {
                    int v = __builtin_ctz(hm); hm &= hm - 1;
                    if (((out[v] | in[v]) & H) == 0) { H &= ~(1u << v); rem = true; }
                }
            }
            if (!H) break;
            int best_b = -1, best_deg = -1;
            uint32_t hm = H;
            while (hm) {
                int v = __builtin_ctz(hm); hm &= hm - 1;
                if ((in[v] & H) == 0) {
                    int deg = __builtin_popcount(out[v] & H);
                    if (deg > best_deg) { best_deg = deg; best_b = v; }
                }
            }
            if (best_b == -1) break;
            p_cnt++;
            H &= ~((1u << best_b) | (out[best_b] & H));
        }
        int delta_star = 2 * p_cnt - (n - __builtin_popcount(H));
        return {delta, delta_star};
    }

    string to_edge_string() const {
        string s = "[";
        bool first = true;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (has_arc(u, v)) {
                    if (!first) s += ",";
                    first = false;
                    s += "(" + to_string(u) + "," + to_string(v) + ")";
                }
        return s + "]";
    }
};

// G_k: a=0, b=1, c=2, d=3, x=4, u_1..u_k = 5..4+k
Digraph make_Gk(int k) {
    Digraph D(5 + k);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    D.add_arc(3, 4); D.add_arc(4, 0); D.add_arc(4, 2);
    for (int i = 0; i < k; ++i) {
        D.add_arc(0, 5 + i);
        D.add_arc(5 + i, 3);
    }
    return D;
}

// H_k(L): a=0, b=1, c=2, chain d_1..d_L (3..2+L), x=3+L, u_1..u_k = 4+L..3+L+k
// Arcs: a->b->c->a, a->u_i->d_1->...->d_L->x->a, x->c
Digraph make_Hk(int k, int L) {
    Digraph D(4 + L + k);
    int x = 3 + L;
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    for (int j = 0; j < L - 1; ++j) D.add_arc(3 + j, 3 + j + 1);
    D.add_arc(3 + L - 1, x);
    D.add_arc(x, 0);
    D.add_arc(x, 2);
    for (int i = 0; i < k; ++i) {
        int u = 4 + L + i;
        D.add_arc(0, u);
        D.add_arc(u, 3);
    }
    return D;
}

// Smaller non-SC variant S_k: a=0, b=1, c=2, d=3, x=4, u_1..u_k (sinks, no u_i->d, instead a->d->x->a, x->c)
// Wait: let's check S_k with d->x->a, x->c, and a->d (so d is in U(b) with d->x in A(b)), plus sinks u_1..u_k with a->u_i!
Digraph make_Sk_sinks(int k) {
    Digraph D(5 + k);
    D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    D.add_arc(0, 3); D.add_arc(3, 4); D.add_arc(4, 0); D.add_arc(4, 2);
    for (int i = 0; i < k; ++i) D.add_arc(0, 5 + i);
    return D;
}

void inspect(const string& name, const Digraph& D) {
    int thr = 1 - (D.n % 2);
    int kings = 0, d1 = 999, d1s = 999, d2 = 999, d2s = 999, d3 = 999, d3s = 999;
    for (int i = 0; i < D.n; ++i) {
        uint32_t S = 1u << i;
        if (D.is_unblocked(S)) {
            kings++;
            auto [a, b] = D.compute_deficits(S);
            d1 = min(d1, a); d1s = min(d1s, b);
            d2 = min(d2, a); d2s = min(d2s, b);
            d3 = min(d3, a); d3s = min(d3s, b);
        }
    }
    for (int i = 0; i < D.n; ++i)
        for (int j = i + 1; j < D.n; ++j) {
            if (D.has_arc(i, j) || D.has_arc(j, i)) continue;
            uint32_t S = (1u << i) | (1u << j);
            if (D.is_unblocked(S)) {
                auto [a, b] = D.compute_deficits(S);
                d2 = min(d2, a); d2s = min(d2s, b);
                d3 = min(d3, a); d3s = min(d3s, b);
            }
        }
    for (int i = 0; i < D.n; ++i)
        for (int j = i + 1; j < D.n; ++j) {
            if (D.has_arc(i, j) || D.has_arc(j, i)) continue;
            for (int k = j + 1; k < D.n; ++k) {
                if (D.has_arc(i, k) || D.has_arc(k, i) || D.has_arc(j, k) || D.has_arc(k, j)) continue;
                uint32_t S = (1u << i) | (1u << j) | (1u << k);
                if (D.is_unblocked(S)) {
                    auto [a, b] = D.compute_deficits(S);
                    d3 = min(d3, a); d3s = min(d3s, b);
                }
            }
        }
    cout << left << setw(14) << name
         << " n=" << setw(2) << D.n
         << " thr=" << thr
         << " SC=" << D.is_strongly_connected()
         << " ori=" << D.is_oriented()
         << " strID=" << D.has_strong_indom()
         << " kings=" << kings
         << " d1=" << setw(3) << d1 << "(" << d1s << ")"
         << " d2=" << setw(3) << d2 << "(" << d2s << ")"
         << " d3=" << setw(3) << d3 << "(" << d3s << ")"
         << "\n";
}

// Exhaustive n=6 oriented (3^15 = 14,348,907)
void exhaustive_n6_oriented() {
    int n = 6;
    int thr = 1; // even
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
    int P = pairs.size(); // 15
    uint32_t pow3[16]; pow3[0] = 1;
    for (int i = 1; i <= P; ++i) pow3[i] = pow3[i-1] * 3;

    long long sf = 0, sf_nostr = 0, allblocked = 0, allblocked_nostr = 0;
    long long king_fail = 0, king_fail_nostr = 0;
    long long d2_fail = 0, d2_fail_nostr = 0;
    Digraph w_kf, w_d2;
    bool has_kf = false, has_d2 = false;

    // Fast recursive generation of 3^15 oriented digraphs
    uint32_t out[6] = {}, in[6] = {};
    auto rec = [&](auto& self, int idx) -> void {
        if (idx == P) {
            for (int i = 0; i < 6; ++i) if (in[i] == 0) return;
            sf++;
            Digraph D(6);
            for (int i = 0; i < 6; ++i) { D.out[i] = out[i]; D.in[i] = in[i]; }
            // Quick local in-king check
            int kings = 0, min_d1 = 999;
            for (int b = 0; b < 6; ++b) {
                uint32_t o1 = out[b];
                uint32_t r2 = (1u << b) | o1 | D.out_set(o1);
                if ((in[b] & ~r2) == 0) {
                    kings++;
                    auto [d, ds] = D.compute_deficits(1u << b);
                    if (d < min_d1) min_d1 = d;
                }
            }
            bool str = D.has_strong_indom();
            if (!str) sf_nostr++;
            if (kings == 0) {
                allblocked++;
                if (!str) allblocked_nostr++;
            } else if (min_d1 > thr) {
                king_fail++;
                if (!str) {
                    king_fail_nostr++;
                    if (!has_kf) { w_kf = D; has_kf = true; }
                }
            }
            if (min_d1 > thr) {
                int min_d2 = min_d1;
                for (int i = 0; i < 6; ++i)
                    for (int j = i + 1; j < 6; ++j) {
                        if (((out[i] | in[i]) >> j) & 1u) continue;
                        uint32_t S = (1u << i) | (1u << j);
                        if (D.is_unblocked(S)) {
                            auto [d, ds] = D.compute_deficits(S);
                            if (d < min_d2) min_d2 = d;
                        }
                    }
                if (min_d2 > thr) {
                    d2_fail++;
                    if (!str) {
                        d2_fail_nostr++;
                        if (!has_d2) { w_d2 = D; has_d2 = true; }
                    }
                }
            }
            return;
        }
        int u = pairs[idx].first, v = pairs[idx].second;
        // 0: no arc
        self(self, idx + 1);
        // 1: u -> v
        out[u] |= (1u << v); in[v] |= (1u << u);
        self(self, idx + 1);
        out[u] &= ~(1u << v); in[v] &= ~(1u << u);
        // 2: v -> u
        out[v] |= (1u << u); in[u] |= (1u << v);
        self(self, idx + 1);
        out[v] &= ~(1u << u); in[u] &= ~(1u << v);
    };
    rec(rec, 0);
    cout << "EXHAUSTIVE n=6 ALL oriented (3^15=14,348,907):\n"
         << "  sf=" << sf << " sf_nostr=" << sf_nostr << "\n"
         << "  allblocked=" << allblocked << " (nostr=" << allblocked_nostr << ")\n"
         << "  king_fail (kings>0 & min_d1>1)=" << king_fail << " (nostr=" << king_fail_nostr << ")\n"
         << "  d2_fail (min_d2>1)=" << d2_fail << " (nostr=" << d2_fail_nostr << ")\n";
    if (has_kf) cout << "  Witness king_fail: " << w_kf.to_edge_string() << "\n";
    if (has_d2) cout << "  Witness d2_fail: " << w_d2.to_edge_string() << "\n";
}

int main() {
    cout << "=== CONSTRUCTED FAMILIES G_k, S_k, H_k(L) ===\n";
    for (int k = 1; k <= 6; ++k) inspect("G_" + to_string(k), make_Gk(k));
    for (int k = 1; k <= 5; ++k) inspect("S_sink_" + to_string(k), make_Sk_sinks(k));
    for (int k = 3; k <= 6; ++k) inspect("H_" + to_string(k) + "(3)", make_Hk(k, 3));
    for (int k = 4; k <= 6; ++k) inspect("H_" + to_string(k) + "(4)", make_Hk(k, 4));

    cout << "\n=== EXHAUSTIVE n=6 ORIENTED ===\n";
    exhaustive_n6_oriented();
    return 0;
}
