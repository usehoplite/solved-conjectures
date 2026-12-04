#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20], adj[20], all;
    void init(int N) {
        n = N; all = (1u << n) - 1;
        for (int i = 0; i < n; ++i) out[i] = in[i] = adj[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        adj[u] |= (1u << v); adj[v] |= (1u << u);
    }
    uint32_t N1(uint32_t S) const {
        uint32_t r = S, x = S;
        while (x) { int u = __builtin_ctz(x); r |= out[u]; x &= x - 1; }
        return r;
    }
    uint32_t N2(uint32_t S) const { return N1(N1(S)); }
    bool is_qk(uint32_t S) const { return N2(S) == all; }
    bool is_indep(uint32_t S) const {
        uint32_t x = S;
        while (x) { int u = __builtin_ctz(x); if (adj[u] & S) return false; x &= x - 1; }
        return true;
    }
    bool is_qk_in(uint32_t S, uint32_t M) const {
        if (!is_indep(S)) return false;
        uint32_t r1 = S, x = S;
        while (x) { int u = __builtin_ctz(x); r1 |= (out[u] & M); x &= x - 1; }
        uint32_t r2 = r1; x = r1;
        while (x) { int u = __builtin_ctz(x); r2 |= (out[u] & M); x &= x - 1; }
        return r2 == M;
    }
};

int main() {
    mt19937 rng(42);
    int found_nonlift = 0, tested_sub2b = 0;
    for (int t = 0; t < 200000; ++t) {
        int n1 = 3 + (rng() % 3);
        int n2 = 3 + (rng() % 3);
        int n = n1 + n2;
        Digraph D; D.init(n);
        uint32_t M1 = (1u << n1) - 1;
        uint32_t M2 = D.all & ~M1;
        for (int i = 0; i < n1; ++i)
            for (int j = i + 1; j < n1; ++j) {
                int r = rng() % 4;
                if (r == 1) D.add_arc(i, j);
                else if (r == 2) D.add_arc(j, i);
                else if (r == 3 && (rng() % 4 == 0)) { D.add_arc(i, j); D.add_arc(j, i); }
            }
        for (int i = n1; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                int r = rng() % 4;
                if (r == 1) D.add_arc(i, j);
                else if (r == 2) D.add_arc(j, i);
                else if (r == 3 && (rng() % 4 == 0)) { D.add_arc(i, j); D.add_arc(j, i); }
            }
        for (int i = 0; i < n1; ++i)
            for (int j = n1; j < n; ++j) {
                int r = rng() % 10;
                if (r < 6) D.add_arc(j, i);
                else if (r < 9) D.add_arc(i, j);
                else { D.add_arc(i, j); D.add_arc(j, i); }
            }
        bool has_s1 = false;
        for (uint32_t s = 1; s < (1u << n1); ++s) {
            if (D.is_indep(s) && D.is_qk(s)) { has_s1 = true; break; }
        }
        if (has_s1) continue;
        tested_sub2b++;
        for (uint32_t s = 1; s < (1u << n2); ++s) {
            uint32_t S2 = s << n1;
            if (D.is_qk_in(S2, M2) && !D.is_qk(S2)) {
                found_nonlift++;
                if (found_nonlift == 1) {
                    cout << "FOUND NON-LIFT! n1=" << n1 << " n2=" << n2 << " S2=" << bitset<10>(S2) << "\n";
                    for (int i = 0; i < n; ++i) {
                        cout << i << " -> ";
                        for (int j = 0; j < n; ++j) if ((D.out[i] >> j) & 1u) cout << j << " ";
                        cout << "\n";
                    }
                }
                break;
            }
        }
    }
    cout << "Tested Subcase 2b joins: " << tested_sub2b << ", found non-lifting S2 in Q(D2): " << found_nonlift << "\n";

    int tested_sf_2b = 0, fail_auto_d1 = 0;
    for (int t = 0; t < 200000; ++t) {
        int n1 = 3 + (rng() % 3), n2 = 3 + (rng() % 3), n = n1 + n2;
        Digraph D; D.init(n);
        uint32_t M1 = (1u << n1) - 1, M2 = D.all & ~M1;
        for (int i = 0; i < n1; ++i)
            for (int j = i + 1; j < n1; ++j)
                if (rng() % 2) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
        for (int i = n1; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (rng() % 2) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
        for (int i = 0; i < n1; ++i)
            for (int j = n1; j < n; ++j) {
                if (rng() % 10 < 7) D.add_arc(j, i); else D.add_arc(i, j);
            }
        bool sf = true;
        for (int i = 0; i < n; ++i) if (!D.in[i]) { sf = false; break; }
        if (!sf) continue;
        bool has_s1 = false;
        for (uint32_t s = 1; s < (1u << n1); ++s) {
            if (D.is_indep(s) && D.is_qk(s)) { has_s1 = true; break; }
        }
        if (has_s1) continue;
        tested_sf_2b++;
        bool ok = true;
        for (uint32_t s = 1; s < (1u << n2); ++s) {
            uint32_t S = s << n1;
            if (D.is_indep(S) && ((D.N2(S) & M2) == M2)) {
                if (!D.is_qk(S)) { ok = false; break; }
            }
        }
        if (!ok) fail_auto_d1++;
    }
    cout << "Tested sf Subcase 2b joins: " << tested_sf_2b
         << ", fails of (S<=M2 indep & M2<=N2_D[S] => S in Q(D)): " << fail_auto_d1 << "\n";
    return 0;
}
