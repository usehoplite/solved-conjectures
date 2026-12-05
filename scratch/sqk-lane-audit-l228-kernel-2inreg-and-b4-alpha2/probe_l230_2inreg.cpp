#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_indep(uint32_t S) const {
        uint32_t s = S;
        while (s) {
            int u = __builtin_ctz(s);
            s &= s - 1;
            if (out[u] & S) return false;
        }
        return true;
    }
    uint32_t nplus_closed(uint32_t S) const {
        uint32_t res = S, s = S;
        while (s) {
            int u = __builtin_ctz(s);
            s &= s - 1;
            res |= out[u];
        }
        return res;
    }
    bool is_qk(uint32_t S) const {
        if (!is_indep(S)) return false;
        uint32_t c1 = nplus_closed(S);
        return nplus_closed(c1) == ((1u << n) - 1u);
    }
    bool is_kernel(uint32_t S) const {
        return is_indep(S) && nplus_closed(S) == ((1u << n) - 1u);
    }
};

void enum_qks(const Digraph& D, vector<uint32_t>& qks) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; ++i) adj[i] = D.out[i] | D.in[i] | (1u << i);
    function<void(uint32_t, uint32_t)> dfs = [&](uint32_t cur, uint32_t avail) {
        if (avail == 0) {
            if (D.nplus_closed(D.nplus_closed(cur)) == full) qks.push_back(cur);
            return;
        }
        int u = __builtin_ctz(avail);
        uint32_t next_avail = avail & ~(1u << u);
        dfs(cur, next_avail);
        dfs(cur | (1u << u), next_avail & ~adj[u]);
    };
    dfs(0, full);
}

struct SPRes {
    bool has_sp = false;
    bool has_k_part_sp = false;
    bool has_fixed_k = false;
    uint32_t q0 = 0, q1 = 0;
};

SPRes analyze_sp(const Digraph& D, uint32_t K) {
    vector<uint32_t> qks;
    enum_qks(D, qks);
    uint32_t full = (1u << D.n) - 1u;
    vector<uint32_t> np(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) np[i] = D.nplus_closed(qks[i]);
    SPRes res;
    for (size_t i = 0; i < qks.size(); ++i) {
        if ((qks[i] & K) == 0) res.has_fixed_k = true;
    }
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0 && (np[i] | np[j]) == full) {
                if (!res.has_sp) {
                    res.has_sp = true;
                    res.q0 = qks[i];
                    res.q1 = qks[j];
                }
                if (((qks[i] | qks[j]) & K) == K) {
                    res.has_k_part_sp = true;
                    res.q0 = qks[i];
                    res.q1 = qks[j];
                    return res;
                }
            }
        }
    }
    return res;
}

int main() {
    // 1. Test D18: 3 C3's (0..8) + 9 K-vertices (9..17) forming K_{3,3} on C1 x C2,
    // bijection K -> C1 U C2 U C3! Zero sinks, 2-in-regular!
    {
        Digraph D(18);
        for (int c = 0; c < 3; ++c) {
            int b = 3*c;
            D.add_arc(b, b+1); D.add_arc(b+1, b+2); D.add_arc(b+2, b);
        }
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) {
                int q = 9 + 3*i + j;
                D.add_arc(i, q);
                D.add_arc(3+j, q);
            }
        for (int v = 0; v < 9; ++v) D.add_arc(9+v, v);
        uint32_t K = 0;
        for (int q = 9; q < 18; ++q) K |= (1u << q);
        bool ok2 = true;
        int sinks = 0;
        for (int v = 0; v < 18; ++v) {
            if (__builtin_popcount(D.in[v]) != 2) ok2 = false;
            if (D.out[v] == 0) sinks++;
        }
        auto r = analyze_sp(D, K);
        cout << "[D18: 3 C3s + K33, 2-in-reg, 0 sinks] ok2=" << ok2 << " K_ker=" << D.is_kernel(K)
             << " sinks=" << sinks << " fixed_K=" << r.has_fixed_k
             << " sp=" << r.has_sp << " K_part_sp=" << r.has_k_part_sp << "\n";
    }

    // 2. Test 6v single C3 fully 1-blocked where k(0)=k(1)=k(2)=3 (all point from 3!)
    {
        Digraph D(6);
        D.add_arc(0,1); D.add_arc(1,2); D.add_arc(2,0);
        D.add_arc(0,3); D.add_arc(1,4); D.add_arc(2,5);
        D.add_arc(3,0); D.add_arc(3,1); D.add_arc(3,2);
        uint32_t K = (1u<<3)|(1u<<4)|(1u<<5);
        auto r = analyze_sp(D, K);
        cout << "[6v C3 single-k(u)=3] K_ker=" << D.is_kernel(K)
             << " fixed_K=" << r.has_fixed_k
             << " sp=" << r.has_sp << " K_part_sp=" << r.has_k_part_sp << "\n";
    }

    // 3. Test 10000 random kernel-admitting Delta^-<=2 SF digraphs (n=6..14)
    // for BOTH Strong-P AND K-partition Strong-P (K <= Q0 U Q1)!
    mt19937 rng(230001);
    int total = 10000, sp_fails = 0, kpart_fails = 0;
    for (int t = 0; t < total; ++t) {
        int r = 1 + (rng() % 3);
        int mH = 3 * r + (rng() % 3);
        int mK = 2 + (rng() % 5);
        int n = mH + mK;
        if (n > 14) continue;
        Digraph D(n);
        for (int c = 0; c < r; ++c) {
            int b = 3*c;
            D.add_arc(b, b+1); D.add_arc(b+1, b+2); D.add_arc(b+2, b);
        }
        // Extra vertices in H: attach to random earlier H-vertex (or root)
        for (int v = 3*r; v < mH; ++v) {
            if (rng() % 2 == 0) {
                int p = rng() % v;
                D.add_arc(p, v);
            }
        }
        // Each v in H gets 1 (or 2 if d^-_H=0) in-neighbors from K
        for (int v = 0; v < mH; ++v) {
            int q = mH + (rng() % mK);
            D.add_arc(q, v);
            if (D.in[v] == (1u << q) && (rng() % 2 == 0)) {
                int q2 = mH + (rng() % mK);
                D.add_arc(q2, v);
            }
        }
        // Each q in K gets 1 or 2 in-neighbors from H
        for (int q = mH; q < n; ++q) {
            int u1 = rng() % mH;
            D.add_arc(u1, q);
            if (rng() % 2 == 0) {
                int u2 = rng() % mH;
                D.add_arc(u2, q);
            }
        }
        uint32_t K = 0;
        for (int q = mH; q < n; ++q) K |= (1u << q);
        auto res = analyze_sp(D, K);
        if (!res.has_sp) sp_fails++;
        if (!res.has_k_part_sp) {
            kpart_fails++;
            if (kpart_fails == 1) {
                cout << "  First K-partition fail at n=" << n << " mH=" << mH << " mK=" << mK << "\n";
            }
        }
    }
    cout << "[Random kernel-admitting Delta^-<=2 SF] sp_fails=" << sp_fails
         << " kpart_fails=" << kpart_fails << "\n";
    return 0;
}
