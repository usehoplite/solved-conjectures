#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    int max_out() const {
        int m = 0; for (int i = 0; i < n; i++) m = max(m, __builtin_popcountll(out[i])); return m;
    }
    bool is_sf_sinkfree(bool ori) const {
        for (int i = 0; i < n; i++) {
            if (in[i] == 0 || out[i] == 0) return false;
            if (ori && (out[i] & in[i])) return false;
        }
        return true;
    }
};

tuple<int,int,int> eval_all(const Digraph& D) {
    int n = D.n;
    int best_t1 = -1e9, best_t2_is = -1e9, best_t2_arc = -1e9;
    for (int v = 0; v < n; v++) {
        uint64_t np = (1ULL << v) | D.out[v];
        uint64_t S = 0;
        for (int u = 0; u < n; u++)
            if (!((np >> u) & 1ULL) && (D.in[u] & ~np) == 0) S |= (1ULL << u);
        uint64_t nps = 0, tmp = S;
        while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; nps |= D.out[s]; }
        uint64_t U = np | S | nps;
        int a = ((nps >> v) & 1ULL) ? 0 : 1;
        best_t1 = max(best_t1, __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a));
    }
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            bool uv = (D.out[u] >> v) & 1ULL;
            bool vu = (D.out[v] >> u) & 1ULL;
            uint64_t np = (1ULL << u) | (1ULL << v) | D.out[u] | D.out[v];
            uint64_t S = 0;
            for (int w = 0; w < n; w++)
                if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
            uint64_t nps = 0, tmp = S;
            while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; nps |= D.out[s]; }
            uint64_t U = np | S | nps;
            int sc = __builtin_popcountll(S), uc = __builtin_popcountll(U);
            if (!uv && !vu) {
                int a = (((nps >> u) & 1ULL) ? 0 : 1) + (((nps >> v) & 1ULL) ? 0 : 1);
                best_t2_is = max(best_t2_is, uc - 2 * (sc + a));
            } else {
                int a = (((nps >> u) & 1ULL) && ((nps >> v) & 1ULL)) ? 0 : 1;
                best_t2_arc = max(best_t2_arc, uc - 2 * (sc + a));
            }
        }
    }
    return {best_t1, best_t2_is, best_t2_arc};
}

int main() {
    // Test: What if we build a digon-allowed or oriented Delta^+ <= 4 graph with 2-level leaves or partner-leaves
    // targeting t2_arc < 0?
    // In K_3<-> + 2 digon-leaves (n=9), t1=-1, t2_is=-1, t2_arc=+3 (arc between two core vertices!).
    // Why was t2_arc = +3? Because for arc (0 -> 1), N+[{0,1}] = {0,1,2, l00,l01,l10,l11} (size 7),
    // S = {l20, l21} (size 2), a = 0 (no, 0,1 not in N+(S)={2}, so a=1), U = 9, 9 - 2*(2+1) = +3!
    // What if core is C_k (k>=4) with digons (e.g. C_4<-> + 2 digon-leaves: d+=4, n=12) or C_5<-> + 2 digon-leaves (n=15)?
    for (int k : {3, 4, 5, 6, 7}) {
        // C_k<-> (2 core out-arcs) + 2 digon-leaves/v (total d+ = 4)
        int n = k * 3;
        Digraph D(n);
        for (int i = 0; i < k; i++) {
            D.add_arc(i, (i + 1) % k);
            D.add_arc(i, (i + k - 1) % k);
            for (int l = 0; l < 2; l++) {
                int lf = k + 2 * i + l;
                D.add_arc(i, lf);
                D.add_arc(lf, i);
            }
        }
        auto [t1, t2i, t2a] = eval_all(D);
        cout << "C_" << k << "<->+2diglf n=" << n << " D+=" << D.max_out()
             << " -> t1=" << t1 << " t2_is=" << t2i << " t2_arc=" << t2a << "\n";
    }
    // What about C_k (1 core out-arc) + 3 digon-leaves/v (total d+ = 4)?
    for (int k : {3, 4, 5, 6}) {
        int n = k * 4;
        Digraph D(n);
        for (int i = 0; i < k; i++) {
            D.add_arc(i, (i + 1) % k);
            for (int l = 0; l < 3; l++) {
                int lf = k + 3 * i + l;
                D.add_arc(i, lf);
                D.add_arc(lf, i);
            }
        }
        auto [t1, t2i, t2a] = eval_all(D);
        cout << "C_" << k << "+3diglf n=" << n << " D+=" << D.max_out()
             << " -> t1=" << t1 << " t2_is=" << t2i << " t2_arc=" << t2a << "\n";
    }
    // What about oriented: C_k + 3 leaves/v where leaf of i points to i-1? (Wait: no, in-deg of i-1 is 4,
    // for core vertex i, N+[i] = {i, i+1, 3 leaves of i}, S(i) = {3 leaves of i+1} (size 3), N+(S) = {i} => a=0!)
    // What if leaf of i points to i+2? For k=4: N+(S(i)) = {i+3} != i => a=1, U = 5 + 3 + 1 = 9, 9 - 2*(3+1) = +1.
    // What about 2-regular core + 2 leaves/v where leaves of i point to... a 2nd layer?
    // Wait: what if we take a 2-out-regular core (like C_k[I_2] or C_5(1,2) or C_7(1,2) or K_3<->) and attach
    // 2 leaves per vertex, and each leaf points to a DIFFERENT vertex or forms a 3-cycle?
    // Test C_k[I_2] + 2 leaves/v where leaves of (i,a) form a 2-leaf gadget:
    // Better: test C_k[I_1] = C_k with 3 leaves per vertex where leaves of i point to i+1 (same as core!)
    for (int k : {3, 4, 5}) {
        int n = k * 4;
        Digraph D(n);
        for (int i = 0; i < k; i++) {
            D.add_arc(i, (i + 1) % k);
            for (int l = 0; l < 3; l++) {
                int lf = k + 3 * i + l;
                D.add_arc(i, lf);
                D.add_arc(lf, (i + 1) % k);
            }
        }
        auto [t1, t2i, t2a] = eval_all(D);
        cout << "C_" << k << "+3lf(->i+1) n=" << n << " D+=" << D.max_out()
             << " -> t1=" << t1 << " t2_is=" << t2i << " t2_arc=" << t2a << "\n";
    }
    // Test 2-out-regular oriented core C_k(1,2) + 2 leaves/v pointing to i+1 or i+2:
    for (int k : {5, 6, 7, 8}) {
        for (int sh : {1, 2, 3}) {
            int n = k * 3;
            Digraph D(n);
            for (int i = 0; i < k; i++) {
                D.add_arc(i, (i + 1) % k);
                D.add_arc(i, (i + 2) % k);
                for (int l = 0; l < 2; l++) {
                    int lf = k + 2 * i + l;
                    D.add_arc(i, lf);
                    D.add_arc(lf, (i + sh) % k);
                }
            }
            auto [t1, t2i, t2a] = eval_all(D);
            if (t1 <= 0 || max({t1, t2i, t2a}) <= 1) {
                cout << "C_" << k << "(1,2)+2lf(->i+" << sh << ") n=" << n << " D+=" << D.max_out()
                     << " -> t1=" << t1 << " t2_is=" << t2i << " t2_arc=" << t2a << "\n";
            }
        }
    }
    return 0;
}
