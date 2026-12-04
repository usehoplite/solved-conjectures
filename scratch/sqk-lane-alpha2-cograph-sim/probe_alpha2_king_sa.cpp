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
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t mask_all() const { return (n == 32) ? ~0u : ((1u << n) - 1u); }
    uint32_t Nplus_closed(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    uint32_t Npp(uint32_t S) const { return Nplus_closed(Nplus_closed(S)); }
    uint32_t M(int u) const { return mask_all() & ~(out[u] | in[u] | (1u << u)); }
    uint32_t B(uint32_t S) const { return mask_all() & ~Npp(S); }
};

Digraph gen_alpha2(int n, mt19937& rng, bool allow_digons) {
    vector<uint32_t> non_adj(n, 0);
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    double p_non = uniform_real_distribution<double>(0.2, 0.9)(rng);
    for (auto [u, v] : pairs) {
        if (uniform_real_distribution<double>(0.0, 1.0)(rng) < p_non) {
            if ((non_adj[u] & non_adj[v]) == 0) {
                non_adj[u] |= (1u << v);
                non_adj[v] |= (1u << u);
            }
        }
    }
    Digraph D(n);
    double p_digon = allow_digons ? uniform_real_distribution<double>(0.0, 0.25)(rng) : 0.0;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if ((non_adj[i] >> j) & 1u) continue;
            double r = uniform_real_distribution<double>(0.0, 1.0)(rng);
            if (r < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
            else if (uniform_int_distribution<int>(0, 1)(rng)) D.add_arc(i, j);
            else D.add_arc(j, i);
        }
    }
    return D;
}

// For a fixed alpha<=2 digraph D and a non-QK IS I:
// Test whether there exists w in Delta(V) such that:
//   w(N^+[I]) >= 1/2  AND  for every king b of D[B(I)], every IS J containing b has w(N^+[J]) < 1/2!
// Wait: even stronger! Test whether for I* = argmax w(N^+[I]) (i.e. w(N^+[I]) >= w(N^+[J]) for all IS J),
// every king b of D[B(I)] can have max_{J ni b} w(N^+[J]) < 1/2!
// We can test this with targeted random + extreme weights (e.g. putting weight 1/|N^+[I]| on N^+[I] and 0 outside!).
int main() {
    mt19937 rng(5555);
    int tested_nonqk_I = 0;
    int fail_uniform_on_NI_all_I = 0;
    int fail_uniform_on_NI_max_I = 0;
    int fail_any_b_max_I = 0;
    int printed = 0;

    for (int n = 5; n <= 11; n++) {
        int trials = (n <= 8) ? 3000 : 1000;
        for (int t = 0; t < trials; t++) {
            Digraph D = gen_alpha2(n, rng, t % 2 == 1);
            vector<uint32_t> iss;
            for (int u = 0; u < n; u++) {
                iss.push_back(1u << u);
                uint32_t Mu = D.M(u);
                for (int v = u + 1; v < n; v++)
                    if ((Mu >> v) & 1u) iss.push_back((1u << u) | (1u << v));
            }
            for (uint32_t I : iss) {
                uint32_t BI = D.B(I);
                if (BI == 0) continue;
                // Put weight uniformly on N^+[I] (so w(N^+[I]) = 1, hence I is AUTOMATICALLY argmax w(N^+[I])!)
                uint32_t NI = D.Nplus_closed(I);
                int sz = __builtin_popcount(NI);
                // Check if D[BI] has a king
                vector<int> kings;
                for (int b = 0; b < n; b++) {
                    if (!((BI >> b) & 1u)) continue;
                    uint32_t n1 = (D.out[b] & BI) | (1u << b);
                    uint32_t n2 = n1, tmp = n1;
                    while (tmp) { int x = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= (D.out[x] & BI); }
                    if (n2 == BI) kings.push_back(b);
                }
                if (kings.empty()) continue; // 2-QK in B(I) already covers ALL of N^+[I]!
                tested_nonqk_I++;
                bool ok_king = false;
                for (int b : kings) {
                    if (__builtin_popcount(D.Nplus_closed(1u << b) & NI) * 2 >= sz) ok_king = true;
                    uint32_t Mb = D.M(b);
                    for (int x = 0; x < n; x++) {
                        if (((Mb >> x) & 1u) && __builtin_popcount(D.Nplus_closed((1u << b) | (1u << x)) & NI) * 2 >= sz)
                            ok_king = true;
                    }
                }
                if (!ok_king) {
                    fail_uniform_on_NI_max_I++;
                    if (printed < 2) {
                        printed++;
                        cout << "FAIL uniform on N^+[I] at n=" << n << " |NI|=" << sz << " |BI|=" << __builtin_popcount(BI) << "\n";
                    }
                }
            }
        }
    }
    cout << "tested_nonqk_I_with_king=" << tested_nonqk_I << " fail_uniform_on_NI_max_I=" << fail_uniform_on_NI_max_I << "\n";
    return 0;
}
