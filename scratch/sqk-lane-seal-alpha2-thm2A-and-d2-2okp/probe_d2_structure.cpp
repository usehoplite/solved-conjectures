#include <bits/stdc++.h>
using namespace std;

// Check Universal QK-Avoidance (for EVERY QK Q1, exists Q2 disjoint from Q1?)
// on Delta^- <= 2, Delta^+ <= 2, and 2-acyclic SF digraphs!

static const int MAXN = 12;
struct Digraph { int n; uint32_t out[MAXN], in[MAXN]; };
inline uint32_t out_mask(const Digraph& g, uint32_t s) {
    uint32_t r = 0; while (s) { int u = __builtin_ctz(s); s &= s-1; r |= g.out[u]; } return r;
}
void enum_qks(const Digraph& g, int idx, uint32_t cur, uint32_t forbid, vector<uint32_t>& qks) {
    if (idx == g.n) {
        if (cur == 0) return;
        uint32_t r1 = cur | out_mask(g, cur);
        uint32_t r2 = r1 | out_mask(g, r1 & ~cur);
        if (r2 == ((1u << g.n) - 1)) qks.push_back(cur);
        return;
    }
    enum_qks(g, idx + 1, cur, forbid, qks);
    if (!((forbid >> idx) & 1))
        enum_qks(g, idx + 1, cur | (1u<<idx), forbid | g.out[idx] | g.in[idx] | (1u<<idx), qks);
}

// Check if EVERY minimal QK has a disjoint QK
bool universal_qk_avoidance(const Digraph& g, uint32_t& bad_q) {
    vector<uint32_t> qks;
    enum_qks(g, 0, 0, 0, qks);
    for (uint32_t q1 : qks) {
        bool ok = false;
        for (uint32_t q2 : qks) if ((q1 & q2) == 0) { ok = true; break; }
        if (!ok) { bad_q = q1; return false; }
    }
    return true;
}

int main() {
    mt19937_64 rng(202616755ULL);
    int dm2_fail = 0, dp2_fail = 0, a2_fail = 0;
    for (int it = 0; it < 20000; ++it) {
        int n = 5 + (it % 6);
        Digraph g{}; g.n = n;
        for (int v = 0; v < n; ++v) {
            int u1 = rng() % (n - 1); if (u1 >= v) u1++;
            g.in[v] |= 1u<<u1; g.out[u1] |= 1u<<v;
            if (rng() % 2) {
                int u2 = rng() % n;
                if (u2 != v && u2 != u1) { g.in[v] |= 1u<<u2; g.out[u2] |= 1u<<v; }
            }
        }
        uint32_t bq = 0;
        if (!universal_qk_avoidance(g, bq)) {
            dm2_fail++;
            if (dm2_fail == 1) {
                cout << "Delta^-<=2 fails Universal-QK-Avoidance at n=" << n << " bad_Q=" << bq << " arcs=[";
                bool f=true;
                for (int i=0;i<n;++i) for(int j=0;j<n;++j) if((g.out[i]>>j)&1){cout<<(f?"":",")<<"("<<i<<","<<j<<")";f=false;}
                cout << "]\n";
            }
        }
    }
    for (int it = 0; it < 20000; ++it) {
        int n = 5 + (it % 6);
        Digraph g{}; g.n = n;
        for (int v = 0; v < n; ++v) { int u = (v+1)%n; g.out[v]|=1u<<u; g.in[u]|=1u<<v; }
        for (int v = 0; v < n; ++v) if (rng() % 2) {
            int u = rng() % n; if (u != v && !((g.out[v]>>u)&1)) { g.out[v]|=1u<<u; g.in[u]|=1u<<v; }
        }
        uint32_t bq = 0;
        if (!universal_qk_avoidance(g, bq)) dp2_fail++;
    }
    cout << "Universal-QK-Avoidance fails out of 20000: dm2=" << dm2_fail << " dp2=" << dp2_fail << "\n";
    return 0;
}
