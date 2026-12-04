#include <bits/stdc++.h>
using namespace std;

static const int N = 9;

bool is_acyclic_mask(const uint16_t adj[N], uint16_t mask) {
    uint16_t rem = mask;
    while (rem) {
        uint16_t progressed = 0;
        uint16_t cur = rem;
        while (cur) {
            int v = __builtin_ctz(cur);
            cur &= cur - 1;
            if ((adj[v] & rem) == 0) {
                rem &= ~(1u << v);
                progressed = 1;
            }
        }
        if (!progressed) return false;
    }
    return true;
}

bool is_2_acyclic(const uint16_t adj[N], uint16_t Vmask) {
    // Check if Vmask can be partitioned into A u B with both acyclic.
    // Fix lowest bit of Vmask to be in A (by symmetry).
    if (__builtin_popcount(Vmask) <= 4) return true; // oriented, <=2 in each half
    int v0 = __builtin_ctz(Vmask);
    uint16_t rest = Vmask & ~(1u << v0);
    // Iterate over all submasks of rest
    for (uint16_t sub = rest; ; sub = (sub - 1) & rest) {
        uint16_t A = sub | (1u << v0);
        uint16_t B = Vmask ^ A;
        if (is_acyclic_mask(adj, A) && is_acyclic_mask(adj, B)) return true;
        if (sub == 0) break;
    }
    return false;
}

bool is_9_vertex_critical(const uint16_t adj[N]) {
    uint16_t ALL = (1u << N) - 1;
    if (is_2_acyclic(adj, ALL)) return false;
    for (int v = 0; v < N; ++v) {
        if (!is_2_acyclic(adj, ALL ^ (1u << v))) return false;
    }
    return true;
}

int max_acyclic_size(const uint16_t adj[N]) {
    int best = 0;
    for (uint16_t m = 1; m < (1u << N); ++m) {
        int pc = __builtin_popcount(m);
        if (pc > best && is_acyclic_mask(adj, m)) best = pc;
    }
    return best;
}

int count_3cycles(const uint16_t adj[N]) {
    int cnt = 0;
    for (int a = 0; a < N; ++a)
        for (int b = a + 1; b < N; ++b)
            for (int c = b + 1; c < N; ++c) {
                if (((adj[a] >> b) & 1) && ((adj[b] >> c) & 1) && ((adj[c] >> a) & 1)) cnt++;
                if (((adj[a] >> c) & 1) && ((adj[c] >> b) & 1) && ((adj[b] >> a) & 1)) cnt++;
            }
    return cnt;
}

bool has_2_cover(const uint16_t adj[N]) {
    uint16_t ALL = (1u << N) - 1;
    // Find all QKs
    vector<uint16_t> qks, covs;
    for (uint16_t Q = 1; Q < (1u << N); ++Q) {
        // independent?
        uint16_t nplus = 0;
        uint16_t cur = Q;
        while (cur) {
            int v = __builtin_ctz(cur);
            cur &= cur - 1;
            nplus |= adj[v];
        }
        if (nplus & Q) continue;
        // 2-reach all?
        uint16_t r1 = Q | nplus;
        uint16_t r2 = r1;
        cur = nplus;
        while (cur) {
            int v = __builtin_ctz(cur);
            cur &= cur - 1;
            r2 |= adj[v];
        }
        if (r2 == ALL) {
            qks.push_back(Q);
            covs.push_back(r1);
        }
    }
    int k = qks.size();
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            if ((qks[i] & qks[j]) == 0 && (covs[i] | covs[j]) == ALL)
                return true;
    return false;
}

int main() {
    // 1. Inspect Circ(9, {1, 4, 6})
    uint16_t circ[N] = {};
    int S[3] = {1, 4, 6};
    for (int v = 0; v < N; ++v)
        for (int s : S)
            circ[v] |= (1u << ((v + s) % N));

    cout << "Circ(9,{1,4,6}): 9-crit=" << is_9_vertex_critical(circ)
         << " alpha_acyc=" << max_acyclic_size(circ)
         << " C3=" << count_3cycles(circ)
         << " 2-cover=" << has_2_cover(circ) << "\n";

    // Check arc-criticality of Circ(9, {1, 4, 6})
    int arc_crit = 0;
    for (int u = 0; u < N; ++u)
        for (int v = 0; v < N; ++v)
            if ((circ[u] >> v) & 1) {
                circ[u] ^= (1u << v);
                if (is_2_acyclic(circ, (1u << N) - 1)) arc_crit++;
                circ[u] ^= (1u << v);
            }
    cout << "Circ(9,{1,4,6}) arcs whose deletion makes it 2-acyclic: " << arc_crit << "/27\n";

    // 2. Random sampling of 3-in-regular oriented digraphs on n=9 to see frequency of non-2-acyclic & 9-crit
    mt19937 rng(12345);
    int trials = 200000;
    int n_non2 = 0, n_9crit = 0, n_fail2cov = 0;
    int min_arcs_9crit = 99;
    for (int t = 0; t < trials; ++t) {
        uint16_t adj[N] = {};
        int indeg[N] = {};
        // Random oriented graph with d^-(v) <= 3: pick 27 pairs or random orientation of K_9 then keep <=3 in-arcs per vertex
        uint16_t t_adj[N] = {};
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j) {
                if (rng() & 1) t_adj[i] |= (1u << j);
                else t_adj[j] |= (1u << i);
            }
        // For each vertex v, keep up to 3 random in-neighbors from t_adj
        for (int v = 0; v < N; ++v) {
            int ins[N], ic = 0;
            for (int u = 0; u < N; ++u)
                if ((t_adj[u] >> v) & 1) ins[ic++] = u;
            shuffle(ins, ins + ic, rng);
            int keep = min(ic, 3);
            for (int k = 0; k < keep; ++k) {
                adj[ins[k]] |= (1u << v);
                indeg[v]++;
            }
        }
        // Check d^- >= 2, d^+ >= 2
        bool ok = true;
        int m = 0;
        for (int v = 0; v < N; ++v) {
            int od = __builtin_popcount(adj[v]);
            if (indeg[v] < 2 || od < 2) { ok = false; break; }
            m += od;
        }
        if (!ok) continue;
        if (!is_2_acyclic(adj, (1u << N) - 1)) {
            n_non2++;
            if (is_9_vertex_critical(adj)) {
                n_9crit++;
                min_arcs_9crit = min(min_arcs_9crit, m);
                if (!has_2_cover(adj)) n_fail2cov++;
            }
        }
    }
    cout << "Random 200k trials: non2=" << n_non2 << " 9crit=" << n_9crit
         << " min_arcs=" << min_arcs_9crit << " fail2cov=" << n_fail2cov << "\n";
    return 0;
}
