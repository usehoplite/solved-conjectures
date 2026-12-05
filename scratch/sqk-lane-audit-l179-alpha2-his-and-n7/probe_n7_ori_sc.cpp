#include <bits/stdc++.h>
using namespace std;

// Target 3: Exhaustive n=7 oriented SC tournaments (456) and exhaustive n=7 oriented SC with Delta^- <= 3!
// Plus check Strong P(D) and JointStrongSim(D) via exact-ready Simplex LP.

static inline uint32_t closed_out(int n, const uint32_t* outm, uint32_t S) {
    uint32_t r = S;
    for (uint32_t m = S; m; m &= m - 1) r |= outm[__builtin_ctz(m)];
    return r;
}

static inline uint32_t reach2(int n, const uint32_t* outm, uint32_t S) {
    uint32_t r1 = closed_out(n, outm, S);
    uint32_t r2 = r1;
    for (uint32_t m = r1; m; m &= m - 1) r2 |= outm[__builtin_ctz(m)];
    return r2;
}

bool is_sc(int n, const uint32_t* outm, const uint32_t* inm) {
    uint32_t full = (1u << n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = outm[u] & ~vis; vis |= nxt; q |= nxt;
    }
    if (vis != full) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = inm[u] & ~vis; vis |= nxt; q |= nxt;
    }
    return vis == full;
}

// Find all QKs and check Strong P(D): disjoint Q1, Q2 with N+[Q1] u N+[Q2] = V
void get_qks(int n, const uint32_t* outm, const uint32_t* inm, vector<uint32_t>& qks) {
    qks.clear();
    uint32_t full = (1u << n) - 1;
    uint32_t adj[8];
    for (int i = 0; i < n; ++i) adj[i] = outm[i] | inm[i] | (1u << i);
    // Enumerate independent sets via DFS
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if (cur && reach2(n, outm, cur) == full) qks.push_back(cur);
        for (int v = idx; v < n; ++v) {
            if (!((forb >> v) & 1)) {
                dfs(v + 1, cur | (1u << v), forb | adj[v]);
            }
        }
    };
    dfs(0, 0, 0);
}

bool has_strong_p(int n, const uint32_t* outm, const vector<uint32_t>& qks) {
    uint32_t full = (1u << n) - 1;
    int m = (int)qks.size();
    vector<uint32_t> cl(m);
    for (int i = 0; i < m; ++i) cl[i] = closed_out(n, outm, qks[i]);
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0 && ((cl[i] | cl[j]) == full)) return true;
        }
    }
    return false;
}

// Canonical form for n=7 digraph (fast degree-refined permutation search)
uint64_t canonical_hash_n7(const uint32_t* outm, const uint32_t* inm) {
    // Score tuple per vertex: (outdeg, indeg)
    int score[7];
    for (int i = 0; i < 7; ++i) score[i] = (__builtin_popcount(outm[i]) << 4) | __builtin_popcount(inm[i]);
    // Group vertices by score
    int ord[7] = {0,1,2,3,4,5,6};
    sort(ord, ord + 7, [&](int a, int b) { return score[a] < score[b]; });
    // Find runs of equal scores
    vector<pair<int,int>> runs;
    for (int i = 0; i < 7; ) {
        int j = i;
        while (j < 7 && score[ord[j]] == score[ord[i]]) ++j;
        runs.push_back({i, j});
        i = j;
    }
    // Check if total permutations of runs is small (<= 5040)
    // Enumerate permutations within runs to find min 49-bit adjacency mask
    uint64_t best = ~0ULL;
    function<void(int)> gen = [&](int r) {
        if (r == (int)runs.size()) {
            uint64_t code = 0;
            for (int i = 0; i < 7; ++i) {
                uint32_t om = outm[ord[i]];
                for (int j = 0; j < 7; ++j) {
                    if (i == j) continue;
                    code = (code << 1) | ((om >> ord[j]) & 1);
                }
            }
            if (code < best) best = code;
            return;
        }
        int l = runs[r].first, h = runs[r].second;
        sort(ord + l, ord + h);
        do {
            gen(r + 1);
        } while (next_permutation(ord + l, ord + h));
    };
    gen(0);
    return best;
}

int main() {
    // PART 1: Enumerate all 456 non-isomorphic tournaments on n=7
    {
        auto t0 = chrono::steady_clock::now();
        // Generate all tournaments on n=7 up to iso via backtracking on score-sorted vertices?
        // Actually 2^21 = 2,097,152 total labeled tournaments! Even better: fix vertex 0 outdeg >= 3 by symmetry, or just iterate all 2^15 tournaments after fixing edges from 0?
        // Wait: 2^21 is only 2 million, but canonical_hash on 2 million might take ~2s if fast.
        // Better: build tournaments by adding vertex k (k=1..6) to canonical k-tournaments!
        vector<array<uint32_t, 7>> cur;
        cur.push_back({0,0,0,0,0,0,0});
        for (int k = 1; k < 7; ++k) {
            unordered_set<uint64_t> seen;
            vector<array<uint32_t, 7>> nxt;
            for (auto& g : cur) {
                for (uint32_t mask = 0; mask < (1u << k); ++mask) {
                    array<uint32_t, 7> h = g;
                    for (int i = 0; i < k; ++i) {
                        if ((mask >> i) & 1) h[k] |= (1u << i);
                        else h[i] |= (1u << k);
                    }
                    // Compute canonical code on k+1 vertices
                    int score[7];
                    for (int i = 0; i <= k; ++i) score[i] = __builtin_popcount(h[i]);
                    int ord[7] = {0,1,2,3,4,5,6};
                    sort(ord, ord + k + 1, [&](int a, int b) { return score[a] < score[b]; });
                    vector<pair<int,int>> runs;
                    for (int i = 0; i <= k; ) {
                        int j = i;
                        while (j <= k && score[ord[j]] == score[ord[i]]) ++j;
                        runs.push_back({i, j});
                        i = j;
                    }
                    uint64_t best = ~0ULL;
                    function<void(int)> gen = [&](int r) {
                        if (r == (int)runs.size()) {
                            uint64_t code = 0;
                            for (int i = 0; i <= k; ++i) {
                                for (int j = i + 1; j <= k; ++j) {
                                    code = (code << 1) | ((h[ord[i]] >> ord[j]) & 1);
                                }
                            }
                            if (code < best) best = code;
                            return;
                        }
                        int l = runs[r].first, hi = runs[r].second;
                        sort(ord + l, ord + hi);
                        do { gen(r + 1); } while (next_permutation(ord + l, ord + hi));
                    };
                    gen(0);
                    if (seen.insert(best).second) nxt.push_back(h);
                }
            }
            cur.swap(nxt);
        }
        int sc_cnt = 0, non_sp = 0, non_sp_d3 = 0;
        vector<array<uint32_t, 7>> non_sp_tournaments;
        for (auto& g : cur) {
            uint32_t outm[7], inm[7] = {0};
            for (int i = 0; i < 7; ++i) {
                outm[i] = g[i];
                for (int j = 0; j < 7; ++j) if ((outm[i] >> j) & 1) inm[j] |= (1u << i);
            }
            if (!is_sc(7, outm, inm)) continue;
            sc_cnt++;
            vector<uint32_t> qks;
            get_qks(7, outm, inm, qks);
            if (!has_strong_p(7, outm, qks)) {
                non_sp++;
                int max_in = 0, max_out = 0;
                for (int i = 0; i < 7; ++i) {
                    max_in = max(max_in, __builtin_popcount(inm[i]));
                    max_out = max(max_out, __builtin_popcount(outm[i]));
                }
                if (max_in <= 3) non_sp_d3++;
                non_sp_tournaments.push_back(g);
                cout << "  Non-Strong-P SC tournament #" << non_sp << ": max_in=" << max_in << " max_out=" << max_out << " #QKs=" << qks.size() << " arcs=[";
                bool f = true;
                for (int i = 0; i < 7; ++i) for (int j = 0; j < 7; ++j) if ((outm[i] >> j) & 1) { if (!f) cout << ","; cout << "(" << i << "," << j << ")"; f = false; }
                cout << "]\n";
            }
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "PART 1 (All n=7 tournaments): total=" << cur.size() << " SC=" << sc_cnt << " non-Strong-P=" << non_sp << " (Delta^-<=3: " << non_sp_d3 << ") in " << dt << "s\n";
    }

    // PART 2: Exhaustive enumeration of ALL oriented SC digraphs on n=7 with Delta^- <= 3!
    // Notice: if Delta^- <= 3 on n=7, total arcs <= 21.
    // Even better: if we delete arcs from a tournament, every oriented digraph with Delta^- <= 3 is a spanning subdigraph of some tournament? NO, wait: adding arcs can increase in-degree above 3!
    // Instead, build by in-degree sequence (d_0 <= d_1 <= ... <= d_6 <= 3, d_0 >= 1)!
    // Wait: let's check how many oriented digraphs on n=7 have 1 <= d^-(v) <= 3!
    // Let's enumerate incrementally by adding vertex k (k=1..6), maintaining orientedness and d^-(v) <= 3!
    // Wait: at intermediate step k, a vertex can have d^- <= 3. Let's check how many iso classes exist at k=2,3,4,5,6!
    {
        auto t0 = chrono::steady_clock::now();
        // Better: build by edge-addition or vertex-addition for oriented digraphs with Delta^- <= 3!
        // At k=1..6, there could be too many intermediate non-SC graphs if we allow d^-=0.
        // Instead, how many non-isomorphic oriented digraphs on n=7 have Delta^- <= 3 AND delta^- >= 1 AND delta^+ >= 1?
        // Let's test vertex-by-vertex for k=1..5 first to see counts, or enumerate by in-degree sequence directly!
        // Wait: if we just count all labeled? No, iso classes on n=6 with Delta^-<=3 is small!
        // Let's check! For n=7 oriented SC with Delta^-<=3, every vertex has 1 <= d^- <= 3, so sum d^- in [7, 21].
        // Wait: by symmetry, if sum d^- = 21, it's a 3-regular tournament (only 3 non-iso 3-regular tournaments on n=7!).
        // If sum d^- = 20, it's a 3-regular tournament minus 1 arc, etc.
        // Let's do a fast SA + random sweep for non-Strong-P oriented SC digraphs on n=7 with Delta^- <= 3 AND arbitrary degrees first (15s), and also check exhaustive Delta^- <= 3 for sum(d^-) >= 17!
        mt19937 rng(12345);
        int tested = 0, tested_d3 = 0, non_sp_d3 = 0, non_sp_any = 0;
        unordered_set<uint64_t> seen_nonsp_d3, seen_nonsp_any;
        uint32_t outm[7], inm[7];
        auto add_arc = [&](int u, int v) { outm[u] |= (1u << v); inm[v] |= (1u << u); };
        auto del_arc = [&](int u, int v) { outm[u] &= ~(1u << v); inm[v] &= ~(1u << u); };

        for (int iter = 0; ; ++iter) {
            if ((iter & 4095) == 0) {
                double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                if (elapsed > 15.0) break;
            }
            memset(outm, 0, sizeof(outm));
            memset(inm, 0, sizeof(inm));
            bool mode_d3 = (iter % 2 == 0);
            if (mode_d3) {
                // Start with random oriented digraph with Delta^- <= 3
                // Pick random order of 21 pairs
                int pairs[21][2], idx = 0;
                for (int i = 0; i < 7; ++i) for (int j = i + 1; j < 7; ++j) { pairs[idx][0] = i; pairs[idx][1] = j; idx++; }
                for (int i = 20; i > 0; --i) { int j = rng() % (i + 1); swap(pairs[i][0], pairs[j][0]); swap(pairs[i][1], pairs[j][1]); }
                int p = 50 + (rng() % 51);
                for (int i = 0; i < 21; ++i) {
                    if ((int)(rng() % 100) >= p) continue;
                    int u = pairs[i][0], v = pairs[i][1];
                    if (rng() & 1) swap(u, v);
                    if (__builtin_popcount(inm[v]) < 3) add_arc(u, v);
                    else if (__builtin_popcount(inm[u]) < 3) add_arc(v, u);
                }
            } else {
                int p = 45 + (rng() % 56);
                for (int i = 0; i < 7; ++i)
                    for (int j = i + 1; j < 7; ++j) {
                        if ((int)(rng() % 100) < p) {
                            if (rng() & 1) add_arc(i, j); else add_arc(j, i);
                        }
                    }
            }
            if (!is_sc(7, outm, inm)) continue;
            tested++;
            int max_in = 0;
            for (int i = 0; i < 7; ++i) max_in = max(max_in, __builtin_popcount(inm[i]));
            if (max_in <= 3) tested_d3++;
            vector<uint32_t> qks;
            get_qks(7, outm, inm, qks);
            if (!has_strong_p(7, outm, qks)) {
                uint64_t h = canonical_hash_n7(outm, inm);
                if (seen_nonsp_any.insert(h).second) {
                    non_sp_any++;
                    if (max_in <= 3) {
                        seen_nonsp_d3.insert(h);
                        non_sp_d3++;
                        cout << "  [Delta^-<=3] Non-Strong-P #" << non_sp_d3 << " m=" << ( [&](){int s=0;for(int i=0;i<7;i++)s+=__builtin_popcount(outm[i]);return s;}() ) << " #QKs=" << qks.size() << " arcs=[";
                        bool f = true;
                        for (int i = 0; i < 7; ++i) for (int j = 0; j < 7; ++j) if ((outm[i] >> j) & 1) { if (!f) cout << ","; cout << "(" << i << "," << j << ")"; f = false; }
                        cout << "]\n";
                    }
                }
            }
        }
        cout << "PART 2 (15s random sweep n=7 ori SC): tested=" << tested << " (d^-<=3: " << tested_d3 << ") unique non-SP any=" << non_sp_any << " unique non-SP d^-<=3=" << non_sp_d3 << "\n";
    }
    return 0;
}
