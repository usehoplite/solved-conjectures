#include <bits/stdc++.h>
using namespace std;

// Exhaustively find ALL non-2-acyclic oriented digraphs on n=7 vertices (up to isomorphism)
// Strategy:
// 1. Every non-2-acyclic oriented digraph on n=7 is a spanning subdigraph of a non-2-acyclic tournament on n=7.
// 2. Fix vertex 0's out-degree or simply enumerate all 2^21 labeled tournaments?
//    Even faster: in any tournament on 7 vertices, vertex 0 has out-degree d in {0..6}.
//    We can permute {1..6} so that N^+(0) = {1..d} and N^-(0) = {d+1..6}, reducing 2^21 to sum_{d=0}^6 2^15 = 7 * 32768 = 229,376!
//    And actually if d <= 2 or d >= 4? Wait: in a non-2-acyclic 7-vertex tournament, every vertex has d^+ >= 2 and d^- >= 2
//    (if d^-(v)<=1, say N^-(v)={u}, then V\{u,v} has 5 vertices... wait, let's not even prune d, 229,376 is instant!).

static const int N = 7;

// Check if subset mask (bits 0..6) is acyclic in digraph with out-adj out[7]
inline bool is_acyclic(const array<uint8_t, N>& out, int mask) {
    int rem = mask;
    while (rem) {
        int sink_or_src = 0;
        for (int m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((out[v] & rem) == 0) {
                sink_or_src |= (1 << v);
            }
        }
        if (!sink_or_src) return false;
        rem ^= sink_or_src;
    }
    return true;
}

// Check if digraph on 7 vertices is 2-acyclic
bool is_2acyclic(const array<uint8_t, N>& out) {
    // Partition into A and B = 127 ^ A, with 0 in A
    // Since any <=2 vertices are acyclic in an oriented digraph, only need |A| in {2,3,4,5}
    for (int A = 1; A < 128; A += 2) {
        int c = __builtin_popcount(A);
        if (c < 2 || c > 5) continue;
        if (is_acyclic(out, A) && is_acyclic(out, 127 ^ A)) return true;
    }
    return false;
}

// Canonical key for 7-vertex digraph using all 7! = 5040 permutations
uint64_t canonical_key(const array<uint8_t, N>& out) {
    // Wait: a 7-vertex oriented digraph has 21 unordered pairs, each in {0, 1, 2} -> 3^21 < 2^34, fits in uint64_t!
    // Better: 42 bits of adjacency matrix (7*6 = 42 bits) fits in uint64_t!
    // Precompute permutations once.
    static vector<array<int, N>> perms;
    if (perms.empty()) {
        array<int, N> p = {0,1,2,3,4,5,6};
        do { perms.push_back(p); } while (next_permutation(p.begin(), p.end()));
    }
    // Use out-degree + in-degree signature to prune permutations!
    array<int, N> sig;
    for (int i = 0; i < N; ++i) {
        int d_out = __builtin_popcount(out[i]);
        int d_in = 0;
        for (int j = 0; j < N; ++j) if ((out[j] >> i) & 1) d_in++;
        sig[i] = d_out * 8 + d_in;
    }
    array<int, N> sorted_sig = sig;
    sort(sorted_sig.begin(), sorted_sig.end());

    uint64_t best = UINT64_MAX;
    for (const auto& p : perms) {
        bool ok = true;
        for (int i = 0; i < N; ++i) {
            if (sig[p[i]] != sorted_sig[i]) { ok = false; break; }
        }
        if (!ok) continue;
        uint64_t key = 0;
        for (int i = 0; i < N; ++i) {
            int pi = p[i];
            for (int j = 0; j < N; ++j) {
                if (i == j) continue;
                key = (key << 1) | ((out[pi] >> p[j]) & 1);
            }
        }
        if (key < best) best = key;
    }
    return best;
}

// Find all QKs of digraph
vector<uint8_t> get_qks(const array<uint8_t, N>& out) {
    vector<uint8_t> qks;
    for (int mask = 1; mask < 128; ++mask) {
        // independent?
        bool indep = true;
        uint8_t n1 = 0;
        for (int m = mask; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if (out[v] & mask) { indep = false; break; }
            n1 |= out[v];
        }
        if (!indep) continue;
        uint8_t cov = mask | n1;
        uint8_t n2 = 0;
        for (int m = n1; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            n2 |= out[v];
        }
        if ((cov | n2) == 127) qks.push_back((uint8_t)mask);
    }
    return qks;
}

bool has_2cover(const array<uint8_t, N>& out, const vector<uint8_t>& qks) {
    vector<uint8_t> np(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) {
        uint8_t c = qks[i];
        for (int m = qks[i]; m; m &= m - 1) c |= out[__builtin_ctz(m)];
        np[i] = c;
    }
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i + 1; j < qks.size(); ++j)
            if ((qks[i] & qks[j]) == 0 && (np[i] | np[j]) == 127)
                return true;
    return false;
}

int main() {
    unordered_set<uint64_t> seen_tourn;
    vector<array<uint8_t, N>> non2_tourns;

    // Enumerate all 7-vertex tournaments with N^+(0) = {1..d}
    for (int d = 0; d <= 6; ++d) {
        // 15 pairs among {1..6}
        vector<pair<int,int>> pairs;
        for (int i = 1; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                pairs.push_back({i, j});
        for (int mask = 0; mask < (1 << 15); ++mask) {
            array<uint8_t, N> out = {};
            for (int j = 1; j <= d; ++j) out[0] |= (1 << j);
            for (int j = d + 1; j < N; ++j) out[j] |= 1;
            for (int k = 0; k < 15; ++k) {
                auto [u, v] = pairs[k];
                if ((mask >> k) & 1) out[u] |= (1 << v);
                else out[v] |= (1 << u);
            }
            if (!is_2acyclic(out)) {
                uint64_t key = canonical_key(out);
                if (seen_tourn.insert(key).second) {
                    non2_tourns.push_back(out);
                }
            }
        }
    }
    cout << "Non-2-acyclic 7-vertex tournaments (up to iso): " << non2_tourns.size() << "\n";

    // Now BFS/DFS deleting arcs from non2_tourns to find ALL non-2-acyclic 7-vertex oriented digraphs!
    unordered_set<uint64_t> seen_all = seen_tourn;
    vector<array<uint8_t, N>> all_non2 = non2_tourns;
    size_t head = 0;
    while (head < all_non2.size()) {
        auto cur = all_non2[head++];
        for (int u = 0; u < N; ++u) {
            for (int m = cur[u]; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                auto nxt = cur;
                nxt[u] ^= (1 << v);
                if (!is_2acyclic(nxt)) {
                    uint64_t key = canonical_key(nxt);
                    if (seen_all.insert(key).second) {
                        all_non2.push_back(nxt);
                    }
                }
            }
        }
    }

    cout << "TOTAL non-2-acyclic 7-vertex oriented digraphs (up to iso): " << all_non2.size() << "\n";
    int no_2cover = 0;
    for (size_t idx = 0; idx < all_non2.size(); ++idx) {
        const auto& out = all_non2[idx];
        int arcs = 0, max_din = 0, min_din = 7, max_dout = 0, min_dout = 7;
        for (int i = 0; i < N; ++i) {
            int dout = __builtin_popcount(out[i]);
            int din = 0;
            for (int j = 0; j < N; ++j) if ((out[j] >> i) & 1) din++;
            arcs += dout;
            max_din = max(max_din, din);
            min_din = min(min_din, din);
            max_dout = max(max_dout, dout);
            min_dout = min(min_dout, dout);
        }
        auto qks = get_qks(out);
        bool c2 = has_2cover(out, qks);
        if (!c2) no_2cover++;
        cout << "  #" << idx << ": arcs=" << arcs
             << " d-=[" << min_din << "," << max_din << "]"
             << " d+=[" << min_dout << "," << max_dout << "]"
             << " #QKs=" << qks.size()
             << " 2Cover=" << (c2 ? "YES" : "NO");
        if (!c2) {
            cout << " adj=[";
            for (int i = 0; i < N; ++i) cout << (int)out[i] << (i+1<N?",":"");
            cout << "]";
        }
        cout << "\n";
    }
    cout << "Without 2-Cover: " << no_2cover << " / " << all_non2.size() << "\n";
    return 0;
}
