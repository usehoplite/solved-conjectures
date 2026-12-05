#include <iostream>
#include <vector>
#include <algorithm>
#include <set>
#include <cstdint>

// Check if a 4-vertex digraph (given by 4x4 bitmask adj[0..3]) is OKP.
// A 4-vertex digraph is OKP iff it has no induced oriented C3 AND is not K4* (the 6 labeled 4v kernel-free digraphs).
// Let's just check directly if every nonempty subset S of {0..3} has an out-kernel!
bool is_okp4(const int adj[4]) {
    int both[4];
    for (int i = 0; i < 4; ++i) {
        int in_i = 0;
        for (int j = 0; j < 4; ++j) if ((adj[j] >> i) & 1) in_i |= (1 << j);
        both[i] = adj[i] | in_i | (1 << i);
    }
    // Enumerate independent sets K (1..15)
    int has_kern = 0;
    for (int K = 1; K < 16; ++K) {
        bool ind = true;
        for (int i = 0; i < 4; ++i) {
            if ((K >> i) & 1) {
                if (K & (both[i] ^ (1 << i))) { ind = false; break; }
            }
        }
        if (!ind) continue;
        int dom = K;
        for (int i = 0; i < 4; ++i) if ((K >> i) & 1) dom |= adj[i];
        int extra = dom & ~K;
        for (int s = extra; ; s = (s - 1) & extra) {
            has_kern |= (1 << (K | s));
            if (s == 0) break;
        }
    }
    return has_kern == 0xFFFE; // bits 1..15 all set
}

bool is_okp_small(int k, const int adj[]) {
    if (k <= 2) return true;
    int both[7];
    for (int i = 0; i < k; ++i) {
        int in_i = 0;
        for (int j = 0; j < k; ++j) if ((adj[j] >> i) & 1) in_i |= (1 << j);
        both[i] = adj[i] | in_i | (1 << i);
    }
    std::vector<uint8_t> has_kern(1 << k, 0);
    for (int K = 1; K < (1 << k); ++K) {
        bool ind = true;
        for (int i = 0; i < k; ++i) {
            if ((K >> i) & 1) {
                if (K & (both[i] ^ (1 << i))) { ind = false; break; }
            }
        }
        if (!ind) continue;
        int dom = K;
        for (int i = 0; i < k; ++i) if ((K >> i) & 1) dom |= adj[i];
        int extra = dom & ~K;
        for (int s = extra; ; s = (s - 1) & extra) {
            has_kern[K | s] = 1;
            if (s == 0) break;
        }
    }
    for (int S = 1; S < (1 << k); ++S) if (!has_kern[S]) return false;
    return true;
}

uint64_t canon5(const int adj[5]) {
    int perm[5] = {0, 1, 2, 3, 4};
    uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 5; ++i) {
            for (int j = 0; j < 5; ++j) {
                if (i == j) continue;
                code = (code << 1) | ((adj[perm[i]] >> perm[j]) & 1);
            }
        }
        if (code < best) best = code;
    } while (std::next_permutation(perm, perm + 5));
    return best;
}

int main() {
    // Step 1: Enumerate all 4^10 = 1,048,576 5-vertex digraphs (including digons)
    // Find all whose EVERY 4-subset is non-OKP.
    int pairs[10][2];
    int idx = 0;
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j) {
            pairs[idx][0] = i;
            pairs[idx][1] = j;
            idx++;
        }

    std::set<uint64_t> seen;
    std::vector<std::vector<int>> blocking_W;
    for (int code = 0; code < (1 << 20); ++code) {
        int adj[5] = {0, 0, 0, 0, 0};
        for (int p = 0; p < 10; ++p) {
            int s = (code >> (2 * p)) & 3;
            if (s & 1) adj[pairs[p][0]] |= (1 << pairs[p][1]);
            if (s & 2) adj[pairs[p][1]] |= (1 << pairs[p][0]);
        }
        bool all_bad = true;
        for (int skip = 0; skip < 5; ++skip) {
            int sub[4] = {0, 0, 0, 0};
            int mp[5], c = 0;
            for (int i = 0; i < 5; ++i) if (i != skip) mp[i] = c++;
            for (int i = 0; i < 5; ++i) {
                if (i == skip) continue;
                for (int j = 0; j < 5; ++j) {
                    if (j == skip) continue;
                    if ((adj[i] >> j) & 1) sub[mp[i]] |= (1 << mp[j]);
                }
            }
            if (is_okp4(sub)) { all_bad = false; break; }
        }
        if (all_bad) {
            uint64_t c = canon5(adj);
            if (seen.insert(c).second) {
                blocking_W.push_back({adj[0], adj[1], adj[2], adj[3], adj[4]});
            }
        }
    }
    std::cout << "Total non-isomorphic 5-vertex digraphs (incl. digons) where EVERY 4-subset is non-OKP: "
              << blocking_W.size() << "\n";
    for (size_t i = 0; i < blocking_W.size(); ++i) {
        int digons = 0, nonedges = 0;
        for (int a = 0; a < 5; ++a)
            for (int b = a + 1; b < 5; ++b) {
                int ab = (blocking_W[i][a] >> b) & 1;
                int ba = (blocking_W[i][b] >> a) & 1;
                if (ab && ba) digons++;
                if (!ab && !ba) nonedges++;
            }
        std::cout << "  W[" << i << "]: digons=" << digons << ", nonedges=" << nonedges << ", adj=[";
        for (int a = 0; a < 5; ++a) std::cout << blocking_W[i][a] << (a < 4 ? "," : "");
        std::cout << "]\n";
    }

    // Step 2: For each blocking W, check if ANY 7-vertex digraph with non-edge {5, 6} extending W is non-Two-KP!
    // Notice: if {5, 6} is a non-edge, then for every OKP triple T in W (there are >= 5 of them!),
    // the 4-set {5, 6} u (W \ T) has a non-edge {5, 6}, so it is NOT K4*!
    // Thus {5, 6} u (W \ T) is non-OKP iff (W \ T) forms an induced oriented C3 with 5 OR with 6!
    // Let's check for each W: which pairs (a, b) = W \ T (for OKP triples T) are oriented arcs in W?
    // If ANY OKP triple T has W \ T being a digon or non-edge, then {5, 6} u (W \ T) has NO induced C3 at all,
    // so it is ALWAYS OKP, hence D is ALWAYS Two-KP!
    // Otherwise, for each pair e_i = (a_i, b_i) = W \ T_i (an oriented arc a_i -> b_i),
    // to block T_i vs {5, 6} u e_i, EITHER vertex 5 forms a C3 with e_i (b_i -> 5 -> a_i, no reverse)
    // OR vertex 6 forms a C3 with e_i (b_i -> 6 -> a_i, no reverse)!
    int total_non_twokp = 0;
    for (size_t wi = 0; wi < blocking_W.size(); ++wi) {
        const auto& W = blocking_W[wi];
        // Find all OKP triples T in W
        std::vector<std::pair<int,int>> req_pairs;
        bool auto_twokp = false;
        for (int a = 0; a < 5; ++a) {
            for (int b = a + 1; b < 5; ++b) {
                // T = W \ {a, b}
                int tverts[3], tc = 0;
                for (int x = 0; x < 5; ++x) if (x != a && x != b) tverts[tc++] = x;
                int tadj[3] = {0, 0, 0};
                for (int i = 0; i < 3; ++i)
                    for (int j = 0; j < 3; ++j)
                        if ((W[tverts[i]] >> tverts[j]) & 1) tadj[i] |= (1 << j);
                if (is_okp_small(3, tadj)) {
                    int ab = (W[a] >> b) & 1;
                    int ba = (W[b] >> a) & 1;
                    if (ab == ba) {
                        auto_twokp = true;
                        break;
                    }
                    if (ab) req_pairs.push_back({a, b});
                    else req_pairs.push_back({b, a});
                }
            }
            if (auto_twokp) break;
        }
        if (auto_twokp) {
            std::cout << "  W[" << wi << "]: AUTOMATICALLY Two-KP for ALL non-edge extensions (digon/non-edge complement of OKP triple)!\n";
            continue;
        }
        // For this W, we must assign each arc (a->b) in req_pairs to either u=5 or v=6
        // such that u (or v) has b -> u -> a (oriented, no reverse!).
        // Check all 2^{|req_pairs|} assignments (|req_pairs| <= 7)!
        int m = (int)req_pairs.size();
        int valid_blocks = 0;
        for (int mask = 0; mask < (1 << m); ++mask) {
            // state[0][x] = required relation of u=5 with x (0=free, 1=5->x, 2=x->5)
            int st[2][5] = {{0,0,0,0,0}, {0,0,0,0,0}};
            bool ok = true;
            for (int i = 0; i < m; ++i) {
                int who = (mask >> i) & 1;
                int a = req_pairs[i].first;
                int b = req_pairs[i].second;
                // Need who -> a (1) and b -> who (2)
                if (st[who][a] == 2 || st[who][b] == 1) { ok = false; break; }
                st[who][a] = 1;
                st[who][b] = 2;
            }
            if (ok) {
                valid_blocks++;
                // Even if this blocks all {T, {5,6}u(W\T)} splits, check if ANY other 3+4 split works!
                // Build a 7-vertex digraph with these forced arcs (and free arcs left 0) and check if Two-KP!
                int adj7[7] = {W[0], W[1], W[2], W[3], W[4], 0, 0};
                for (int who = 0; who < 2; ++who) {
                    int vtx = 5 + who;
                    for (int x = 0; x < 5; ++x) {
                        if (st[who][x] == 1) adj7[vtx] |= (1 << x);
                        else if (st[who][x] == 2) adj7[x] |= (1 << vtx);
                    }
                }
                // Check if this partial assignment already forces non-Two-KP or if we need to search free arcs
                int free_cnt = 0;
                for (int who = 0; who < 2; ++who)
                    for (int x = 0; x < 5; ++x)
                        if (st[who][x] == 0) free_cnt++;
                if (valid_blocks <= 3) {
                    std::cout << "  W[" << wi << "] has blocking assignment (m=" << m << ", free_pairs=" << free_cnt << ")\n";
                }
            }
        }
        std::cout << "  W[" << wi << "]: |req_pairs|=" << m << ", valid_blocks=" << valid_blocks << "\n";
    }
    return 0;
}
