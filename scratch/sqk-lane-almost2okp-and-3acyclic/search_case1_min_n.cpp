#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

// Search for oriented SC 3-acyclic digraphs failing Case-1
// (i.e. NO 3-acyclic partition A1 u A2 u A3 has D[A1 u A2] source-free).
// Also verify P7^ori (n=15) and check smaller orders n = 10..14!

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    bool is_sc() const {
        // BFS from 0 in out and in
        auto reach = [&](const vector<u64>& adj) {
            u64 vis = 1ULL, q = 1ULL;
            while (q) {
                int u = __builtin_ctzll(q); q &= q - 1;
                u64 nxt = adj[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            return vis == ((1ULL << n) - 1ULL);
        };
        return reach(out) && reach(in);
    }
    bool is_acyclic(u64 mask) const {
        u64 rem = mask;
        while (rem) {
            u64 srcs = 0;
            u64 tmp = rem;
            while (tmp) {
                int v = __builtin_ctzll(tmp); tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1ULL << v);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    bool is_sf_mask(u64 mask) const {
        u64 tmp = mask;
        while (tmp) {
            int v = __builtin_ctzll(tmp); tmp &= tmp - 1;
            if ((in[v] & mask) == 0) return false;
        }
        return true;
    }
};

// Check if D has ANY 3-acyclic partition (A1, A2, A3) with H = A1 u A2 source-free.
// Equivalent to: exists acyclic A3 (possibly empty) such that D - A3 is 2-acyclic AND source-free!
bool has_case1_partition(const Digraph& D) {
    int n = D.n;
    int N = 1 << n;
    vector<uint8_t> acyc(N, 0);
    acyc[0] = 1;
    for (int m = 1; m < N; m++) {
        // m is acyclic iff some v in m has no in-neighbor in m and m^(1<<v) is acyclic
        for (int v = 0; v < n; v++) {
            if (((m >> v) & 1) && (D.in[v] & m) == 0) {
                if (acyc[m ^ (1 << v)]) { acyc[m] = 1; break; }
            }
        }
    }
    // Check if exists acyclic A3 such that H = all ^ A3 is source-free AND 2-acyclic
    int all = N - 1;
    for (int a3 = 0; a3 < N; a3++) {
        if (!acyc[a3]) continue;
        int H = all ^ a3;
        if (H == 0) continue;
        if (!D.is_sf_mask(H)) continue;
        // Is H 2-acyclic? Check subsets A1 of H
        for (int a1 = H; ; a1 = (a1 - 1) & H) {
            if (acyc[a1] && acyc[H ^ a1]) return true;
            if (a1 == 0) break;
        }
    }
    return false;
}

// Build P7^ori (n=15) from Lane 129:
// P7 on {0..6}: i -> j iff (j-i) mod 7 in {1,2,4}.
// For each i in 0..6, twin/partner 7+i? Let's check exact construction of P7^+ (n=14) and P7^ori (n=15)!
// In P7^+ (n=14): 0..6 is P7, 7+i is a vertex with arcs i <-> 7+i? No, P7^+ has 7+i as sink/partner!
// Actually in Lane 148: QKs on P7^+ (n=14) are [0,8,10,12,13], [1,7,11,13], [4,7,8,9,10], [6,9,11,12].
// Notice: in [0, 8, 10, 12, 13], 0 is paired with {7+1, 7+3, 7+5, 7+6}, i.e. 7+j for j NOT in {0, 2, 4} = {0} u {2,4}?
// Wait: in P7, N^+(0) = {1, 2, 4}, N^-(0) = {3, 5, 6}!
// In [0, 8, 10, 12, 13]: 8=7+1, 10=7+3, 12=7+5, 13=7+6! Wait: 7+0, 7+2, 7+4 are missing!
// That means 0 is adjacent to 7+0, 7+2, 7+4! Wait: {0, 2, 4} = {0} u {2, 4}?
// Let's check [1, 7, 11, 13]: 7=7+0, 11=7+4, 13=7+6 -> missing 7+1, 7+2, 7+3, 7+5!
// Oh! {0, 1, 2, 3, 4, 5, 6} -> in P7^+: each i has i -> 7+i (or 7+i <-> i) AND maybe 7+i -> N^+(i)?
// Let's test small modifications of P7 (blowing up / subdividing digons in P7^{<->}!)

int main() {
    // Test P7 (n=7) itself!
    Digraph P7(7);
    for (int i = 0; i < 7; i++)
        for (int d : {1, 2, 4}) P7.add_arc(i, (i + d) % 7);
    cout << "P7 (n=7): SC=" << P7.is_sc() << " has_case1=" << has_case1_partition(P7) << "\n";

    // Build P7^{<->} (n=14): P7 on 0..6, plus 7..13 where i <-> 7+i (7 digons), and 7+i has no other arcs?
    // Wait: if 7+i <-> i only, then 0..6 is still P7, and any QK must pick either i or 7+i?
    // Let's check! If i <-> 7+i, then in P7^{<->}, if Q contains i (1 vertex in P7), it 1-reaches N^+(i) and 7+i,
    // 2-reaches N^-(i) (since P7 is a king tournament!) AND 2-reaches 7+j for j in N^+(i),
    // and DOES NOT 2-reach 7+j for j in N^-(i)! So Q MUST contain 7+j for ALL j in N^-(i)!
    // Thus EVERY QK of P7^{<->} is either:
    //  - {i} u {7+j : j in N^-(i)} (size 4), OR
    //  - {7+0, ..., 7+6} (size 7)!
    // Check disjointness of two QKs: {i} u {7+N^-(i)} and {i'} u {7+N^-(i')} ALWAYS intersect because
    // in P7 (a (7,3,1)-design!), N^-(i) cap N^-(i') has size 1!
    // AND {7..13} intersects every {i} u {7+N^-(i)}!
    // SO P7^{<->} HAS ZERO DISJOINT QK PAIRS!!
    // AND to make it ORIENTED (P7^{ori}, n=15): add ONE vertex 14, and replace each digon i <-> 7+i
    // by a directed 3-cycle i -> 7+i -> 14 -> i? Wait: 14 -> i -> 7+i -> 14!
    // Let's check P7^{<->} (n=14) and P7^{ori} (n=15) right now!
    Digraph P7dig(14);
    for (int i = 0; i < 7; i++) {
        for (int d : {1, 2, 4}) P7dig.add_arc(i, (i + d) % 7);
        P7dig.add_arc(i, 7 + i);
        P7dig.add_arc(7 + i, i);
    }
    cout << "P7^{<->} (n=14): SC=" << P7dig.is_sc() << " has_case1=" << has_case1_partition(P7dig) << "\n";

    Digraph P7ori(15);
    for (int i = 0; i < 7; i++) {
        for (int d : {1, 2, 4}) P7ori.add_arc(i, (i + d) % 7);
        P7ori.add_arc(i, 7 + i);
        P7ori.add_arc(7 + i, 14);
        P7ori.add_arc(14, i);
    }
    cout << "P7^{ori} (n=15): SC=" << P7ori.is_sc() << " has_case1=" << has_case1_partition(P7ori) << "\n";

    // Wait: what if we delete k vertices of {7..13} from P7^{ori} (keeping only m of the 7 pendants)?
    // Let's test P7^{ori}_m on n = 8 + m vertices (m = 1..7) -> n = 9..15!!
    for (int m = 1; m <= 7; m++) {
        int n = 8 + m;
        Digraph G(n);
        int hub = 7 + m;
        for (int i = 0; i < 7; i++) {
            for (int d : {1, 2, 4}) G.add_arc(i, (i + d) % 7);
            G.add_arc(hub, i);
        }
        for (int i = 0; i < m; i++) {
            G.add_arc(i, 7 + i);
            G.add_arc(7 + i, hub);
        }
        cout << "P7^ori_m (m=" << m << ", n=" << n << "): SC=" << G.is_sc()
             << " has_case1=" << has_case1_partition(G) << "\n";
    }
    return 0;
}
