#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool is_oriented() const {
        for (int i = 0; i < n; i++) if (out[i] & in[i]) return false;
        return true;
    }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_is(uint64_t mask) const {
        uint64_t m = mask;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            if (out[u] & mask) return false;
        }
        return true;
    }
    uint64_t nplus_closed(uint64_t mask) const {
        uint64_t res = mask, m = mask;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            res |= out[u];
        }
        return res;
    }
    bool is_ok(uint64_t mask) const {
        if (!is_is(mask)) return false;
        uint64_t full = (1ULL << n) - 1;
        return nplus_closed(mask) == full;
    }
    bool is_qk(uint64_t mask) const {
        if (!is_is(mask)) return false;
        uint64_t full = (1ULL << n) - 1;
        uint64_t c1 = nplus_closed(mask);
        return nplus_closed(c1) == full;
    }
};

void enum_qks_dfs(const Digraph& D, int idx, uint64_t cur, uint64_t banned, vector<uint64_t>& qks) {
    if (idx == D.n) {
        if (D.is_qk(cur)) qks.push_back(cur);
        return;
    }
    enum_qks_dfs(D, idx + 1, cur, banned, qks);
    if (!(banned & (1ULL << idx))) {
        enum_qks_dfs(D, idx + 1, cur | (1ULL << idx), banned | D.out[idx] | D.in[idx] | (1ULL << idx), qks);
    }
}

pair<int, int> count_disj(const Digraph& D, int& nqks) {
    vector<uint64_t> qks;
    enum_qks_dfs(D, 0, 0, 0, qks);
    nqks = (int)qks.size();
    uint64_t full = (1ULL << D.n) - 1;
    vector<uint64_t> cov(qks.size());
    for (size_t i = 0; i < qks.size(); i++) cov[i] = D.nplus_closed(qks[i]);
    int dqk = 0, dpc = 0;
    for (size_t i = 0; i < qks.size(); i++) {
        for (size_t j = i + 1; j < qks.size(); j++) {
            if ((qks[i] & qks[j]) == 0) {
                dqk++;
                if ((cov[i] | cov[j]) == full) dpc++;
            }
        }
    }
    return {dqk, dpc};
}

int main() {
    // Test 1: P_7^+ with 3 vertices of X dominating P_7, other 4 sinks
    // Wait: try ALL partitions of P_7 into 3 parts (assigned to x_0, x_1, x_2) and random partitions into k parts!
    cout << "=== 1. P_7^+ (n=14) with minimal oriented K->P_7 arcs ===\n";
    mt19937 rng(42);
    int best_dqk = 1e9, best_dpc = 1e9;
    for (int trial = 0; trial < 2000; trial++) {
        Digraph D(14);
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < 7; i++) for (int d : qr) D.add_arc(i, (i + d) % 7);
        for (int i = 0; i < 7; i++) D.add_arc(i, 7 + i);
        // Pick 3..7 active vertices in K to cover P_7
        int active = 3 + (rng() % 5);
        for (int j = 0; j < 7; j++) {
            int x = rng() % active;
            if (x == j) x = (x + 1) % active;
            D.add_arc(7 + x, j);
        }
        uint64_t K = ((1ULL << 7) - 1) << 7;
        if (!D.is_oriented() || !D.source_free() || !D.is_ok(K)) continue;
        int nqks;
        auto [dqk, dpc] = count_disj(D, nqks);
        if (dqk < best_dqk) {
            best_dqk = dqk;
            cout << "New best P_7^+ ori: active=" << active << " qks=" << nqks << " dqk=" << dqk << " dpc=" << dpc << "\n";
        }
        if (dpc < best_dpc) {
            best_dpc = dpc;
            cout << "New best P_7^+ ori (dpc): active=" << active << " qks=" << nqks << " dqk=" << dqk << " dpc=" << dpc << "\n";
        }
    }

    // Test 2: P_7^+ + 3 extra vertices K_extra = {y0, y1, y2} that dominate P_7 U X?
    // Wait: if K = X U Y? No, if K = X, and we add an extra set of vertices?
    // Wait: what if we take P_7^+ (14 vertices: P_7 = 0..6, X = 7..13) AND add 3 vertices Y = {14, 15, 16}
    // where Y dominates P_7, AND X is independent of Y, so K = X U Y?
    // Check: if K = X U Y, then X U Y is independent!
    // Each y_a in Y has N^-(y_a) = {a} (a in P_7), and y_a dominates a subset of P_7 (not containing a)!
    // Wait: X are ALL SINKS (no out-arcs at all!!)!
    // OH!! CHECK THAT!!
    // In D = P_7^+ U Y (n = 17, ORIENTED!):
    // - P_7 = {0..6}, X = {7..13} (i -> x_i, x_i are SINKS!)
    // - Y = {14, 15, 16} (3 vertices): 0->y0, 1->y1, 2->y2; y0->{1,2,3}, y1->{4,5}, y2->{6,0}!
    // - Is K = X U Y independent? YES!
    // - Does K = X U Y 1-dominate P_7? YES (via Y)!
    // - So K = X U Y IS AN OUT-KERNEL OF D!!
    // - AND EVERY x_i IN X IS A SINK WITH N^-(x_i) = {i}, JUST LIKE IN P_7^+!!
    // - WAIT A SECOND!! IF Q_1, Q_2 ARE DISJOINT QKs OF D, CAN THEY AVOID INTERSECTING?!
    cout << "\n=== 2. P_7^+ U Y (n=17, ORIENTED, K = X U Y is an out-kernel!) ===\n";
    {
        Digraph D(17);
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < 7; i++) for (int d : qr) D.add_arc(i, (i + d) % 7);
        for (int i = 0; i < 7; i++) D.add_arc(i, 7 + i);
        // Y = {14, 15, 16}
        D.add_arc(0, 14); D.add_arc(1, 15); D.add_arc(2, 16);
        D.add_arc(14, 1); D.add_arc(14, 2); D.add_arc(14, 3);
        D.add_arc(15, 4); D.add_arc(15, 5);
        D.add_arc(16, 6); D.add_arc(16, 0);
        uint64_t K = ((1ULL << 10) - 1) << 7;
        int nqks;
        auto [dqk, dpc] = count_disj(D, nqks);
        cout << "P_7^+ U Y3 (n=17): ori=" << D.is_oriented() << " sf=" << D.source_free()
             << " is_ok(K)=" << D.is_ok(K) << " qks=" << nqks << " dqk=" << dqk << " dpc=" << dpc << "\n";
    }

    // Test 3: What if Y = {y_0..y_6} (n=21) where i->y_i and y_i -> i+1?
    // Wait: if y_i -> i+1, then y_i 1-dominates i+1, which 2-dominates x_{i+1}!
    // WHAT IF WE MAKE Y HAVE *ONLY* 1 VERTEX? No, 1 vertex can't dominate all of P_7 AND have an in-neighbor in P_7 (oriented)!
    // WAIT A SECOND!! WHAT IF Y = {y_0, y_1} (SIZE 2!! n = 16, ORIENTED!)
    // 0 -> y_0, y_0 -> {1,2,3,4,5,6}
    // 1 -> y_1, y_1 -> {0}
    // WAIT: then y_0, y_1 STILL doesn't dominate X! So K = X U {y_0, y_1} (size 9)!
    // Wait: in P_7^+ U {y_0, y_1}, can Q_1 = {y_0, y_1} be a QK?!
    // CHECK!! y_0 -> {1..6} and y_1 -> {0}, so {y_0, y_1} 1-dominates ALL of P_7, which 2-dominates ALL of X!!
    // SO {y_0, y_1} IS A QK OF D, AND IT DOES NOT INTERSECT X!!
    // AHA!! That's why P_7^+ U Y3 ALSO had disjoint QKs: because Y3 itself 1-dominates P_7, hence 2-dominates X!
    // AND {0} U N^-(0) in X is disjoint from Y3!
    // WAIT A SECOND!! STOP AND THINK ABOUT THAT!!
    // If K = X U Y, and Y 1-dominates P_7, then Y is a QK of D (disjoint from X), and {u} U {x_j : j in N^-(u)}?
    // No, {u} U ... must ALSO 2-dominate Y!
    // Check why P_7^+ U Y3 had dqk > 0 above, and let's test if we make Y = {14, 15, 16} have arcs from X? No, K must be independent!
    // Wait: what if we put y_a -> P_7 AND ALSO add a SECOND layer?
    // Let's test! In P_7^+ U Y (n=16), what if y_0, y_1 have N^-(y_0) = {0}, N^-(y_1) = {1}?
    {
        Digraph D(16);
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < 7; i++) for (int d : qr) D.add_arc(i, (i + d) % 7);
        for (int i = 0; i < 7; i++) D.add_arc(i, 7 + i);
        D.add_arc(0, 14);
        for (int j = 1; j < 7; j++) D.add_arc(14, j);
        D.add_arc(1, 15);
        D.add_arc(15, 0);
        uint64_t K = ((1ULL << 9) - 1) << 7;
        int nqks;
        auto [dqk, dpc] = count_disj(D, nqks);
        cout << "P_7^+ U Y2 (n=16): ori=" << D.is_oriented() << " sf=" << D.source_free()
             << " is_ok(K)=" << D.is_ok(K) << " qks=" << nqks << " dqk=" << dqk << " dpc=" << dpc << "\n";
    }

    // Test 4: WAIT A SECOND! Look at WHY {y_0, y_1} worked: because {y_0, y_1} dominated P_7!
    // To prevent Q_1 = Y and Q_2 = {u} U ... from being disjoint:
    // We need NO subset of Y to dominate all of P_7 UNLESS it's so big? No, Y MUST dominate all of P_7 because X are sinks and K = X U Y is an out-kernel!
    // WAIT A MINUTE!!
    // If K is an out-kernel of an ORIENTED digraph D, let K_0 subseteq K be an inclusion-minimal subset of K that 1-dominates B = V \ K!
    // Then K_0 is ALWAYS a QK of D!! (Wait: K_0 is independent, 1-dominates all of B, and every x in K \ K_0 has an in-neighbor in B, so K_0 2-dominates x!)
    // NOW WHAT IF K_0 = K (EVERY vertex in K has a private out-neighbor in B)?!
    // In P_7^{ori, shift=1}, K_0 = K!
    // Wait: why did P_7^{ori, shift=1} have disjoint QKs? Because Q_1 = {x_0, x_2, x_4, x_6} (size 4) didn't need to be K_0!
    // WHAT IF EACH x_i IN K HAS *PRIVATE* IN-NEIGHBOR i AND *PRIVATE* OUT-NEIGHBOR j (j != i) SUCH THAT
    // WE USE A *DIRECTED* TOURNAMENT OF SIZE 7 WHERE EACH x_i ONLY GOES TO 1 VERTEX, AND WE ATTACH *TWO* SINKS x_i, x'_i?
    // No, sinks are in K \ K_0, so K_0 is STILL a QK disjoint from X!
    // WAIT A SECOND!!
    // What if K_0 has NO QK disjoint from K_0?!
    // In P_7^+ U Y2 (n=16): K_0 = {y_0, y_1} has size 2! By our 2-vertex lemma, there is ALWAYS a QK disjoint from K_0!
    // WHAT IF K_0 HAS SIZE 3 (say Y3 = {y_0, y_1, y_2}), AND WE MAKE SURE THERE IS *NO* QK DISJOINT FROM Y3?!
    // To make NO QK disjoint from Y3: we need N^-(y_0), N^-(y_1), N^-(y_2) to NOT be 1-coverable by a single vertex of P_7!
    // In P_7, {0, 3, 5}? Wait: check if there is a 3-subset {a, b, c} of P_7 that is NOT 1-dominated by ANY vertex of P_7!
    // YES!! In P_7, every vertex has 3 out-neighbors (4 closed). Take a = 0, b = 1, c = 3? Let's check ALL 3-subsets of P_7!
    cout << "\n=== 3. P_7^+ U Y3 (n=17, ORIENTED) with non-1-dominatable N^-(Y3) ===\n";
    int qr[3] = {1, 2, 4};
    int nplus7[7] = {};
    for (int i = 0; i < 7; i++) {
        nplus7[i] = (1 << i);
        for (int d : qr) nplus7[i] |= (1 << ((i + d) % 7));
    }
    for (int mask = 0; mask < 128; mask++) {
        if (__builtin_popcount(mask) != 3) continue;
        bool dom = false;
        for (int u = 0; u < 7; u++) if ((nplus7[u] & mask) == mask) dom = true;
        if (!dom) {
            vector<int> S;
            for (int i = 0; i < 7; i++) if (mask & (1 << i)) S.push_back(i);
            // Try Y3 with N^-(y_a) = {S[a]}, and y_0, y_1, y_2 partition P_7 \ {S[a]}!
            Digraph D(17);
            for (int i = 0; i < 7; i++) for (int d : qr) D.add_arc(i, (i + d) % 7);
            for (int i = 0; i < 7; i++) D.add_arc(i, 7 + i);
            for (int a = 0; a < 3; a++) D.add_arc(S[a], 14 + a);
            // Assign each j in 0..6 to one of y_0, y_1, y_2 with j != S[a]
            // Let's try 50 random assignments
            int best_dqk_s = 1e9, best_dpc_s = 1e9;
            for (int t = 0; t < 200; t++) {
                Digraph D2 = D;
                for (int j = 0; j < 7; j++) {
                    vector<int> cands;
                    for (int a = 0; a < 3; a++) if (j != S[a]) cands.push_back(a);
                    int a = cands[rng() % cands.size()];
                    D2.add_arc(14 + a, j);
                }
                int nqks;
                auto [dqk, dpc] = count_disj(D2, nqks);
                best_dqk_s = min(best_dqk_s, dqk);
                best_dpc_s = min(best_dpc_s, dpc);
                if (dqk == 0 || dpc == 0) {
                    cout << "FOUND ORIENTED CE on n=17! S={" << S[0] << "," << S[1] << "," << S[2]
                         << "} qks=" << nqks << " dqk=" << dqk << " dpc=" << dpc << "\n";
                    for (int a = 0; a < 3; a++) {
                        cout << "  y_" << a << " (in=" << S[a] << ") -> [";
                        for (int j = 0; j < 7; j++) if (D2.has_arc(14 + a, j)) cout << j << ",";
                        cout << "]\n";
                    }
                    return 0;
                }
            }
            cout << "S={" << S[0] << "," << S[1] << "," << S[2] << "}: best_dqk=" << best_dqk_s << " best_dpc=" << best_dpc_s << "\n";
            break; // P_7 is vertex/triple symmetric for non-dominated triples
        }
    }
    return 0;
}
