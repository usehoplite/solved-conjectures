#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; i++) if (in[i] == 0) return false; return true; }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == ((1u << n) - 1u);
    }
};

Digraph induced_sub(const Digraph& D, uint32_t keep_mask) {
    vector<int> idx;
    for (int i = 0; i < D.n; i++) if ((keep_mask >> i) & 1u) idx.push_back(i);
    Digraph H(idx.size());
    for (size_t i = 0; i < idx.size(); i++)
        for (size_t j = 0; j < idx.size(); j++)
            if (D.has_arc(idx[i], idx[j])) H.add_arc(i, j);
    return H;
}

// SP-MaxProp (Rules 1-5): S[v] is a 3-bit mask: bit 0 = state 0 (neither), bit 1 = Q1, bit 2 = Q2
bool sp_maxprop(const Digraph& D, vector<int>& S) {
    int n = D.n;
    // Precompute N^{-2}[v]
    vector<uint32_t> n1in(n, 0), n2in(n, 0), undir(n, 0);
    for (int v = 0; v < n; v++) {
        n1in[v] = D.in[v] | (1u << v);
        undir[v] = D.in[v] | D.out[v];
    }
    for (int v = 0; v < n; v++) {
        uint32_t r = n1in[v];
        for (uint32_t m = D.in[v]; m; m &= m - 1) r |= n1in[__builtin_ctz(m)];
        n2in[v] = r;
    }
    bool changed = true;
    while (changed) {
        changed = false;
        for (int v = 0; v < n; v++) if (S[v] == 0) return false;
        // Rule 1: Independence (if v forced to Q1, neighbors cannot be Q1; same for Q2)
        for (int v = 0; v < n; v++) {
            if (S[v] == 2) {
                for (uint32_t m = undir[v]; m; m &= m - 1) {
                    int u = __builtin_ctz(m);
                    if (S[u] & 2) { S[u] &= ~2; changed = true; if (!S[u]) return false; }
                }
            } else if (S[v] == 4) {
                for (uint32_t m = undir[v]; m; m &= m - 1) {
                    int u = __builtin_ctz(m);
                    if (S[u] & 4) { S[u] &= ~4; changed = true; if (!S[u]) return false; }
                }
            }
        }
        // Rule 2: 1-coverage (N^-[v] must intersect Q1 U Q2)
        for (int v = 0; v < n; v++) {
            int cnt = 0, last = -1;
            for (uint32_t m = n1in[v]; m; m &= m - 1) {
                int u = __builtin_ctz(m);
                if (S[u] & 6) { cnt++; last = u; }
            }
            if (cnt == 0) return false;
            if (cnt == 1 && (S[last] & 1)) { S[last] &= ~1; changed = true; if (!S[last]) return false; }
        }
        // Rule 3 & 4: 2-reachability for Q1 and Q2
        for (int qbit : {2, 4}) {
            for (int v = 0; v < n; v++) {
                int cnt = 0, last = -1;
                for (uint32_t m = n2in[v]; m; m &= m - 1) {
                    int u = __builtin_ctz(m);
                    if (S[u] & qbit) { cnt++; last = u; }
                }
                if (cnt == 0) return false;
                if (cnt == 1 && S[last] != qbit) { S[last] = qbit; changed = true; }
            }
        }
        // Rule 5: Mutual Maximality (if v is 0, v must have an undir neighbor in Q1 AND one in Q2)
        for (int v = 0; v < n; v++) {
            for (int qbit : {2, 4}) {
                int cnt = 0, last = -1;
                for (uint32_t m = undir[v]; m; m &= m - 1) {
                    int u = __builtin_ctz(m);
                    if (S[u] & qbit) { cnt++; last = u; }
                }
                if (cnt == 0 && (S[v] & 1)) {
                    S[v] &= ~1; changed = true; if (!S[v]) return false;
                } else if (S[v] == 1 && cnt == 1 && S[last] != qbit) {
                    S[last] = qbit; changed = true;
                }
            }
        }
    }
    return true;
}

// SP-MaxProp2: depth-1 case-split intersection
bool sp_maxprop2(const Digraph& D, vector<int>& S) {
    if (!sp_maxprop(D, S)) return false;
    int n = D.n;
    bool changed = true;
    while (changed) {
        changed = false;
        for (int v = 0; v < n; v++) {
            if (__builtin_popcount(S[v]) <= 1) continue;
            vector<int> inter(n, 0);
            int valid_branches = 0;
            for (int b : {1, 2, 4}) {
                if (!(S[v] & b)) continue;
                vector<int> T = S;
                T[v] = b;
                if (sp_maxprop(D, T)) {
                    valid_branches++;
                    for (int i = 0; i < n; i++) inter[i] |= T[i];
                }
            }
            if (valid_branches == 0) return false;
            for (int i = 0; i < n; i++) {
                if (S[i] != inter[i]) { S[i] = inter[i]; changed = true; }
            }
            if (changed) { if (!sp_maxprop(D, S)) return false; }
        }
    }
    return true;
}

// Reduction 1: SVD-SPMaxProp (delete vertex x if H = D - x is SF and every mut-max Strong-P pair of H lifts!)
bool try_svd(const Digraph& D, Digraph& nextD) {
    int n = D.n;
    uint32_t all = (1u << n) - 1u;
    for (int x = 0; x < n; x++) {
        // Check H = D - x is SF
        Digraph H = induced_sub(D, all ^ (1u << x));
        if (!H.is_sf()) continue;
        // Map original vertices != x to H indices
        vector<int> toH(n, -1);
        int idx = 0;
        for (int i = 0; i < n; i++) if (i != x) toH[i] = idx++;
        // Compute H-masks of N^-(x) and N^{-2}(x) in D
        uint32_t in1H = 0, in2H = 0;
        for (uint32_t m = D.in[x]; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            in1H |= (1u << toH[u]);
            in2H |= (1u << toH[u]);
            for (uint32_t m2 = D.in[u]; m2; m2 &= m2 - 1) {
                int w = __builtin_ctz(m2);
                if (w != x) in2H |= (1u << toH[w]);
            }
        }
        // Check if SP-MaxProp2 on H certifies:
        // (a) x is 1-covered: N^-(x) intersects Q1 U Q2 (i.e. setting all in1H to state 0 is UNSAT!)
        // (b) x is 2-reached by Q1: setting all in2H to not-Q1 is UNSAT!
        // (By symmetry Q1 <-> Q2, (b) also certifies Q2!)
        vector<int> S1(H.n, 7);
        for (int u = 0; u < H.n; u++) if ((in1H >> u) & 1u) S1[u] = 1;
        if (sp_maxprop2(H, S1)) continue; // could leave x uncovered!
        vector<int> S2(H.n, 7);
        for (int u = 0; u < H.n; u++) if ((in2H >> u) & 1u) S2[u] &= ~2;
        if (sp_maxprop2(H, S2)) continue; // could leave x un-2-reached by Q1!
        nextD = H;
        return true;
    }
    return false;
}

// Reduction 2: ArcDel-Repair-SPMaxProp (delete arc a->b if d^-(b)>=2 and {a,b}<=Q1 is either UNSAT or repairable!)
bool try_arcdel_repair(const Digraph& D, Digraph& nextD) {
    int n = D.n;
    for (int a = 0; a < n; a++) {
        for (int b = 0; b < n; b++) {
            if (!D.has_arc(a, b)) continue;
            if (__builtin_popcount(D.in[b]) < 2) continue;
            Digraph H = D;
            H.out[a] &= ~(1u << b);
            H.in[b] &= ~(1u << a);
            vector<int> S(n, 7);
            S[a] = 2; S[b] = 2; // assume {a, b} <= Q1
            if (!sp_maxprop2(H, S)) {
                nextD = H; return true; // Plain ArcDel-SPMaxProp!
            }
            // Check repairability when {a, b} <= Q1:
            // Need every z in N^{++}_D(b) \ N^{+2}_D[a] to be certified in N^{+2}_D[Q1 \ {b}]!
            uint32_t n2a = (1u << a) | D.out[a];
            for (uint32_t m = D.out[a]; m; m &= m - 1) n2a |= D.out[__builtin_ctz(m)];
            uint32_t n2b_only = 0;
            for (uint32_t m = D.out[b]; m; m &= m - 1) n2b_only |= D.out[__builtin_ctz(m)];
            n2b_only &= ~n2a;

            bool q1_2reach_ok = true;
            for (uint32_t m = n2b_only; m; m &= m - 1) {
                int z = __builtin_ctz(m);
                // Check if z is forced to be 2-reached by Q1 \ {b}:
                // Set all vertices in N^{-2}_D[z] \ {b} to not-Q1 and check UNSAT!
                uint32_t in2z = (1u << z) | D.in[z];
                for (uint32_t m2 = D.in[z]; m2; m2 &= m2 - 1) in2z |= D.in[__builtin_ctz(m2)];
                in2z &= ~(1u << b);
                vector<int> T = S;
                for (int u = 0; u < n; u++) if ((in2z >> u) & 1u) T[u] &= ~2;
                if (sp_maxprop2(H, T)) { q1_2reach_ok = false; break; }
            }
            if (!q1_2reach_ok) continue;

            // Option 1: Drop-b (every w in N^+_D(b) is 1-covered by (Q1 \ {b}) U Q2)
            bool drop_ok = true;
            for (uint32_t m = D.out[b]; m; m &= m - 1) {
                int w = __builtin_ctz(m);
                uint32_t in1w = ((1u << w) | D.in[w]) & ~(1u << b);
                vector<int> T = S;
                for (int u = 0; u < n; u++) if ((in1w >> u) & 1u) T[u] &= ~6; // force to 0
                if (sp_maxprop2(H, T)) { drop_ok = false; break; }
            }
            if (drop_ok) { nextD = H; return true; }

            // Option 2: Move-b-to-Q2 (no neighbor of b except a is in Q2)
            bool move_ok = true;
            uint32_t nb = (D.out[b] | D.in[b]) & ~(1u << a);
            for (uint32_t m = nb; m; m &= m - 1) {
                int u = __builtin_ctz(m);
                if (S[u] & 4) { move_ok = false; break; }
            }
            if (move_ok) { nextD = H; return true; }
        }
    }
    return false;
}

// Check if D is reducible to base n<=4 using SVD-SPMaxProp + ArcDel-Repair-SPMaxProp
bool is_reducible(Digraph D) {
    int steps = 0;
    while (D.n > 4 && steps < 200) {
        steps++;
        Digraph nextD;
        if (try_svd(D, nextD)) { D = nextD; continue; }
        if (try_arcdel_repair(D, nextD)) { D = nextD; continue; }
        return false;
    }
    return D.n <= 4;
}

uint64_t canon6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5}; uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 6; i++) { uint32_t o = D.out[p[i]]; for (int j = 0; j < 6; j++) if ((o >> p[j]) & 1u) code |= (1ULL << (i*6 + j)); }
        if (code < best) best = code;
    } while (next_permutation(p, p+6));
    return best;
}

void print_graph(const Digraph& D, const string& label) {
    cout << "=== " << label << " (n=" << D.n << ") ===\n";
    for (int i = 0; i < D.n; i++) {
        cout << "  " << i << " -> {";
        bool f = true;
        for (int j = 0; j < D.n; j++) if (D.has_arc(i, j)) { if (!f) cout << ","; cout << j; f = false; }
        cout << "} (d-=" << __builtin_popcount(D.in[i]) << ", d+=" << __builtin_popcount(D.out[i]) << ")\n";
    }
}

int main() {
    vector<pair<int,int>> pairs6;
    for (int i = 0; i < 6; i++) for (int j = i+1; j < 6; j++) pairs6.push_back({i, j});
    unordered_set<uint64_t> seen;
    vector<Digraph> graphs6;
    int out_deg[6] = {0};
    Digraph cur(6);
    function<void(int)> dfs6 = [&](int idx) {
        if (idx == 15) {
            if (!cur.is_sf() || !cur.is_sc()) return;
            if (seen.insert(canon6(cur)).second) graphs6.push_back(cur);
            return;
        }
        int u = pairs6[idx].first, v = pairs6[idx].second;
        dfs6(idx + 1);
        if (out_deg[u] < 2) { out_deg[u]++; cur.out[u] |= (1u << v); cur.in[v] |= (1u << u); dfs6(idx + 1); cur.out[u] &= ~(1u << v); cur.in[v] &= ~(1u << u); out_deg[u]--; }
        if (out_deg[v] < 2) { out_deg[v]++; cur.out[v] |= (1u << u); cur.in[u] |= (1u << v); dfs6(idx + 1); cur.out[v] &= ~(1u << u); cur.in[u] &= ~(1u << v); out_deg[v]--; }
    };
    dfs6(0);

    int red = 0, esc = 0;
    for (size_t gi = 0; gi < graphs6.size(); gi++) {
        if (is_reducible(graphs6[gi])) red++;
        else {
            esc++;
            if (esc <= 10) print_graph(graphs6[gi], "n=6 SVD+ArcDelRepair ESCAPER #" + to_string(gi));
        }
    }
    cout << "[n=6 OriSC Delta^+<=2] SVD+ArcDelRepair reducible=" << red << "/" << graphs6.size()
         << " (escapers=" << esc << ")\n";
    return 0;
}
