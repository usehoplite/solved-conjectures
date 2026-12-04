#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

// Constructively verify Theorem A (Complete k-Partite, k<=6, arbitrary digons & sinks)
// using the EXACT algorithm from our proof!
struct Digraph {
    int n;
    uint32_t out[20], in[20], all_mask;
    void init(int n_) { n = n_; all_mask = (1u << n) - 1u; for (int i = 0; i < n; ++i) out[i] = in[i] = 0; }
    void set_arc(int u, int v, bool on) {
        if (on) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool is_sf() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_qk(uint32_t Q) const {
        if (Q == 0) return false;
        uint32_t np = Q, m = Q;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if (out[u] & Q) return false;
            np |= out[u];
        }
        uint32_t npp = np, m2 = np;
        while (m2) { int u = __builtin_ctz(m2); m2 &= m2 - 1; npp |= out[u]; }
        return npp == all_mask;
    }
    uint32_t np_of(uint32_t Q) const {
        uint32_t np = Q, m = Q;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; np |= out[u]; }
        return np;
    }
};

// Find a king in a semicomplete digraph on vertices `verts`
int find_king_semicomplete(const vector<int>& verts, const uint32_t* out) {
    uint32_t mask = 0;
    for (int v : verts) mask |= (1u << v);
    int best = verts[0], best_deg = -1;
    for (int v : verts) {
        int d = __builtin_popcount(out[v] & mask);
        if (d > best_deg) { best_deg = d; best = v; }
    }
    return best;
}

pair<uint32_t, uint32_t> construct_thm_A(const Digraph& D, int k, const vector<uint32_t>& parts) {
    // Build quotient T(D) on 0..k-1
    uint32_t tout[8] = {}, tin[8] = {};
    for (int i = 0; i < k; ++i) {
        uint32_t np_i = D.np_of(parts[i]);
        for (int j = 0; j < k; ++j) {
            if (i == j) continue;
            if ((parts[j] & np_i) == parts[j]) {
                tout[i] |= (1u << j);
                tin[j] |= (1u << i);
            }
        }
    }
    // Check if T(D) has a source s
    int src = -1;
    for (int i = 0; i < k; ++i) if (tin[i] == 0) { src = i; break; }
    if (src != -1) {
        // Case 2: T(D) has a source src
        for (int j = 0; j < k; ++j) {
            if (j != src && D.is_qk(parts[j])) return {parts[src], parts[j]};
        }
        // Subcase 2b: find inclusion-minimal QK Q1 <= parts[src], set Q2 = parts[src] \ Q1
        uint32_t Q1 = parts[src];
        bool shrunk = true;
        while (shrunk) {
            shrunk = false;
            uint32_t m = Q1;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                if (D.is_qk(Q1 ^ (1u << u))) { Q1 ^= (1u << u); shrunk = true; break; }
            }
        }
        uint32_t Q2 = parts[src] ^ Q1;
        return {Q1, Q2};
    }
    // Case 1: T(D) is source-free semicomplete on k<=6 vertices
    // Find source SCC S of T(D)
    uint32_t allT = (1u << k) - 1u;
    vector<int> S;
    for (int i = 0; i < k; ++i) {
        uint32_t vis = 1u << i, q = 1u << i;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nx = tout[u] & ~vis; vis |= nx; q |= nx; }
        if (vis == allT) S.push_back(i);
    }
    uint32_t Smask = 0;
    for (int i : S) Smask |= (1u << i);
    // Pick u in S of max out-degree in S
    int u = find_king_semicomplete(S, tout);
    uint32_t Rmask = Smask & ~(tout[u] | (1u << u));
    int rcnt = __builtin_popcount(Rmask);
    int v = -1;
    if (rcnt == 0) {
        // Pick any second king of S
        for (int cand : S) {
            if (cand == u) continue;
            uint32_t r = (tout[cand] & Smask) | (1u << cand);
            uint32_t o = tout[cand] & Smask;
            while (o) { int w = __builtin_ctz(o); o &= o - 1; r |= (tout[w] & Smask); }
            if (r == Smask) { v = cand; break; }
        }
    } else if (rcnt == 1) {
        int x = __builtin_ctz(Rmask);
        vector<int> Z;
        for (int w : S) if (w == x || ((tout[w] >> x) & 1u)) Z.push_back(w);
        v = find_king_semicomplete(Z, tout);
    } else {
        int x = __builtin_ctz(Rmask);
        int y = __builtin_ctz(Rmask ^ (1u << x));
        if (!((tout[x] >> y) & 1u)) swap(x, y);
        // Check if x is king of S
        uint32_t rx = (tout[x] & Smask) | (1u << x), ox = tout[x] & Smask;
        while (ox) { int w = __builtin_ctz(ox); ox &= ox - 1; rx |= (tout[w] & Smask); }
        if (rx == Smask) {
            v = x;
        } else {
            vector<int> Z;
            for (int w : S) if (((tout[w] >> x) & 1u) && ((tout[w] >> y) & 1u)) Z.push_back(w);
            v = find_king_semicomplete(Z, tout);
        }
    }
    return {parts[u], parts[v]};
}

int main() {
    mt19937_64 rng(20261204777ULL);
    int tested = 0, failed = 0, case1_cnt = 0, case2_cnt = 0;
    for (int k : {2, 3, 4, 5, 6}) {
        for (int trial = 0; trial < 10000; ++trial) {
            int n = k + (rng() % 9);
            if (n > 16) n = 16;
            bool digons = (trial % 2 == 1);
            vector<int> col(n);
            for (int i = 0; i < k; ++i) col[i] = i;
            for (int i = k; i < n; ++i) col[i] = rng() % k;
            vector<uint32_t> parts(k, 0);
            for (int i = 0; i < n; ++i) parts[col[i]] |= (1u << i);
            Digraph D; D.init(n);
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (col[i] == col[j]) continue;
                    int r = rng() % (digons ? 3 : 2);
                    if (r == 0) D.set_arc(i, j, true);
                    else if (r == 1) D.set_arc(j, i, true);
                    else { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                }
            }
            if (!D.is_sf()) continue;
            tested++;
            auto [Q1, Q2] = construct_thm_A(D, k, parts);
            bool ok = D.is_qk(Q1) && D.is_qk(Q2) && ((Q1 & Q2) == 0) && ((D.np_of(Q1) | D.np_of(Q2)) == D.all_mask);
            if (!ok) {
                failed++;
                cout << "FAIL Theorem A construction at k=" << k << " n=" << n << "\n";
                break;
            }
        }
    }
    cout << "Theorem A constructive verification (k=2..6, digons & arbitrary sinks): tested="
         << tested << " failed=" << failed << "\n";
    return 0;
}
