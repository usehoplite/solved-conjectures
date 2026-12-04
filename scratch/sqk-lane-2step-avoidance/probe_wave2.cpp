#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in[32];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 32; ++i) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void remove_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    uint32_t nplus_closed(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); res |= out[u]; tmp &= tmp - 1; }
        return res;
    }
    uint32_t npp_closed(uint32_t S) const { return nplus_closed(nplus_closed(S)); }
};

uint32_t npp_induced(const Digraph& D, uint32_t mask, uint32_t S) {
    uint32_t d1 = S, tmp = S;
    while (tmp) { int u = __builtin_ctz(tmp); d1 |= (D.out[u] & mask); tmp &= tmp - 1; }
    uint32_t d2 = d1; tmp = d1;
    while (tmp) { int u = __builtin_ctz(tmp); d2 |= (D.out[u] & mask); tmp &= tmp - 1; }
    return d2;
}

bool has_out_kernel(const Digraph& D, uint32_t mask) {
    if (mask == 0) return true;
    uint32_t adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & mask;
    bool found = false;
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t avail, uint32_t dom) -> void {
        if (found) return;
        if (dom == mask) { found = true; return; }
        uint32_t pot = dom, tmp = avail;
        while (tmp) { int v = __builtin_ctz(tmp); pot |= (1u << v) | (D.out[v] & mask); tmp &= tmp - 1; }
        if (pot != mask) return;
        while (avail && !found) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            self(self, cur | (1u << v), avail & ~adj[v], dom | (1u << v) | (D.out[v] & mask));
        }
    };
    dfs(dfs, 0, mask, 0);
    return found;
}

bool is_out_kp(const Digraph& D, uint32_t mask) {
    for (uint32_t sub = mask; sub > 0; sub = (sub - 1) & mask) {
        if (__builtin_popcount(sub) <= 2) continue;
        if (!has_out_kernel(D, sub)) return false;
    }
    return true;
}

// 1. Find an orientation of K_{2,2,2,2,1} with alpha_KP = 4 (every 5-subset is non-out-KP!)
void find_K22221_star() {
    cout << "=== 1. Constructing K_{2,2,2,2,1}^* (alpha_KP = 4) and testing Pair-Split ===" << endl;
    int part[9] = {0,0,1,1,2,2,3,3,4};
    vector<pair<int,int>> edges;
    for (int i = 0; i < 9; ++i)
        for (int j = i + 1; j < 9; ++j)
            if (part[i] != part[j]) edges.push_back({i, j});
    // Precompute all 5-subsets (126 of them)
    vector<uint32_t> subs5;
    for (uint32_t m = 0; m < 512; ++m) if (__builtin_popcount(m) == 5) subs5.push_back(m);

    mt19937 rng(2026);
    Digraph H(9);
    for (auto [u, v] : edges) { if (rng() & 1) H.add_arc(u, v); else H.add_arc(v, u); }
    auto count_kp5 = [&](const Digraph& G) {
        int c = 0;
        for (uint32_t m : subs5) if (is_out_kp(G, m)) c++;
        return c;
    };
    int cur = count_kp5(H);
    for (int step = 0; step < 5000 && cur > 0; ++step) {
        int idx = rng() % edges.size();
        auto [u, v] = edges[idx];
        bool uv = H.has_arc(u, v);
        if (uv) { H.remove_arc(u, v); H.add_arc(v, u); }
        else { H.remove_arc(v, u); H.add_arc(u, v); }
        int nxt = count_kp5(H);
        if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt) / 2.0)) {
            cur = nxt;
        } else {
            if (uv) { H.remove_arc(v, u); H.add_arc(u, v); }
            else { H.remove_arc(u, v); H.add_arc(v, u); }
        }
    }
    cout << "Found K_{2,2,2,2,1}^* with kp5_count = " << cur << "/126, sf=" << H.is_source_free() << endl;
    if (cur == 0) {
        cout << "  Arcs: ";
        for (int i = 0; i < 9; ++i)
            for (int j = 0; j < 9; ++j)
                if (H.has_arc(i, j)) cout << "(" << i << "," << j << "),";
        cout << endl;
        // Enumerate QKs of H and check Pair-Split on H+!
        vector<uint32_t> qks;
        uint32_t all = 511;
        uint32_t adj[9];
        for (int i = 0; i < 9; ++i) adj[i] = H.out[i] | H.in[i];
        auto dfs = [&](auto&& self, uint32_t c, uint32_t av) -> void {
            if (H.npp_closed(c) == all) qks.push_back(c);
            while (av) { int v = __builtin_ctz(av); av &= av - 1; self(self, c | (1u << v), av & ~adj[v]); }
        };
        dfs(dfs, 0, all);
        int ps_pairs = 0;
        uint32_t ps_s1 = 0, ps_s2 = 0;
        for (size_t i = 0; i < qks.size(); ++i)
            for (size_t j = i; j < qks.size(); ++j)
                if ((H.nplus_closed(qks[i]) | H.nplus_closed(qks[j])) == all) {
                    ps_pairs++;
                    ps_s1 = qks[i]; ps_s2 = qks[j];
                }
        cout << "  |Q(K_{2,2,2,2,1}^*)| = " << qks.size() << ", Pair-Split pairs = " << ps_pairs
             << " (sample S1=" << ps_s1 << ", S2=" << ps_s2 << ")" << endl;
    }
}

// 2. Test Pair-Split on 5-chromatic Kneser graph KG(7, 2) (21 vertices, 10-regular!)
void test_kg72_pairsplit() {
    cout << "\n=== 2. Testing Pair-Split on 5-chromatic KG(7, 2)^+ (21 vertices) ===" << endl;
    vector<pair<int,int>> verts;
    for (int i = 0; i < 7; ++i) for (int j = i + 1; j < 7; ++j) verts.push_back({i, j});
    assert(verts.size() == 21);
    vector<pair<int,int>> edges;
    for (int a = 0; a < 21; ++a)
        for (int b = a + 1; b < 21; ++b) {
            auto [i1, j1] = verts[a];
            auto [i2, j2] = verts[b];
            if (i1 != i2 && i1 != j2 && j1 != i2 && j1 != j2) edges.push_back({a, b});
        }
    cout << "KG(7,2): n=21, m=" << edges.size() << endl;
    mt19937 rng(7272);
    int fails = 0, tested = 0;
    for (int t = 0; t < 200; ++t) {
        Digraph H(21);
        for (auto [u, v] : edges) {
            if (rng() & 1) H.add_arc(u, v); else H.add_arc(v, u);
        }
        if (!H.is_source_free()) continue;
        tested++;
        // Collect up to 300 QKs via fast randomized/greedy or small-IS DFS (for speed!)
        uint32_t all = (1u << 21) - 1;
        uint32_t adj[21];
        for (int i = 0; i < 21; ++i) adj[i] = H.out[i] | H.in[i];
        // Check QKs of size <= 3 first (in KG(7,2), deg=10 so almost every IS of size 2-3 is a QK!)
        vector<uint32_t> cov;
        for (int i = 0; i < 21; ++i) {
            for (int j = i + 1; j < 21; ++j) {
                if ((adj[i] >> j) & 1) continue;
                uint32_t S = (1u << i) | (1u << j);
                if (H.npp_closed(S) == all) cov.push_back(H.nplus_closed(S));
            }
        }
        bool ps = false;
        for (size_t i = 0; i < cov.size() && !ps; ++i)
            for (size_t j = i; j < cov.size(); ++j)
                if ((cov[i] | cov[j]) == all) { ps = true; break; }
        if (!ps) {
            // Check size 3 QKs too
            for (int i = 0; i < 21 && cov.size() < 400; ++i)
                for (int j = i + 1; j < 21 && cov.size() < 400; ++j) {
                    if ((adj[i] >> j) & 1) continue;
                    for (int k = j + 1; k < 21 && cov.size() < 400; ++k) {
                        if (((adj[i] | adj[j]) >> k) & 1) continue;
                        uint32_t S = (1u << i) | (1u << j) | (1u << k);
                        if (H.npp_closed(S) == all) cov.push_back(H.nplus_closed(S));
                    }
                }
            for (size_t i = 0; i < cov.size() && !ps; ++i)
                for (size_t j = i; j < cov.size(); ++j)
                    if ((cov[i] | cov[j]) == all) { ps = true; break; }
        }
        if (!ps) fails++;
    }
    cout << "Random orientations of KG(7,2)^+: Pair-Split fails = " << fails << "/" << tested << endl;
}

// 3. Check 8-vertex tournaments: how many random 8-tournaments are 2-KP?
void test_8tournaments() {
    cout << "\n=== 3. Random 8-vertex tournaments: 2-out-KP rate ===" << endl;
    mt19937 rng(8888);
    int two_kp = 0, total = 5000;
    int tri[56][3], nt = 0;
    for (int i = 0; i < 8; ++i)
        for (int j = i+1; j < 8; ++j)
            for (int k = j+1; k < 8; ++k) { tri[nt][0]=i; tri[nt][1]=j; tri[nt][2]=k; nt++; }
    vector<int> qmasks;
    for (int m = 0; m < 256; ++m) if (__builtin_popcount(m) == 4 && (m & 1)) qmasks.push_back(m); // 35 unordered 4+4 splits
    for (int t = 0; t < total; ++t) {
        uint8_t out[8] = {0};
        for (int i = 0; i < 8; ++i)
            for (int j = i + 1; j < 8; ++j) {
                if (rng() & 1) out[i] |= (1 << j); else out[j] |= (1 << i);
            }
        auto is_trans4 = [&](int m) {
            int vs[4], c = 0;
            for (int i = 0; i < 8; ++i) if ((m >> i) & 1) vs[c++] = i;
            for (int a = 0; a < 4; ++a)
                for (int b = a+1; b < 4; ++b)
                    for (int d = b+1; d < 4; ++d) {
                        int u = vs[a], v = vs[b], w = vs[d];
                        bool uv = (out[u]>>v)&1, vw = (out[v]>>w)&1, wu = (out[w]>>u)&1;
                        if (uv == vw && vw == wu) return false;
                    }
            return true;
        };
        bool ok = false;
        for (int m : qmasks) {
            if (is_trans4(m) && is_trans4(255 ^ m)) { ok = true; break; }
        }
        if (ok) two_kp++;
    }
    cout << "Random 8-tournaments: 2-KP = " << two_kp << "/" << total << " (" << (100.0 * two_kp / total) << "%)" << endl;
}

int main() {
    find_K22221_star();
    test_kg72_pairsplit();
    test_8tournaments();
    return 0;
}
