#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

bool is_sc(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    auto reach = [&](const vector<uint32_t>& adj) {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = adj[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == full;
    };
    return reach(D.out) && reach(D.in);
}

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t srcs = 0, m = rem;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (!srcs) return false;
        rem &= ~srcs;
    }
    return true;
}

bool is_2acyclic(const Digraph& D, uint32_t mask) {
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((mask >> i) & 1u) verts.push_back(i);
    int k = verts.size();
    if (k <= 6) return true;
    uint32_t half = 1u << (k - 1);
    for (uint32_t s = 0; s < half; ++s) {
        uint32_t a1 = (1u << verts[0]);
        for (int i = 1; i < k; ++i) if ((s >> (i - 1)) & 1u) a1 |= (1u << verts[i]);
        if (is_acyclic(D, a1) && is_acyclic(D, mask & ~a1)) return true;
    }
    return false;
}

bool is_indep(const Digraph& D, uint32_t S) {
    uint32_t m = S;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; if (D.out[u] & S) return false; }
    return true;
}

uint32_t Nplus_closed(const Digraph& D, uint32_t S) {
    uint32_t res = S, m = S;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= D.out[u]; }
    return res;
}

bool is_qk(const Digraph& D, uint32_t S) {
    if (!is_indep(D, S)) return false;
    uint32_t full = (1u << D.n) - 1;
    return Nplus_closed(D, Nplus_closed(D, S)) == full;
}

void find_out_kernels(const Digraph& D, uint32_t mask, vector<uint32_t>& out_ks, int limit = 200) {
    function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t chosen, uint32_t avail, uint32_t uncov) {
        if ((int)out_ks.size() >= limit) return;
        if (uncov == 0) { out_ks.push_back(chosen); return; }
        int best_v = -1, best_cnt = 1e9;
        uint32_t m = uncov;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            int cnt = __builtin_popcount(avail & (D.in[v] | (1u << v)));
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_v = v; }
        }
        uint32_t cands = avail & (D.in[best_v] | (1u << best_v));
        uint32_t cur_avail = avail;
        while (cands) {
            int u = __builtin_ctz(cands); cands &= cands - 1;
            uint32_t forb = (1u << u) | D.out[u] | D.in[u];
            dfs(chosen | (1u << u), cur_avail & ~forb, uncov & ~((1u << u) | D.out[u]));
            cur_avail &= ~(1u << u);
        }
    };
    dfs(0, mask, mask);
}

void enumerate_qks(const Digraph& D, vector<uint32_t>& qks, int limit = 100000) {
    uint32_t full = (1u << D.n) - 1;
    function<void(uint32_t, uint32_t)> dfs = [&](uint32_t chosen, uint32_t avail) {
        if ((int)qks.size() >= limit) return;
        if (is_qk(D, chosen)) qks.push_back(chosen);
        uint32_t cur = avail;
        while (cur) {
            int u = __builtin_ctz(cur); cur &= cur - 1;
            uint32_t forb = (1u << u) | D.out[u] | D.in[u];
            dfs(chosen | (1u << u), cur & ~forb);
        }
    };
    dfs(0, full);
}

bool can_extend_K2_in_L1(const Digraph& D, uint32_t Q1, uint32_t K2) {
    uint32_t L1 = Nplus_closed(D, Q1) & ~Q1;
    uint32_t forb = K2, m = K2;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; forb |= D.out[u] | D.in[u]; }
    uint32_t F1 = L1 & ~forb;
    bool found = false;
    function<void(uint32_t, uint32_t)> dfs = [&](uint32_t chosen, uint32_t avail) {
        if (found) return;
        if (is_qk(D, K2 | chosen)) { found = true; return; }
        uint32_t cur = avail;
        while (cur && !found) {
            int u = __builtin_ctz(cur); cur &= cur - 1;
            uint32_t f = (1u << u) | D.out[u] | D.in[u];
            dfs(chosen | (1u << u), cur & ~f);
        }
    };
    dfs(0, F1);
    return found;
}

// Find Core_C7_20arcs: a 7-vertex oriented digraph with 20 arcs, Delta^-<=3, non-2-acyclic
Digraph find_core_c7() {
    // Search random tournaments on 7 vertices with all d^-=3 (there are 3 regular tournaments on 7v: P7, T7^(2), T7^(3))
    // Wait: a 20-arc subgraph of a regular tournament has one arc deleted!
    // Since P7 - e is 2-acyclic, Core_C7_20arcs must be a subgraph of T7^(2) or another tournament!
    mt19937 rng(12345);
    for (int iter = 0; iter < 50000; ++iter) {
        Digraph D(7);
        // Build random oriented with 20 arcs and Delta^-<=3
        vector<pair<int,int>> pairs;
        for (int i = 0; i < 7; ++i)
            for (int j = i + 1; j < 7; ++j)
                pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        // Leave out 1 pair, orient 20 pairs
        bool ok = true;
        vector<int> indeg(7, 0);
        for (int idx = 0; idx < 20; ++idx) {
            auto [u, v] = pairs[idx];
            if (rng() & 1) swap(u, v);
            if (indeg[v] == 3) swap(u, v);
            if (indeg[v] == 3) { ok = false; break; }
            D.add_arc(u, v);
            indeg[v]++;
        }
        if (ok && !is_2acyclic(D, (1u << 7) - 1)) return D;
    }
    return Digraph(0);
}

int main() {
    Digraph C7 = find_core_c7();
    if (C7.n == 0) { cout << "Core_C7_20arcs not found!\n"; return 1; }
    cout << "Found Core_C7_20arcs (n=7, non-2-acyclic, |A|=20):\n";
    int low_v = -1;
    for (int i = 0; i < 7; ++i) {
        int ind = __builtin_popcount(C7.in[i]), outd = __builtin_popcount(C7.out[i]);
        cout << "  v=" << i << " d-=" << ind << " d+=" << outd << " out={";
        for (int j = 0; j < 7; ++j) if (C7.has_arc(i, j)) cout << j << ",";
        cout << "}\n";
        if (ind == 2) low_v = i;
    }
    // Test ALL 41 extensions of Core_C7_20arcs by vertex 7 with N^+(7) = {low_v}, d^-(7) in {1,2,3}
    int tot = 0, no_tri = 0, no_2cov = 0, no_K2ext = 0;
    for (uint32_t in7 = 1; in7 < (1u << 7); ++in7) {
        if ((in7 >> low_v) & 1u) continue;
        int pc = __builtin_popcount(in7);
        if (pc < 1 || pc > 3) continue;
        Digraph D(8);
        for (int u = 0; u < 7; ++u)
            for (int v = 0; v < 7; ++v)
                if (C7.has_arc(u, v)) D.add_arc(u, v);
        D.add_arc(7, low_v);
        for (int u = 0; u < 7; ++u) if ((in7 >> u) & 1u) D.add_arc(u, 7);
        if (!is_sc(D)) continue;
        tot++;
        if ((D.out[low_v] & in7) == 0) no_tri++;
        vector<uint32_t> qks;
        enumerate_qks(D, qks);
        uint32_t full = (1u<<8)-1;
        bool has2 = false, hasK2 = false;
        for (int i = 0; i < (int)qks.size() && !has2; ++i) {
            uint32_t c1 = Nplus_closed(D, qks[i]);
            for (int j = i + 1; j < (int)qks.size(); ++j)
                if ((qks[i] & qks[j]) == 0 && (c1 | Nplus_closed(D, qks[j])) == full) { has2 = true; break; }
        }
        for (uint32_t q1 : qks) {
            uint32_t L2 = full & ~Nplus_closed(D, q1);
            vector<uint32_t> oks;
            find_out_kernels(D, L2, oks, 100);
            for (uint32_t k2 : oks) if (can_extend_K2_in_L1(D, q1, k2)) { hasK2 = true; break; }
            if (hasK2) break;
        }
        if (!has2) no_2cov++;
        if (!hasK2) no_K2ext++;
    }
    cout << "Core_C7_20arcs + 1v (N+(7)={low_v}): total=" << tot
         << " no_tri=" << no_tri << " no_2cov=" << no_2cov << " no_K2ext=" << no_K2ext << "\n";

    // Build Two_Core_C7_linked_n14: two copies of Core_C7_20arcs, add arcs from high-out-deg or low-out-deg to the other's low_v!
    // Since each copy has low_v with d^-=2, adding one arc from copy A (say some u_A != low_v) to low_v_B and u_B to low_v_A makes it 3-in-regular!
    Digraph D14(14);
    for (int b : {0, 7})
        for (int u = 0; u < 7; ++u)
            for (int v = 0; v < 7; ++v)
                if (C7.has_arc(u, v)) D14.add_arc(b + u, b + v);
    D14.add_arc(low_v, 7 + low_v);
    // wait oriented: can't add both low_v -> 7+low_v and 7+low_v -> low_v!
    int uA = (low_v + 1) % 7;
    D14.add_arc(7 + uA, low_v);
    cout << "Two_Core_C7_linked_n14 SC=" << is_sc(D14) << "\n";
    vector<uint32_t> qks14;
    enumerate_qks(D14, qks14);
    uint32_t full14 = (1u<<14)-1;
    int c2_14 = 0, l2ok_14 = 0, k2ext_14 = 0;
    for (int i = 0; i < (int)qks14.size(); ++i) {
        uint32_t c1 = Nplus_closed(D14, qks14[i]);
        for (int j = i + 1; j < (int)qks14.size(); ++j)
            if ((qks14[i] & qks14[j]) == 0 && (c1 | Nplus_closed(D14, qks14[j])) == full14) c2_14++;
        uint32_t L2 = full14 & ~c1;
        vector<uint32_t> oks;
        find_out_kernels(D14, L2, oks, 100);
        if (!oks.empty()) {
            l2ok_14++;
            for (uint32_t k2 : oks) if (can_extend_K2_in_L1(D14, qks14[i], k2)) { k2ext_14++; break; }
        }
    }
    cout << "Two_Core_C7_linked_n14: QKs=" << qks14.size()
         << " 2cov=" << c2_14 << " L2_OK=" << l2ok_14 << " K2_ext=" << k2ext_14 << "\n";
    return 0;
}
