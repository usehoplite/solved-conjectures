#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{}, in[32]{};
    int col[32]{};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = 0; }
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }
    u32 Np(u32 S) const {
        u32 res = 0, x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; res |= out[v]; }
        return res;
    }
    u32 Np_closed(u32 S) const { return S | Np(S); }
    u32 Npp_closed(u32 S) const { return Np_closed(Np_closed(S)); }
    bool is_indep(u32 S) const {
        u32 x = S;
        while (x) { int v = __builtin_ctz(x); x &= x - 1; if (out[v] & S) return false; }
        return true;
    }
    bool is_qk(u32 S) const {
        u32 all = (1u << n) - 1u;
        return is_indep(S) && (Npp_closed(S) == all);
    }
};

// Fast check if D has a 2-disjoint-QK N+-cover (randomized + exact QK search up to cap)
bool find_np_cover_fast(const Digraph& D, int cap = 4000) {
    u32 all = (1u << D.n) - 1u;
    u32 adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = D.out[i] | D.in[i];
    vector<u32> qks;
    qks.reserve(cap);
    vector<u32> np;
    np.reserve(cap);
    bool found = false;

    function<void(int, u32, u32)> dfs = [&](int idx, u32 cur, u32 avail) {
        if (found || (int)qks.size() >= cap) return;
        if (D.Npp_closed(cur) == all) {
            u32 cnp = D.Np_closed(cur);
            for (size_t i = 0; i < qks.size(); ++i) {
                if ((qks[i] & cur) == 0 && (np[i] | cnp) == all) {
                    found = true;
                    return;
                }
            }
            qks.push_back(cur);
            np.push_back(cnp);
            return; // minimal QKs are plenty to check first; supersets only shrink disjointness
        }
        // Pick first uncovered vertex to branch? Or standard indep set order
        u32 rem = avail & (~((1u << idx) - 1u));
        while (rem && !found && (int)qks.size() < cap) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(v + 1, cur | (1u << v), avail & ~adj[v] & ~(1u << v));
        }
    };
    dfs(0, 0, all);
    return found;
}

// Build undirected edges of KG(7, 2) (21 vertices)
pair<int, vector<pair<int,int>>> build_kg72() {
    vector<pair<int,int>> verts;
    for (int i = 0; i < 7; ++i)
        for (int j = i + 1; j < 7; ++j)
            verts.push_back({i, j});
    vector<pair<int,int>> edges;
    for (int a = 0; a < 21; ++a)
        for (int b = a + 1; b < 21; ++b) {
            auto [i1, j1] = verts[a];
            auto [i2, j2] = verts[b];
            if (i1 != i2 && i1 != j2 && j1 != i2 && j1 != j2)
                edges.push_back({a, b});
        }
    return {21, edges};
}

// Build C5 strong product C5 (25 vertices, chi = 5)
pair<int, vector<pair<int,int>>> build_c5_strong_c5() {
    vector<pair<int,int>> edges;
    auto c5_adj = [](int a, int b) { int d = (a - b + 5) % 5; return d == 1 || d == 4; };
    for (int u = 0; u < 25; ++u)
        for (int v = u + 1; v < 25; ++v) {
            int x1 = u / 5, y1 = u % 5, x2 = v / 5, y2 = v % 5;
            bool ax = (x1 == x2) || c5_adj(x1, x2);
            bool ay = (y1 == y2) || c5_adj(y1, y2);
            if (ax && ay) edges.push_back({u, v});
        }
    return {25, edges};
}

// Build Mycielskian of Grötzsch (23 vertices, chi = 5)
pair<int, vector<pair<int,int>>> build_mycielski_grotzsch() {
    // Grötzsch = Mycielskian of C5 (11 vertices)
    vector<pair<int,int>> g;
    for (int i = 0; i < 5; ++i) g.push_back({i, (i + 1) % 5});
    for (int i = 0; i < 5; ++i) {
        g.push_back({5 + i, (i + 1) % 5});
        g.push_back({5 + i, (i + 4) % 5});
        g.push_back({5 + i, 10});
    }
    // Mycielskian of Grötzsch (23 vertices)
    vector<pair<int,int>> m = g;
    for (auto [u, v] : g) {
        m.push_back({11 + u, v});
        m.push_back({11 + v, u});
    }
    for (int i = 0; i < 11; ++i) m.push_back({11 + i, 22});
    return {23, m};
}

void test_graph_orientations(const string& name, int n, const vector<pair<int,int>>& edges, int trials, uint64_t seed) {
    mt19937_64 rng(seed);
    int tested = 0, passed = 0;
    for (int t = 0; t < trials; ++t) {
        Digraph D;
        D.clear(n);
        for (auto [u, v] : edges) {
            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
        }
        if (!D.source_free()) continue;
        tested++;
        if (find_np_cover_fast(D, 4000)) passed++;
    }
    cout << name << " (n=" << n << ", m=" << edges.size() << "): passed=" << passed << "/" << tested << "\n";
}

// Verify H5(m) refutation of naive Engine 1A
u32 find_ok(const Digraph& D, u32 S) {
    if (S == 0) return 0;
    u32 adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & S;
    u32 ans = 0;
    bool found = false;
    function<void(int, u32, u32)> dfs = [&](int idx, u32 cur, u32 avail) {
        if (found) return;
        if ((D.Np_closed(cur) & S) == S) { ans = cur; found = true; return; }
        u32 rem = avail & (~((1u << idx) - 1u));
        while (rem && !found) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            dfs(v + 1, cur | (1u << v), avail & ~adj[v] & ~(1u << v));
        }
    };
    dfs(0, 0, S);
    assert(found);
    return ans;
}

pair<u32, u32> lane104_2okp(const Digraph& D, u32 A1, u32 A2) {
    u32 H = A1 | A2;
    if (H == 0) return {0, 0};
    u32 X = A2 & ~D.Np(A1);
    u32 tA1 = A1 | X, tA2 = A2 & ~X;
    u32 U = tA1 & ~D.Np(tA2);
    u32 KU = find_ok(D, U);
    u32 Wp = tA2 & ~D.Np(KU);
    u32 KW = find_ok(D, Wp);
    u32 Q1 = KU | KW;
    u32 B1 = tA1 & ~KU, Y = tA2 & ~KW;
    u32 Y0 = Y & ~D.Np(B1);
    u32 KY0 = find_ok(D, Y0);
    u32 B1p = B1 & ~D.Np(KY0);
    u32 KB1p = find_ok(D, B1p);
    return {Q1, KY0 | KB1p};
}

void verify_h5(int m) {
    int n = 5 * m;
    Digraph D;
    D.clear(n);
    // Color c has hub c*m and leaves c*m + 1 .. c*m + m - 1
    for (int c = 0; c < 5; ++c) {
        for (int j = 0; j < m; ++j) D.col[c * m + j] = c;
        int h = c * m;
        int h_next = ((c + 1) % 5) * m;
        int c_next2 = (c + 2) % 5;
        D.add_arc(h, h_next);
        for (int j = 1; j < m; ++j) {
            D.add_arc(h, c_next2 * m + j); // h_c -> L_{c+2}
            D.add_arc(c * m + j, h_next);  // L_c -> h_{c+1}
        }
    }
    assert(D.source_free() && D.sink_free());
    u32 all = (1u << n) - 1u;
    u32 C[5]{};
    for (int i = 0; i < n; ++i) C[D.col[i]] |= (1u << i);
    int best5 = 1e9;
    for (int c = 0; c < 5; ++c) {
        int o[4], idx = 0;
        for (int k = 0; k < 5; ++k) if (k != c) o[idx++] = k;
        u32 I = C[c];
        u32 Dp = all & ~D.Np_closed(I);
        u32 rem = Dp, K0 = 0;
        while (true) {
            u32 srcs = 0, x = rem;
            while (x) {
                int v = __builtin_ctz(x); x &= x - 1;
                if ((D.in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (srcs == 0) break;
            K0 |= srcs;
            rem &= ~(srcs | (D.Np(srcs) & rem));
        }
        auto [P1, P2] = lane104_2okp(D, (C[o[0]] | C[o[1]]) & rem, (C[o[2]] | C[o[3]]) & rem);
        u32 Q1 = (I & ~D.Np(K0 | P1)) | K0 | P1;
        u32 Q2 = (I & ~D.Np(K0 | P2)) | K0 | P2;
        assert(D.is_qk(Q1) && D.is_qk(Q2));
        best5 = min(best5, min(__builtin_popcount(Q1), __builtin_popcount(Q2)));
    }
    cout << "H5(" << m << ") (n=" << n << ", sf, ori, All-Case-2): Engine1A best5=" << best5
         << " vs floor(n/2)=" << (n / 2) << " -> " << (best5 > n / 2 ? "REFUTED!" : "ok") << "\n";
}

int main() {
    auto [n1, e1] = build_kg72();
    test_graph_orientations("KG(7,2)", n1, e1, 200, 101);
    auto [n2, e2] = build_c5_strong_c5();
    test_graph_orientations("C5 x_strong C5", n2, e2, 200, 102);
    auto [n3, e3] = build_mycielski_grotzsch();
    test_graph_orientations("Mycielski(Grotzsch)", n3, e3, 200, 103);

    verify_h5(4);
    verify_h5(5);
    verify_h5(6);
    return 0;
}
