#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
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

void get_qks_induced(const Digraph& D, uint32_t mask, vector<uint32_t>& qks) {
    qks.clear();
    uint32_t adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & mask;
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t avail) -> void {
        if (npp_induced(D, mask, cur) == mask) qks.push_back(cur);
        while (avail) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            self(self, cur | (1u << v), avail & ~adj[v]);
        }
    };
    dfs(dfs, 0, mask);
}

// =====================================================================
// 1. Inspect Paley_7 + Q + ALL-KING-BLOCKING back-arcs (q_j -> u_i whenever u_j -> u_i)
// =====================================================================
void test_paley7_all_blocked() {
    cout << "=== 1. Paley_7 + Q + All-King-Blocking Back-Arcs ===" << endl;
    Digraph D(14);
    for (int i = 0; i < 7; ++i) {
        D.add_arc(7 + i, i); // u_i -> q_i
        for (int d : {1, 2, 4}) {
            int j = (i + d) % 7;
            D.add_arc(7 + i, 7 + j); // u_i -> u_j
            D.add_arc(i, 7 + j);     // q_i -> u_j (so q_j -> u_i whenever u_j -> u_i!)
        }
    }
    vector<uint32_t> qks;
    get_qks_induced(D, (1u << 14) - 1, qks);
    cout << "Total QKs of D_all_blocked: " << qks.size() << endl;
    // Group by |F & Q| and print examples
    int min_fq = 99, max_avoid = 0;
    for (uint32_t F : qks) {
        int fq = __builtin_popcount(F & 127u);
        min_fq = min(min_fq, fq);
        max_avoid = max(max_avoid, 7 - fq);
    }
    cout << "min |F & Q| = " << min_fq << ", max |Q \\ F| = " << max_avoid << "/7" << endl;
    int printed = 0;
    for (uint32_t F : qks) {
        if (__builtin_popcount(F & 127u) == min_fq && printed < 10) {
            cout << "  QK F: U={";
            for (int i = 0; i < 7; ++i) if ((F >> (7+i)) & 1) cout << i << ",";
            cout << "} Q={";
            for (int i = 0; i < 7; ++i) if ((F >> i) & 1) cout << i << ",";
            cout << "} avoids={";
            for (int i = 0; i < 7; ++i) if (!((F >> i) & 1)) cout << i << ",";
            cout << "}" << endl;
            printed++;
        }
    }
    // Check Pair-Split on Q!
    bool pairsplit = false;
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i; j < qks.size(); ++j)
            if (((qks[i] & qks[j]) & 127u) == 0) pairsplit = true;
    cout << "Pair-Split on Q holds? " << pairsplit << endl;
}

// =====================================================================
// 2. SA on SPARSE / GENERAL 5-colorable H+ Pair-Split!
// (allow edge deletion too, not just complete 5-partite!)
// =====================================================================
void sa_general_5col_pairsplit(int n, int restarts, int steps) {
    mt19937 rng(4242 + n);
    vector<int> part(n);
    for (int i = 0; i < n; ++i) part[i] = i % 5;
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (part[i] != part[j]) pairs.push_back({i, j});

    int global_min_cov = n;
    Digraph bestH(n);
    for (int r = 0; r < restarts; ++r) {
        Digraph H(n);
        for (auto [u, v] : pairs) {
            int m = rng() % 3;
            if (m == 0) H.add_arc(u, v);
            else if (m == 1) H.add_arc(v, u);
        }
        auto score = [&](const Digraph& G) -> double {
            if (!G.is_source_free()) return 1e6;
            uint32_t all = (1u << G.n) - 1;
            vector<uint32_t> qks;
            get_qks_induced(G, all, qks);
            vector<uint32_t> cov;
            for (uint32_t S : qks) cov.push_back(G.nplus_closed(S));
            sort(cov.begin(), cov.end());
            cov.erase(unique(cov.begin(), cov.end()), cov.end());
            int best = 0, cnt = 0;
            for (size_t i = 0; i < cov.size(); ++i)
                for (size_t j = i; j < cov.size(); ++j) {
                    int c = __builtin_popcount(cov[i] | cov[j]);
                    if (c > best) { best = c; cnt = 1; }
                    else if (c == best) cnt++;
                }
            return best * 1000.0 + min(cnt, 500);
        };
        double cur_s = score(H);
        for (int s = 0; s < steps; ++s) {
            int idx = rng() % pairs.size();
            auto [u, v] = pairs[idx];
            bool uv = H.has_arc(u, v), vu = H.has_arc(v, u);
            int old_state = (uv ? 1 : 0) | (vu ? 2 : 0);
            // oriented: 0 (none), 1 (u->v), 2 (v->u)
            int new_state = (old_state + 1 + (rng() % 2)) % 3;
            H.remove_arc(u, v); H.remove_arc(v, u);
            if (new_state == 1) H.add_arc(u, v);
            else if (new_state == 2) H.add_arc(v, u);
            double ns = score(H);
            double temp = 50.0 * (1.0 - (double)s / steps) + 0.5;
            if (ns <= cur_s || uniform_real_distribution<>(0, 1)(rng) < exp((cur_s - ns) / temp)) {
                cur_s = ns;
                if (H.is_source_free()) {
                    int mc = (int)(cur_s / 1000.0);
                    if (mc < global_min_cov) {
                        global_min_cov = mc;
                        bestH = H;
                    }
                }
            } else {
                H.remove_arc(u, v); H.remove_arc(v, u);
                if (old_state == 1) H.add_arc(u, v);
                else if (old_state == 2) H.add_arc(v, u);
            }
            if (global_min_cov < n) break;
        }
        if (global_min_cov < n) break;
    }
    cout << "SA General 5-col H+ Pair-Split n=" << n << ": min_max_cover=" << global_min_cov << "/" << n << endl;
    if (global_min_cov < n) {
        cout << "  COUNTEREXAMPLE! Arcs: ";
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (bestH.has_arc(i, j)) cout << i << "->" << j << " ";
        cout << endl;
    }
}

// =====================================================================
// 3. Test Paley_7 + Q + back-arcs: what is the WORST fractional avoidance on Q?
// Also test if ANY 7-vertex non-2-out-KP digraph has chi_{KP,f} > 2!
// =====================================================================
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

void check_7vertex_non2kp_properties() {
    cout << "\n=== 3. Exhaustive check of 7-vertex non-2-out-KP tournaments ===" << endl;
    // Actually let's check how many of the 7,520 non-2-KP 7-vertex tournaments have:
    // (a) a transitive 4-subset, (b) every vertex in a transitive 4-subset, (c) chi_{KP,f} <= 2!
    // A 7-vertex tournament has 21 edges; 2^21 = 2,097,152, takes ~0.5s with precomputed masks!
    // Faster: a 4-subset of a tournament is out-KP iff it has NO C3!
    // A 3-subset of a tournament is out-KP iff it is NOT C3!
    // Precompute all 35 triples and 35 quadruples of {0..6}.
    int tri[35][3], nt = 0;
    for (int i = 0; i < 7; ++i)
        for (int j = i+1; j < 7; ++j)
            for (int k = j+1; k < 7; ++k) {
                tri[nt][0]=i; tri[nt][1]=j; tri[nt][2]=k; nt++;
            }
    // For each 4-subset m (popcount 4), store its 4 triples
    vector<int> qmasks;
    int qtris[35][4];
    for (int m = 0; m < 128; ++m) {
        if (__builtin_popcount(m) == 4) {
            int id = qmasks.size();
            qmasks.push_back(m);
            int c = 0;
            for (int t = 0; t < 35; ++t) {
                int tm = (1<<tri[t][0])|(1<<tri[t][1])|(1<<tri[t][2]);
                if ((tm & m) == tm) qtris[id][c++] = t;
            }
        }
    }
    // Also for each 4-subset m, its complement is a 3-subset (index comp_t)
    int comp_t[35];
    for (int id = 0; id < 35; ++id) {
        int cm = 127 ^ qmasks[id];
        for (int t = 0; t < 35; ++t) {
            int tm = (1<<tri[t][0])|(1<<tri[t][1])|(1<<tri[t][2]);
            if (tm == cm) { comp_t[id] = t; break; }
        }
    }
    int non2kp = 0, no_trans4 = 0, has_trans4 = 0;
    int min_trans4_when_has = 99, max_trans4_when_has = 0;
    int cov_all_verts_by_trans4 = 0;
    int min_deg_in_trans4_hist[10] = {0};
    int edges[21][2], ne = 0;
    for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j) { edges[ne][0]=i; edges[ne][1]=j; ne++; }

    for (uint32_t bits = 0; bits < (1u << 21); ++bits) {
        uint8_t out[7] = {0};
        for (int e = 0; e < 21; ++e) {
            if ((bits >> e) & 1) out[edges[e][0]] |= (1 << edges[e][1]);
            else out[edges[e][1]] |= (1 << edges[e][0]);
        }
        bool is_c3[35];
        for (int t = 0; t < 35; ++t) {
            int a = tri[t][0], b = tri[t][1], c = tri[t][2];
            bool ab = (out[a] >> b) & 1;
            bool bc = (out[b] >> c) & 1;
            bool ca = (out[c] >> a) & 1;
            is_c3[t] = (ab == bc) && (bc == ca);
        }
        // Check 2-KP: exists id such that qmasks[id] is trans4 AND comp_t[id] is not C3
        bool two_kp = false;
        int n_trans4 = 0;
        int vcnt[7] = {0};
        for (int id = 0; id < 35; ++id) {
            bool trans4 = !is_c3[qtris[id][0]] && !is_c3[qtris[id][1]] && !is_c3[qtris[id][2]] && !is_c3[qtris[id][3]];
            if (trans4) {
                n_trans4++;
                for (int v = 0; v < 7; ++v) if ((qmasks[id] >> v) & 1) vcnt[v]++;
                if (!is_c3[comp_t[id]]) { two_kp = true; break; }
            }
        }
        if (!two_kp) {
            non2kp++;
            if (n_trans4 == 0) no_trans4++;
            else {
                has_trans4++;
                min_trans4_when_has = min(min_trans4_when_has, n_trans4);
                max_trans4_when_has = max(max_trans4_when_has, n_trans4);
                int md = 99;
                for (int v = 0; v < 7; ++v) md = min(md, vcnt[v]);
                if (md > 0) cov_all_verts_by_trans4++;
                if (md < 10) min_deg_in_trans4_hist[md]++;
            }
        }
    }
    cout << "non-2-KP 7-tournaments: " << non2kp << " (no_trans4=" << no_trans4 << " [Paley_7], has_trans4=" << has_trans4 << ")" << endl;
    cout << "when has_trans4: n_trans4 in [" << min_trans4_when_has << ", " << max_trans4_when_has
         << "], cov_all_verts=" << cov_all_verts_by_trans4 << endl;
    cout << "min_deg_in_trans4 histogram: ";
    for (int i = 0; i < 10; ++i) if (min_deg_in_trans4_hist[i]) cout << i << ":" << min_deg_in_trans4_hist[i] << " ";
    cout << endl;
}

int main() {
    test_paley7_all_blocked();
    cout << "\n=== 2. SA on General (Sparse/Dense) 5-Colorable H+ Pair-Split ===" << endl;
    sa_general_5col_pairsplit(8, 30, 1200);
    sa_general_5col_pairsplit(9, 30, 1200);
    sa_general_5col_pairsplit(10, 30, 1200);
    sa_general_5col_pairsplit(11, 25, 1200);
    check_7vertex_non2kp_properties();
    return 0;
}
