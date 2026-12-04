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

bool has_out_kernel(const Digraph& D, uint32_t mask) {
    if (mask == 0) return true;
    uint32_t adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & mask;
    bool found = false;
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t avail, uint32_t dom) -> void {
        if (found) return;
        if (dom == mask) { found = true; return; }
        if ((dom | avail) != mask) {
            // check if remaining uncovered can be dominated by avail
            uint32_t pot = dom;
            uint32_t tmp = avail;
            while (tmp) { int v = __builtin_ctz(tmp); pot |= (1u << v) | (D.out[v] & mask); tmp &= tmp - 1; }
            if (pot != mask) return;
        }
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

bool is_2_out_kp(const Digraph& D) {
    uint32_t all = (1u << D.n) - 1;
    // precompute out_kp for all subsets
    int N = 1 << D.n;
    vector<char> kp(N, 0);
    kp[0] = 1;
    for (int m = 1; m < N; ++m) {
        bool ok = has_out_kernel(D, m);
        if (ok) {
            for (int i = 0; i < D.n; ++i) {
                if ((m >> i) & 1) {
                    if (!kp[m ^ (1 << i)]) { ok = false; break; }
                }
            }
        }
        kp[m] = ok;
    }
    for (int m = 0; m < N; ++m) {
        if (kp[m] && kp[all ^ m]) return true;
    }
    return false;
}

// =====================================================================
// CHECK 1: Can a 7-vertex digraph with a non-edge be non-2-out-KP?
// =====================================================================
void check_7vertex_nonedge() {
    cout << "=== CHECK 1: 7-vertex digraph with non-edge {5,6} ===" << endl;
    // Build C5(1,2) on {0,1,2,3,4} + {5,6} non-adjacent.
    // Try orienting edges between {5,6} and {0..4} to see if non-2-out-KP is possible!
    mt19937 rng(42);
    int found = 0;
    for (int t = 0; t < 20000; ++t) {
        Digraph D(7);
        for (int i = 0; i < 5; ++i) {
            D.add_arc(i, (i + 1) % 5);
            D.add_arc(i, (i + 2) % 5);
        }
        for (int a = 5; a <= 6; ++a) {
            for (int i = 0; i < 5; ++i) {
                if (rng() & 1) D.add_arc(a, i); else D.add_arc(i, a);
            }
        }
        if (!is_2_out_kp(D)) {
            found++;
            if (found <= 2) {
                cout << "NON-2-OUT-KP 7-vertex digraph WITH NON-EDGE {5,6} found! trial=" << t << endl;
            }
        }
    }
    cout << "C5(1,2) + non-edge {5,6}: non-2-out-KP count = " << found << "/20000" << endl;

    // Check general random 7-vertex digraphs with >= 1 non-edge
    int found_gen = 0;
    for (int t = 0; t < 20000; ++t) {
        Digraph D(7);
        for (int i = 0; i < 7; ++i) {
            for (int j = i + 1; j < 7; ++j) {
                if (i == 5 && j == 6) continue; // non-edge
                if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            }
        }
        if (!is_2_out_kp(D)) found_gen++;
    }
    cout << "Random 7-vertex oriented minus 1 edge: non-2-out-KP count = " << found_gen << "/20000" << endl;
}

// =====================================================================
// CHECK 2: Verify n=9 counterexample to Back-Arc Lifting, and search n=7,8
// =====================================================================
bool exists_qk_avoiding(const Digraph& D, uint32_t E) {
    uint32_t all = (1u << D.n) - 1;
    uint32_t adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & all;
    bool found = false;
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t avail) -> void {
        if (found) return;
        if (D.npp_closed(cur) == all) { found = true; return; }
        if (D.npp_closed(cur | avail) != all) return;
        while (avail && !found) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            self(self, cur | (1u << v), avail & ~adj[v]);
        }
    };
    dfs(dfs, 0, all & ~E);
    return found;
}

void check_back_arc_minimal() {
    cout << "\n=== CHECK 2: Back-Arc Lifting Counterexample (n=9, and search n=6..8) ===" << endl;
    // Construct our n=9 oriented source-free counterexample
    // U = {4: u0, 5: v1, 6: v2, 7: v3, 8: w}, Q = {0: q1, 1: q2, 2: q3, 3: qw}
    Digraph D9(9);
    D9.add_arc(4, 5); D9.add_arc(4, 6); D9.add_arc(4, 7);
    D9.add_arc(5, 6); D9.add_arc(6, 7); D9.add_arc(7, 5);
    D9.add_arc(5, 8); D9.add_arc(6, 8); D9.add_arc(7, 8);
    D9.add_arc(8, 4);
    D9.add_arc(5, 0); D9.add_arc(6, 1); D9.add_arc(7, 2); D9.add_arc(8, 3);
    D9.add_arc(3, 4); // sole back-arc qw -> u0
    uint32_t U9 = (1u << 4) | (1u << 5) | (1u << 6) | (1u << 7) | (1u << 8);
    uint32_t Q9 = (1u << 0) | (1u << 1) | (1u << 2) | (1u << 3);
    uint32_t S9 = (1u << 4);
    uint32_t E9 = Q9 & D9.npp_closed(S9);
    cout << "D9 sf=" << D9.is_source_free()
         << " S9 in Q(U9)=" << (npp_induced(D9, U9, S9) == U9)
         << " E9=" << E9
         << " exists_qk_avoiding=" << exists_qk_avoiding(D9, E9) << endl;

    // Can we do n=8? Note in D9 we needed |Q|>=4 (3 in E + 1 in Q\E) and |U|>=5 (u0 + C3 + w) = 9.
    // What if q_w is also used or digons? Let's test random + targeted on n=6,7,8!
    mt19937 rng(314);
    for (int n = 6; n <= 8; ++n) {
        int fails = 0;
        for (int t = 0; t < 20000; ++t) {
            Digraph D(n);
            int qsize = 2 + (rng() % (n - 3));
            uint32_t Q = (1u << qsize) - 1;
            uint32_t U = ((1u << n) - 1) ^ Q;
            bool digons = (t % 3 == 0);
            for (int i = qsize; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    if (digons) {
                        if (rng() % 2) D.add_arc(i, j);
                        if (rng() % 3 == 0) D.add_arc(j, i);
                    } else {
                        if (rng() % 5 < 4) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
                    }
                }
            for (int u = qsize; u < n; ++u)
                for (int q = 0; q < qsize; ++q) {
                    int r = rng() % 6;
                    if (r == 0) D.add_arc(u, q);
                    else if (r == 1 || r == 2) D.add_arc(q, u);
                }
            if (!D.is_source_free()) continue;
            vector<uint32_t> qks_u;
            get_qks_induced(D, U, qks_u);
            for (uint32_t S : qks_u) {
                uint32_t E = Q & D.npp_closed(S);
                if (E && !exists_qk_avoiding(D, E)) {
                    fails++;
                    if (fails == 1) {
                        cout << "SMALLER FAIL at n=" << n << " |Q|=" << qsize << " S=" << S << " E=" << E << endl;
                    }
                    break;
                }
            }
        }
        cout << "n=" << n << " back-arc lifting fails=" << fails << "/20000" << endl;
    }
}

// =====================================================================
// CHECK 3: SA attack on 5-colorable H+ Pair-Split!
// Maximize min_{S1, S2 in Q(H)} |V(H) \ (N+[S1] u N+[S2])|
// =====================================================================
int pairsplit_max_cover(const Digraph& H) {
    uint32_t all = (1u << H.n) - 1;
    vector<uint32_t> qks;
    get_qks_induced(H, all, qks);
    vector<uint32_t> cov;
    cov.reserve(qks.size());
    for (uint32_t S : qks) cov.push_back(H.nplus_closed(S));
    sort(cov.begin(), cov.end());
    cov.erase(unique(cov.begin(), cov.end()), cov.end());
    int best = 0;
    for (size_t i = 0; i < cov.size(); ++i)
        for (size_t j = i; j < cov.size(); ++j)
            best = max(best, __builtin_popcount(cov[i] | cov[j]));
    return best;
}

void sa_5col_pairsplit(const string& label, const vector<int>& part, int restarts, int steps) {
    int n = (int)part.size();
    mt19937 rng(2026 + n);
    vector<pair<int,int>> edges;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (part[i] != part[j]) edges.push_back({i, j});

    int global_min_cov = n;
    Digraph bestH(n);
    for (int r = 0; r < restarts; ++r) {
        Digraph H(n);
        for (auto [u, v] : edges) {
            if (rng() & 1) H.add_arc(u, v); else H.add_arc(v, u);
        }
        int cur = pairsplit_max_cover(H);
        // Also track number of covering pairs as tiebreaker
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
            int idx = rng() % edges.size();
            auto [u, v] = edges[idx];
            bool uv = H.has_arc(u, v);
            if (uv) { H.remove_arc(u, v); H.add_arc(v, u); }
            else { H.remove_arc(v, u); H.add_arc(u, v); }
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
                if (uv) { H.remove_arc(v, u); H.add_arc(u, v); }
                else { H.remove_arc(u, v); H.add_arc(v, u); }
            }
            if (global_min_cov < n) break;
        }
        if (global_min_cov < n) break;
    }
    cout << "SA 5-col Pair-Split [" << label << "] n=" << n << ": min_max_cover=" << global_min_cov << "/" << n << endl;
    if (global_min_cov < n) {
        cout << "  COUNTEREXAMPLE FOUND! Arcs: ";
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (bestH.has_arc(i, j)) cout << i << "->" << j << " ";
        cout << endl;
    }
}

int main() {
    check_7vertex_nonedge();
    check_back_arc_minimal();
    cout << "\n=== CHECK 3: SA on 5-Colorable H+ Pair-Split ===" << endl;
    sa_5col_pairsplit("K_{2,2,2,2,1}", {0,0,1,1,2,2,3,3,4}, 40, 1500);
    sa_5col_pairsplit("K_{2,2,2,2,2}", {0,0,1,1,2,2,3,3,4,4}, 40, 1500);
    sa_5col_pairsplit("K_{3,2,2,2,2}", {0,0,0,1,1,2,2,3,3,4,4}, 30, 1500);
    sa_5col_pairsplit("K_{3,3,2,2,2}", {0,0,0,1,1,1,2,2,3,3,4,4}, 25, 1200);
    return 0;
}
