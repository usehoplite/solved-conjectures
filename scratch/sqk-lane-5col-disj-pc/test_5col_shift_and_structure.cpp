#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24];
    uint32_t in[24];
    uint32_t full;
    Digraph(int n_ = 0) : n(n_), full((1u << n_) - 1u) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    inline bool is_indep(uint32_t S) const {
        for (uint32_t x = S; x; x &= x - 1) if (out[__builtin_ctz(x)] & S) return false;
        return true;
    }
    inline uint32_t closed_out(uint32_t S) const {
        uint32_t res = S;
        for (uint32_t x = S; x; x &= x - 1) res |= out[__builtin_ctz(x)];
        return res;
    }
    inline bool is_qk(uint32_t S) const {
        if (!is_indep(S)) return false;
        uint32_t c1 = closed_out(S);
        return closed_out(c1) == full;
    }
};

bool has_out_kernel(const Digraph& D, uint32_t M, uint32_t& kernel_out) {
    function<bool(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t curK, uint32_t covered, uint32_t forb) -> bool {
        uint32_t uncov = M & ~covered;
        if (uncov == 0) { kernel_out = curK; return true; }
        int best_c = 100;
        uint32_t best_dom = 0;
        for (uint32_t x = uncov; x; x &= x - 1) {
            int v = __builtin_ctz(x);
            uint32_t dom = ((1u << v) | (D.in[v] & M)) & ~forb;
            int c = __builtin_popcount(dom);
            if (c == 0) return false;
            if (c < best_c) { best_c = c; best_dom = dom; if (c == 1) break; }
        }
        for (uint32_t x = best_dom; x; x &= x - 1) {
            int u = __builtin_ctz(x);
            uint32_t nforb = forb | (1u << u) | (D.out[u] & M) | (D.in[u] & M);
            uint32_t ncov = covered | (1u << u) | (D.out[u] & M);
            if (dfs(curK | (1u << u), ncov, nforb)) return true;
        }
        return false;
    };
    return dfs(0, 0, 0);
}

bool is_okp_exact(const Digraph& D, uint32_t A) {
    uint32_t k_out;
    for (uint32_t sub = A; sub; sub = (sub - 1) & A) {
        if (!has_out_kernel(D, sub, k_out)) return false;
    }
    return true;
}

pair<uint32_t, uint32_t> construct_2kp_disj_pc(const Digraph& D, uint32_t A1, uint32_t A2) {
    uint32_t nplus_A1 = D.closed_out(A1) & ~A1;
    uint32_t S = A2 & ~nplus_A1;
    uint32_t tA1 = A1 | S;
    uint32_t tA2 = A2 & ~S;

    uint32_t U = tA1 & ~D.closed_out(tA2);
    uint32_t K_U = 0;
    assert(has_out_kernel(D, U, K_U));
    uint32_t tA2_rem = tA2 & ~D.closed_out(K_U);
    uint32_t K2p = 0;
    assert(has_out_kernel(D, tA2_rem, K2p));
    uint32_t Q1 = K_U | K2p;

    uint32_t tA1_minus_KU = tA1 & ~K_U;
    uint32_t Y = tA2 & ~D.closed_out(tA1_minus_KU);
    uint32_t K_Y = 0;
    assert(has_out_kernel(D, Y, K_Y));
    uint32_t B1p = tA1_minus_KU & ~D.closed_out(K_Y);
    uint32_t K_B1p = 0;
    assert(has_out_kernel(D, B1p, K_B1p));
    uint32_t Q2 = K_Y | K_B1p;

    return {Q1, Q2};
}

uint32_t four_way_shift(const Digraph& D, uint32_t C1, uint32_t C2, uint32_t R) {
    uint32_t A = C1 | C2;
    uint32_t shift = 0;
    for (uint32_t x = R; x; x &= x - 1) {
        int v = __builtin_ctz(x);
        uint32_t adj = D.out[v] | D.in[v];
        if ((adj & C1) == 0 || (adj & C2) == 0 || (D.in[v] & A) == 0 || (D.out[v] & A) == 0) {
            shift |= (1u << v);
        }
    }
    return A | shift;
}

bool reduces_to_2kp_15splits(const Digraph& D, const uint32_t C[5], uint32_t& outA1, uint32_t& outA2) {
    for (int e = 0; e < 5; ++e) {
        int o[4], idx = 0;
        for (int i = 0; i < 5; ++i) if (i != e) o[idx++] = i;
        int splits[3][4] = {{o[0],o[1],o[2],o[3]}, {o[0],o[2],o[1],o[3]}, {o[0],o[3],o[1],o[2]}};
        for (int s = 0; s < 3; ++s) {
            uint32_t A1 = four_way_shift(D, C[splits[s][0]], C[splits[s][1]], C[e]);
            uint32_t remR = C[e] & ~A1;
            uint32_t A2 = four_way_shift(D, C[splits[s][2]], C[splits[s][3]], remR);
            if ((A1 | A2) == D.full) {
                outA1 = A1; outA2 = A2;
                return true;
            }
        }
    }
    return false;
}

int main() {
    mt19937_64 rng(20261204);

    cout << "=== Suite 1: Exact Verification of Theorem 3 (4-Way Bipartite-OKP Shift) ===\n";
    int thm3_ok = 0;
    for (int t = 0; t < 20000; ++t) {
        int n = 6 + (rng() % 6); // n = 6..11
        Digraph D(n);
        uint32_t C[3] = {};
        for (int i = 0; i < n; ++i) C[rng() % 3] |= (1u << i);
        bool dig = (t & 1);
        double p = 0.3 + 0.6 * (t % 5) / 4.0;
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                int cu = ((C[0]>>u)&1) ? 0 : (((C[1]>>u)&1) ? 1 : 2);
                int cv = ((C[0]>>v)&1) ? 0 : (((C[1]>>v)&1) ? 1 : 2);
                if (cu == cv) continue;
                if (uniform_real_distribution<double>(0,1)(rng) < p) {
                    int dir = dig ? (rng() % 3) : (rng() % 2);
                    if (dir == 0 || dir == 2) D.add_arc(u, v);
                    if (dir == 1 || dir == 2) D.add_arc(v, u);
                }
            }
        }
        uint32_t Astar = four_way_shift(D, C[0], C[1], C[2]);
        assert(is_okp_exact(D, Astar));
        thm3_ok++;
    }
    cout << "Theorem 3 exact all-subsets OKP verified on " << thm3_ok << "/20000 instances (ori & digons, 0 failures)!\n";

    cout << "\n=== Suite 2: Constructive 5-Colorable 15-Split 4-Way Shift -> 2-KP Disjoint PC ===\n";
    for (double p : {0.35, 0.50, 0.65, 0.80}) {
        int total = 0, red = 0, ver = 0;
        for (int t = 0; t < 2000; ++t) {
            int n = 10 + (t % 6); // 10..15
            Digraph D(n);
            uint32_t C[5] = {};
            for (int i = 0; i < n; ++i) C[i % 5] |= (1u << i);
            bool dig = (t & 1);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if ((u % 5) == (v % 5)) continue;
                    if (uniform_real_distribution<double>(0,1)(rng) < p) {
                        int dir = dig ? (rng() % 3) : (rng() % 2);
                        if (dir == 0 || dir == 2) D.add_arc(u, v);
                        if (dir == 1 || dir == 2) D.add_arc(v, u);
                    }
                }
            }
            if (!D.is_source_free()) continue;
            total++;
            uint32_t A1, A2;
            if (reduces_to_2kp_15splits(D, C, A1, A2)) {
                red++;
                auto [Q1, Q2] = construct_2kp_disj_pc(D, A1, A2);
                assert((Q1 & Q2) == 0);
                assert(D.is_qk(Q1) && D.is_qk(Q2));
                assert((D.closed_out(Q1) | D.closed_out(Q2)) == D.full);
                ver++;
            }
        }
        cout << "  p=" << fixed << setprecision(2) << p << ": " << red << "/" << total
             << " (" << setprecision(1) << (100.0 * red / max(1, total))
             << "%) reduced to 2-KP via 15-split Thm 3 (all " << ver << " constructively verified!)\n";
    }

    cout << "\n=== Suite 3: Mycielski(Grotzsch) (n=23, chi=5) 15-Split Thm 3 Check ===\n";
    {
        vector<pair<int,int>> g_edges;
        for (int i = 0; i < 5; ++i) {
            g_edges.push_back({i, (i+1)%5});
            g_edges.push_back({5+i, (i+1)%5});
            g_edges.push_back({5+i, (i+4)%5});
            g_edges.push_back({10, 5+i});
        }
        vector<pair<int,int>> m_edges = g_edges;
        for (auto [u, v] : g_edges) {
            m_edges.push_back({u, 11 + v});
            m_edges.push_back({v, 11 + u});
        }
        for (int i = 0; i < 11; ++i) m_edges.push_back({22, 11 + i});

        int gcol2[11] = {0,1,0,1,2, 0,1,0,1,2, 3};
        for (auto [u, v] : g_edges) assert(gcol2[u] != gcol2[v]);
        uint32_t C_std[5] = {};
        for (int i = 0; i < 11; ++i) {
            C_std[gcol2[i]] |= (1u << i);
            C_std[gcol2[i]] |= (1u << (11 + i));
        }
        C_std[4] |= (1u << 22);

        uint32_t C_sh[5] = {};
        for (int i = 0; i < 11; ++i) C_sh[gcol2[i]] |= (1u << i);
        C_sh[3] |= (1u << 22);
        for (int i = 0; i < 11; ++i) C_sh[4] |= (1u << (11 + i));

        int red_std = 0, red_sh = 0, red_either = 0, total = 0;
        for (int t = 0; t < 200; ++t) {
            Digraph D(23);
            bool dig = (t >= 100);
            for (auto [u, v] : m_edges) {
                int dir = dig ? (rng() % 3) : (rng() % 2);
                if (dir == 0 || dir == 2) D.add_arc(u, v);
                if (dir == 1 || dir == 2) D.add_arc(v, u);
            }
            if (!D.is_source_free()) continue;
            total++;
            uint32_t A1, A2;
            bool r1 = reduces_to_2kp_15splits(D, C_std, A1, A2);
            bool r2 = reduces_to_2kp_15splits(D, C_sh, A1, A2);
            if (r1) red_std++;
            if (r2) red_sh++;
            if (r1 || r2) red_either++;
        }
        cout << "  Mycielski(Grotzsch) n=23: std_col=" << red_std << "/" << total
             << " shadow_col=" << red_sh << "/" << total
             << " either=" << red_either << "/" << total << " reduced to 2-KP via Thm 3!\n";
    }
    return 0;
}
