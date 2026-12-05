#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
    uint32_t full;
};

static inline bool is_sc(const Digraph &D) {
    uint32_t vis = 1u, q = 1u;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != D.full) return false;
    vis = 1u; q = 1u;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.in[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == D.full;
}

static inline bool alpha_le_2(const Digraph &D) {
    for (int i = 0; i < D.n; ++i) {
        uint32_t non_i = D.full & ~(D.out[i] | D.in[i] | (1u << i));
        uint32_t m = non_i & ~((1u << (i + 1)) - 1);
        while (m) {
            int j = __builtin_ctz(m); m &= m - 1;
            if (non_i & ~(D.out[j] | D.in[j] | (1u << j))) return false;
        }
    }
    return true;
}

static inline int diameter(const Digraph &D) {
    int mx = 0;
    for (int s = 0; s < D.n; ++s) {
        uint32_t vis = 1u << s, front = 1u << s; int d = 0;
        while (vis != D.full) {
            uint32_t nxt = 0, f = front;
            while (f) { int u = __builtin_ctz(f); f &= f - 1; nxt |= D.out[u]; }
            nxt &= ~vis; if (!nxt) return 999; vis |= nxt; front = nxt; ++d;
        }
        if (d > mx) mx = d;
    }
    return mx;
}

static inline int count_strong_p_a2(const Digraph &D, int &kings_out, bool &b_semi) {
    vector<uint32_t> qks, cov;
    uint32_t reach2[16];
    uint32_t k_mask = 0;
    kings_out = 0;
    for (int i = 0; i < D.n; ++i) {
        uint32_t r1 = (1u << i) | D.out[i], r2 = r1, m = D.out[i];
        while (m) { int j = __builtin_ctz(m); m &= m - 1; r2 |= D.out[j]; }
        reach2[i] = r2;
        if (r2 == D.full) { qks.push_back(1u << i); cov.push_back(r1); kings_out++; k_mask |= 1u << i; }
    }
    uint32_t b_mask = D.full & ~k_mask;
    b_semi = true;
    for (int i = 0; i < D.n; ++i) if ((b_mask >> i) & 1) {
        for (int j = i + 1; j < D.n; ++j) if ((b_mask >> j) & 1) {
            if (!((D.out[i] >> j) & 1) && !((D.out[j] >> i) & 1)) b_semi = false;
        }
    }
    for (int i = 0; i < D.n; ++i) {
        uint32_t non_i = D.full & ~(D.out[i] | D.in[i] | (1u << i));
        uint32_t m = non_i & ~((1u << (i + 1)) - 1);
        while (m) {
            int j = __builtin_ctz(m); m &= m - 1;
            if ((reach2[i] | reach2[j]) == D.full) {
                qks.push_back((1u << i) | (1u << j));
                cov.push_back((1u << i) | D.out[i] | (1u << j) | D.out[j]);
            }
        }
    }
    int sp = 0, K = (int)qks.size();
    for (int a = 0; a < K; ++a)
        for (int b = a + 1; b < K; ++b)
            if ((qks[a] & qks[b]) == 0 && (cov[a] | cov[b]) == D.full) sp++;
    return sp;
}

// Check Theorem C: exists u with R(u) != empty, R(u) cap S(H_u) != empty, and R(u) <= S(H_u) U N^+_{H_2}(S(H_2))
static inline bool has_thm_c(const Digraph &D) {
    for (int u = 0; u < D.n; ++u) {
        uint32_t ru = D.in[u] & ~D.out[u];
        if (!ru) continue;
        uint32_t hu = D.full & ~((1u << u) | D.out[u]);
        uint32_t s0 = 0;
        for (int x = 0; x < D.n; ++x) if ((hu >> x) & 1) {
            if ((D.in[x] & hu) == 0) s0 |= 1u << x;
        }
        if ((ru & s0) == 0) continue;
        uint32_t h2 = hu & ~s0;
        uint32_t s1 = 0;
        for (int x = 0; x < D.n; ++x) if ((h2 >> x) & 1) {
            if ((D.in[x] & h2) == 0) s1 |= 1u << x;
        }
        uint32_t nplus_s1 = 0;
        uint32_t m = s1;
        while (m) { int x = __builtin_ctz(m); m &= m - 1; nplus_s1 |= (D.out[x] & h2); }
        if ((ru & ~(s0 | nplus_s1)) == 0) return true;
    }
    return false;
}

// General Strong P check for small n<=10
static inline bool has_strong_p_gen(const Digraph &D) {
    uint32_t reach2[16];
    for (int i = 0; i < D.n; ++i) {
        uint32_t r2 = (1u << i) | D.out[i], m = D.out[i];
        while (m) { int j = __builtin_ctz(m); m &= m - 1; r2 |= D.out[j]; }
        reach2[i] = r2;
    }
    vector<uint32_t> qks, cov;
    // Enumerate independent sets via DFS
    function<void(int, uint32_t, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t q, uint32_t forbid, uint32_t r2, uint32_t r1) {
        if (r2 == D.full) {
            qks.push_back(q);
            cov.push_back(r1);
            // still can extend? Actually supersets of QK might also be QKs, keep exploring!
        }
        for (int v = idx; v < D.n; ++v) {
            if ((forbid >> v) & 1) continue;
            dfs(v + 1, q | (1u << v), forbid | (1u << v) | D.out[v] | D.in[v], r2 | reach2[v], r1 | (1u << v) | D.out[v]);
        }
    };
    dfs(0, 0, 0, 0, 0);
    int K = (int)qks.size();
    for (int a = 0; a < K; ++a)
        for (int b = a + 1; b < K; ++b)
            if ((qks[a] & qks[b]) == 0 && (cov[a] | cov[b]) == D.full) return true;
    return false;
}

int main() {
    mt19937_64 rng(42424242ULL);
    cout << "=== Part 1: Alpha=2 SC diam>=3 non-Strong-P king/B structure (n=8..12) ===\n";
    for (int n = 8; n <= 12; ++n) {
        int min_kings_nonsp = 99, max_b_nonsp = -1, nonsp_nonsemi_b = 0, nonsp_tot = 0;
        for (int r = 0; r < 250; ++r) {
            Digraph D; D.n = n; D.full = (1u << n) - 1;
            memset(D.out, 0, sizeof(D.out)); memset(D.in, 0, sizeof(D.in));
            for (int i = 0; i < n; ++i) {
                int nxt = (i + 1) % n; D.out[i] |= 1u << nxt; D.in[nxt] |= 1u << i;
                for (int j = i + 2; j < n; ++j) if (!(i == 0 && j == n - 1)) { D.out[j] |= 1u << i; D.in[i] |= 1u << j; }
            }
            int cur = 1e9;
            for (int s = 0; s < 1000; ++s) {
                int u = rng() % n, v = rng() % n; if (u == v) continue;
                Digraph cand = D;
                cand.out[u] ^= 1u << v; cand.in[v] ^= 1u << u;
                if (!alpha_le_2(cand) || !is_sc(cand) || diameter(cand) < 3) continue;
                int kings; bool bsemi;
                int sp = count_strong_p_a2(cand, kings, bsemi);
                if (sp == 0) {
                    nonsp_tot++;
                    min_kings_nonsp = min(min_kings_nonsp, kings);
                    max_b_nonsp = max(max_b_nonsp, n - kings);
                    if (!bsemi) nonsp_nonsemi_b++;
                }
                // Drive toward sp==0 AND small kings (large |B|)!
                int sc = sp * 20 + kings * 3;
                if (sc <= cur || (rng() % 100 < 10)) { D = cand; cur = sc; }
            }
        }
        cout << "n=" << n << " nonSP=" << nonsp_tot
             << " min_kings=" << (min_kings_nonsp == 99 ? -1 : min_kings_nonsp)
             << " max_|B|=" << max_b_nonsp
             << " nonSP_with_nonSemi_B=" << nonsp_nonsemi_b << "\n";
    }

    cout << "\n=== Part 2: Delta^- <= 3 SC digraphs (n=7..10): Strong P & Thm C rate ===\n";
    for (int n = 7; n <= 10; ++n) {
        int sc_cnt = 0, d1_cnt = 0, thmc_cnt = 0, nonsp_cnt = 0, nonsp_d1 = 0;
        for (int trial = 0; trial < 4000; ++trial) {
            Digraph D; D.n = n; D.full = (1u << n) - 1;
            memset(D.out, 0, sizeof(D.out)); memset(D.in, 0, sizeof(D.in));
            // Random digraph with in-degree 1..3 per vertex
            for (int v = 0; v < n; ++v) {
                int deg = 1 + (rng() % 3);
                for (int t = 0; t < deg; ++t) {
                    int u = rng() % n;
                    if (u == v) continue;
                    D.out[u] |= 1u << v; D.in[v] |= 1u << u;
                }
            }
            if (!is_sc(D)) continue;
            sc_cnt++;
            bool has_d1 = false;
            for (int v = 0; v < n; ++v) if (__builtin_popcount(D.in[v]) == 1) has_d1 = true;
            if (has_d1) d1_cnt++;
            if (has_thm_c(D)) thmc_cnt++;
            if (!has_strong_p_gen(D)) {
                nonsp_cnt++;
                if (has_d1) nonsp_d1++;
            }
        }
        cout << "n=" << n << " SC=" << sc_cnt << " has_d1=" << d1_cnt
             << " ThmC_fires=" << thmc_cnt << " nonSP=" << nonsp_cnt << " nonSP_with_d1=" << nonsp_d1 << "\n";
    }
    return 0;
}
