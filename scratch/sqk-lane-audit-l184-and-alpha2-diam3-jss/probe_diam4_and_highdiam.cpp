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
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != D.full) return false;
    vis = 1u; q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == D.full;
}

static inline bool alpha_le_2(const Digraph &D) {
    for (int i = 0; i < D.n; ++i) {
        uint32_t non_i = D.full & ~(D.out[i] | D.in[i] | (1u << i));
        uint32_t m = non_i & ~((1u << (i + 1)) - 1);
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            if (non_i & ~(D.out[j] | D.in[j] | (1u << j))) return false;
        }
    }
    return true;
}

static inline int diameter(const Digraph &D) {
    int mx = 0;
    for (int s = 0; s < D.n; ++s) {
        uint32_t vis = 1u << s, front = 1u << s;
        int d = 0;
        while (vis != D.full) {
            uint32_t nxt = 0, f = front;
            while (f) { int u = __builtin_ctz(f); f &= f - 1; nxt |= D.out[u]; }
            nxt &= ~vis;
            if (!nxt) return 999;
            vis |= nxt; front = nxt; ++d;
        }
        if (d > mx) mx = d;
    }
    return mx;
}

static inline int min_indeg(const Digraph &D) {
    int md = 99;
    for (int i = 0; i < D.n; ++i) md = min(md, __builtin_popcount(D.in[i]));
    return md;
}

static inline bool del_sf(const Digraph &D, int v) {
    uint32_t mask = D.full ^ (1u << v);
    for (int x = 0; x < D.n; ++x) if (x != v && (D.in[x] & mask) == 0) return false;
    return true;
}

static inline bool has_gen_in_dom(const Digraph &D) {
    for (int u = 0; u < D.n; ++u) {
        uint32_t m = D.out[u];
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if (((D.in[u] & ~(1u << v)) & ~D.in[v]) == 0 && del_sf(D, v)) return true;
        }
    }
    return false;
}

static inline bool has_gen_nonadj_in_dom(const Digraph &D) {
    for (int u = 0; u < D.n; ++u) {
        uint32_t nu = D.out[u] | D.in[u];
        uint32_t non_u = D.full & ~(nu | (1u << u));
        while (non_u) {
            int v = __builtin_ctz(non_u); non_u &= non_u - 1;
            uint32_t nv = D.out[v] | D.in[v];
            if ((D.in[u] & ~D.in[v]) == 0 && (nv & ~nu) == 0 && del_sf(D, v)) return true;
        }
    }
    return false;
}

static inline int count_strong_p(const Digraph &D, int &kings_out, int &qks_out) {
    vector<uint32_t> qks, cov;
    uint32_t reach2[16];
    kings_out = 0;
    for (int i = 0; i < D.n; ++i) {
        uint32_t r1 = (1u << i) | D.out[i];
        uint32_t r2 = r1, m = D.out[i];
        while (m) { int j = __builtin_ctz(m); m &= m - 1; r2 |= D.out[j]; }
        reach2[i] = r2;
        if (r2 == D.full) { qks.push_back(1u << i); cov.push_back(r1); kings_out++; }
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
    qks_out = (int)qks.size();
    int sp = 0, K = (int)qks.size();
    for (int a = 0; a < K; ++a)
        for (int b = a + 1; b < K; ++b)
            if ((qks[a] & qks[b]) == 0 && (cov[a] | cov[b]) == D.full) sp++;
    return sp;
}

static Digraph make_path_seed(int n, mt19937_64 &rng, bool allow_digons) {
    Digraph D; D.n = n; D.full = (1u << n) - 1;
    memset(D.out, 0, sizeof(D.out)); memset(D.in, 0, sizeof(D.in));
    // Directed cycle 0->1->...->n-1->0 plus all backward arcs j->i for j>=i+2 (except maybe a few dropped)
    for (int i = 0; i < n; ++i) {
        int nxt = (i + 1) % n;
        D.out[i] |= 1u << nxt; D.in[nxt] |= 1u << i;
    }
    for (int i = 0; i < n; ++i) {
        for (int j = i + 2; j < n; ++j) {
            if (i == 0 && j == n - 1) continue;
            D.out[j] |= 1u << i; D.in[i] |= 1u << j;
        }
    }
    return D;
}

static void print_digraph(const Digraph &D, const string &label) {
    int kings, qks;
    int sp = count_strong_p(D, kings, qks);
    cout << label << " n=" << D.n << " diam=" << diameter(D)
         << " dmin=" << min_indeg(D) << " gid=" << has_gen_in_dom(D)
         << " gnid=" << has_gen_nonadj_in_dom(D)
         << " kings=" << kings << " qks=" << qks << " sp=" << sp << " arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.out[u] & (1u << v)) { if (!first) cout << ","; first = false; cout << "(" << u << "," << v << ")"; }
    cout << "]\n";
}

int main() {
    mt19937_64 rng(998244353ULL);
    for (int n = 7; n <= 13; ++n) {
        long long checked = 0, diam4_nonsp_any = 0, diam4_nonsp_nogid = 0;
        int max_diam_nogid = 0, max_diam_nogid_dmin2 = 0;
        int min_sp_diam4_any = 1e9, min_sp_diam4_nogid = 1e9;
        Digraph w_diam4_nonsp; w_diam4_nonsp.n = 0;
        Digraph w_maxdiam_dmin2; w_maxdiam_dmin2.n = 0;

        int restarts = (n <= 10) ? 350 : 200;
        int steps = (n <= 10) ? 1500 : 1000;
        for (int r = 0; r < restarts; ++r) {
            bool allow_digons = (r % 2 == 0);
            Digraph D = make_path_seed(n, rng, allow_digons);
            int cur = 1e9;
            int goal = r % 3; // 0: diam>=4 & min sp; 1: max diam & !gid & dmin>=2; 2: diam>=4 & !gid & min sp
            for (int s = 0; s < steps; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph cand = D;
                cand.out[u] ^= (1u << v); cand.in[v] ^= (1u << u);
                if (!allow_digons && ((cand.out[u] >> v) & 1) && ((cand.out[v] >> u) & 1)) {
                    cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                }
                if (!alpha_le_2(cand)) continue;
                if (!is_sc(cand)) continue;
                int dm = diameter(cand);
                if (dm < 4) continue;
                checked++;
                bool gid = has_gen_in_dom(cand);
                int dmin = min_indeg(cand);
                int kings, qks;
                int sp = count_strong_p(cand, kings, qks);

                if (sp < min_sp_diam4_any) min_sp_diam4_any = sp;
                if (sp == 0) {
                    diam4_nonsp_any++;
                    if (w_diam4_nonsp.n == 0) w_diam4_nonsp = cand;
                    if (!gid) diam4_nonsp_nogid++;
                }
                if (!gid) {
                    if (dm > max_diam_nogid) max_diam_nogid = dm;
                    if (sp < min_sp_diam4_nogid) min_sp_diam4_nogid = sp;
                    if (dmin >= 2 && dm > max_diam_nogid_dmin2) {
                        max_diam_nogid_dmin2 = dm;
                        w_maxdiam_dmin2 = cand;
                    }
                }

                int sc = 0;
                if (goal == 0) sc = sp * 20;
                else if (goal == 1) sc = -dm * 50 + (gid ? 400 : 0) + (dmin < 2 ? 300 : 0);
                else sc = sp * 20 + (gid ? 400 : 0) + (dmin < 2 ? 200 : 0);
                if (sc <= cur || (rng() % 100 < 10)) {
                    D = cand; cur = sc;
                }
            }
        }
        cout << "n=" << n
             << " diam4_checked=" << checked
             << " diam4_nonSP_any=" << diam4_nonsp_any
             << " diam4_nonSP_nogid=" << diam4_nonsp_nogid
             << " min_sp_d4=" << (min_sp_diam4_any == 1e9 ? -1 : min_sp_diam4_any)
             << " min_sp_d4_nogid=" << (min_sp_diam4_nogid == 1e9 ? -1 : min_sp_diam4_nogid)
             << " max_diam_nogid=" << max_diam_nogid
             << " max_diam_nogid_dmin2=" << max_diam_nogid_dmin2
             << "\n";
        if (w_diam4_nonsp.n > 0) print_digraph(w_diam4_nonsp, "  DIAM4 NON-SP");
        if (w_maxdiam_dmin2.n > 0 && n <= 10) print_digraph(w_maxdiam_dmin2, "  MAXDIAM NOGID DMIN>=2");
    }
    return 0;
}
