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
        vis |= nxt;
        q |= nxt;
    }
    if (vis != D.full) return false;
    vis = 1u; q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt;
        q |= nxt;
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
            uint32_t non_ij = non_i & ~(D.out[j] | D.in[j] | (1u << j));
            if (non_ij) return false;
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
            uint32_t nxt = 0;
            uint32_t f = front;
            while (f) {
                int u = __builtin_ctz(f);
                f &= f - 1;
                nxt |= D.out[u];
            }
            nxt &= ~vis;
            if (!nxt) return 999;
            vis |= nxt;
            front = nxt;
            ++d;
        }
        if (d > mx) mx = d;
    }
    return mx;
}

static inline bool del_sf(const Digraph &D, int v) {
    uint32_t mask = D.full ^ (1u << v);
    for (int x = 0; x < D.n; ++x) {
        if (x == v) continue;
        if ((D.in[x] & mask) == 0) return false;
    }
    return true;
}

static inline bool has_gen_in_dom(const Digraph &D) {
    for (int u = 0; u < D.n; ++u) {
        uint32_t m = D.out[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if (((D.in[u] & ~(1u << v)) & ~D.in[v]) == 0 && del_sf(D, v)) {
                return true;
            }
        }
    }
    return false;
}

static inline bool has_gen_nonadj_in_dom(const Digraph &D) {
    for (int u = 0; u < D.n; ++u) {
        uint32_t nu = D.out[u] | D.in[u];
        uint32_t non_u = D.full & ~(nu | (1u << u));
        while (non_u) {
            int v = __builtin_ctz(non_u);
            non_u &= non_u - 1;
            uint32_t nv = D.out[v] | D.in[v];
            if ((D.in[u] & ~D.in[v]) == 0 && (nv & ~nu) == 0 && del_sf(D, v)) {
                return true;
            }
        }
    }
    return false;
}

struct QKInfo {
    vector<uint32_t> qks;
    vector<uint32_t> cov;
    int strong_p_pairs = 0;
    int kings = 0;
};

static inline QKInfo analyze_qks(const Digraph &D) {
    QKInfo res;
    uint32_t reach2[16];
    for (int i = 0; i < D.n; ++i) {
        uint32_t r1 = (1u << i) | D.out[i];
        uint32_t r2 = r1;
        uint32_t m = D.out[i];
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            r2 |= D.out[j];
        }
        reach2[i] = r2;
        if (r2 == D.full) {
            res.qks.push_back(1u << i);
            res.cov.push_back(r1);
            res.kings++;
        }
    }
    for (int i = 0; i < D.n; ++i) {
        uint32_t non_i = D.full & ~(D.out[i] | D.in[i] | (1u << i));
        uint32_t m = non_i & ~((1u << (i + 1)) - 1);
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            if ((reach2[i] | reach2[j]) == D.full) {
                res.qks.push_back((1u << i) | (1u << j));
                res.cov.push_back((1u << i) | D.out[i] | (1u << j) | D.out[j]);
            }
        }
    }
    int K = (int)res.qks.size();
    for (int a = 0; a < K; ++a) {
        for (int b = a + 1; b < K; ++b) {
            if ((res.qks[a] & res.qks[b]) == 0 && (res.cov[a] | res.cov[b]) == D.full) {
                res.strong_p_pairs++;
            }
        }
    }
    return res;
}

static void print_digraph(const Digraph &D, const string &label) {
    cout << label << " n=" << D.n << " arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.out[u] & (1u << v)) {
                if (!first) cout << ",";
                first = false;
                cout << "(" << u << "," << v << ")";
            }
        }
    }
    cout << "]\n";
}

static Digraph make_seed(int n, mt19937_64 &rng, bool allow_digons) {
    Digraph D;
    D.n = n;
    D.full = (1u << n) - 1;
    memset(D.out, 0, sizeof(D.out));
    memset(D.in, 0, sizeof(D.in));
    vector<int> bag(n);
    for (int i = 0; i < n; ++i) bag[i] = i % 5;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            int bi = bag[i], bj = bag[j];
            if (bi == bj) {
                int dir = rng() % (allow_digons ? 3 : 2);
                if (dir == 0 || dir == 2) { D.out[i] |= 1u << j; D.in[j] |= 1u << i; }
                if (dir == 1 || dir == 2) { D.out[j] |= 1u << i; D.in[i] |= 1u << j; }
            } else if ((bi + 1) % 5 == bj) {
                D.out[i] |= 1u << j; D.in[j] |= 1u << i;
            } else if ((bj + 1) % 5 == bi) {
                D.out[j] |= 1u << i; D.in[i] |= 1u << j;
            }
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(20261205ULL);
    for (int n = 7; n <= 12; ++n) {
        long long total_valid = 0;
        long long no_gid = 0;
        long long no_both = 0;
        long long diam4_sc = 0;
        long long diam4_no_gid = 0;
        long long diam4_no_both = 0;
        long long non_sp_diam3_no_gid = 0;
        long long non_sp_diam3_no_both = 0;
        long long non_sp_diam3_any = 0;
        int min_sp_no_both = 1e9;
        Digraph best_non_sp; best_non_sp.n = 0;
        Digraph sample_diam4_no_gid; sample_diam4_no_gid.n = 0;

        int restarts = (n <= 9) ? 400 : 250;
        int steps = (n <= 9) ? 1500 : 1000;

        for (int r = 0; r < restarts; ++r) {
            bool allow_digons = (r % 2 == 0);
            Digraph D = make_seed(n, rng, allow_digons);
            int cur_score = 1000000;
            for (int s = 0; s < steps; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph cand = D;
                int mode = rng() % 3;
                if (mode == 0) {
                    cand.out[u] ^= (1u << v);
                    cand.in[v] ^= (1u << u);
                } else if (mode == 1) {
                    bool uv = (cand.out[u] >> v) & 1;
                    bool vu = (cand.out[v] >> u) & 1;
                    if (uv && !vu) {
                        cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                        cand.out[v] |= (1u << u); cand.in[u] |= (1u << v);
                    } else if (!uv && vu) {
                        cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                        cand.out[u] |= (1u << v); cand.in[v] |= (1u << u);
                    } else {
                        cand.out[u] ^= (1u << v); cand.in[v] ^= (1u << u);
                    }
                } else {
                    if (!allow_digons) {
                        cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                        cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                        int st = rng() % 3;
                        if (st == 1) { cand.out[u] |= (1u << v); cand.in[v] |= (1u << u); }
                        else if (st == 2) { cand.out[v] |= (1u << u); cand.in[u] |= (1u << v); }
                    } else {
                        cand.out[u] ^= (1u << v); cand.in[v] ^= (1u << u);
                        if (rng() % 2) { cand.out[v] ^= (1u << u); cand.in[u] ^= (1u << v); }
                    }
                }
                if (!allow_digons && ((cand.out[u] >> v) & 1) && ((cand.out[v] >> u) & 1)) continue;
                if (!alpha_le_2(cand)) continue;
                if (!is_sc(cand)) continue;
                int dm = diameter(cand);
                if (dm < 3) continue;

                total_valid++;
                bool gid = has_gen_in_dom(cand);
                bool gnid = gid ? true : has_gen_nonadj_in_dom(cand);
                QKInfo qi = analyze_qks(cand);

                if (dm >= 4) {
                    diam4_sc++;
                    if (!gid) {
                        diam4_no_gid++;
                        if (sample_diam4_no_gid.n == 0) sample_diam4_no_gid = cand;
                        if (!gnid) diam4_no_both++;
                    }
                }
                if (qi.strong_p_pairs == 0) {
                    non_sp_diam3_any++;
                    if (!gid) {
                        non_sp_diam3_no_gid++;
                        if (best_non_sp.n == 0) best_non_sp = cand;
                        if (!gnid) non_sp_diam3_no_both++;
                    }
                }
                if (!gid) {
                    no_gid++;
                    if (!gnid) {
                        no_both++;
                        if (qi.strong_p_pairs < min_sp_no_both) min_sp_no_both = qi.strong_p_pairs;
                    }
                }

                int score = qi.strong_p_pairs * 10 + (gid ? 500 : 0) + (gnid ? 200 : 0);
                if (r % 4 == 0 && dm >= 4) score -= 300;
                if (score <= cur_score || (rng() % 100 < 12)) {
                    D = cand;
                    cur_score = score;
                }
            }
        }
        cout << "n=" << n
             << " valid=" << total_valid
             << " no_gid=" << no_gid
             << " no_both=" << no_both
             << " diam4_sc=" << diam4_sc
             << " diam4_no_gid=" << diam4_no_gid
             << " diam4_no_both=" << diam4_no_both
             << " nonSP_any=" << non_sp_diam3_any
             << " nonSP_no_gid=" << non_sp_diam3_no_gid
             << " nonSP_no_both=" << non_sp_diam3_no_both
             << " min_sp_no_both=" << (min_sp_no_both == 1e9 ? -1 : min_sp_no_both)
             << "\n";
        if (best_non_sp.n > 0) {
            print_digraph(best_non_sp, "  NON-SP NO-GID WITNESS");
        }
        if (sample_diam4_no_gid.n > 0) {
            print_digraph(sample_diam4_no_gid, "  DIAM4 NO-GID SAMPLE");
        }
    }
    return 0;
}
