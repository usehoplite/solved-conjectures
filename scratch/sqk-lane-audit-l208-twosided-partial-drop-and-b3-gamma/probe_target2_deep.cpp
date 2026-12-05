#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint16_t out[16];
    uint16_t in[16];
    uint16_t all_mask;
};

static inline bool is_sc(const Digraph &D) {
    uint16_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint16_t nxt = D.out[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != D.all_mask) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint16_t nxt = D.in[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == D.all_mask;
}

static inline uint16_t Nplus_set(const Digraph &D, uint16_t A) {
    uint16_t res = 0;
    uint16_t m = A;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        res |= D.out[u];
    }
    return res;
}

static inline bool is_indep(const Digraph &D, uint16_t A) {
    return (Nplus_set(D, A) & A) == 0;
}

static inline uint16_t sources_of(const Digraph &D, uint16_t sub) {
    uint16_t src = 0;
    uint16_t m = sub;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        if ((D.in[u] & sub) == 0) src |= (1u << u);
    }
    return src;
}

struct BranchVec {
    int8_t dp[16];
    int8_t dc[16];
    uint16_t A;
    uint16_t Dmask;
    uint16_t S;
};

static bool build_bvec(const Digraph &D, uint16_t A, bool iter_peel, bool require_nonempty_D, BranchVec &bv) {
    if (!A || !is_indep(D, A)) return false;
    uint16_t NpA = Nplus_set(D, A);
    uint16_t R = D.all_mask & ~(A | NpA);
    uint16_t Dm = R;
    if (iter_peel) {
        while (true) {
            uint16_t src = sources_of(D, Dm);
            if (!src) break;
            Dm &= ~src;
        }
    } else {
        uint16_t src = sources_of(D, Dm);
        Dm &= ~src;
        if (sources_of(D, Dm) != 0) return false;
    }
    if (require_nonempty_D && Dm == 0) return false;
    uint16_t S = R & ~Dm;

    uint16_t Asafe = 0, Ale1 = 0;
    uint16_t m = A;
    while (m) {
        int a = __builtin_ctz(m);
        m &= m - 1;
        int deg = __builtin_popcount(D.in[a] & Dm);
        if (deg == 0) Asafe |= (1u << a);
        if (deg <= 1) Ale1 |= (1u << a);
    }
    uint16_t NpAsafe = Nplus_set(D, Asafe);
    if (S) {
        uint16_t NppAsafe = Nplus_set(D, NpAsafe);
        if ((S & ~NppAsafe) != 0) return false;
    }
    uint16_t NpAle1 = Nplus_set(D, Ale1);
    uint16_t c2 = A | NpAsafe;
    uint16_t c1 = (Dm | NpAle1) & ~c2;
    bv.A = A;
    bv.Dmask = Dm;
    bv.S = S;
    for (int v = 0; v < D.n; ++v) {
        uint16_t bit = 1u << v;
        if (A & bit) bv.dp[v] = 1;
        else if (Dm & bit) bv.dp[v] = 0;
        else bv.dp[v] = -1;

        if (c2 & bit) bv.dc[v] = 1;
        else if (c1 & bit) bv.dc[v] = 0;
        else bv.dc[v] = -1;
    }
    return true;
}

static vector<BranchVec> get_bvecs(const Digraph &D, int max_sz, bool iter_peel, bool req_nonempty_D) {
    vector<BranchVec> res;
    int n = D.n;
    BranchVec bv;
    // size 1
    for (int a = 0; a < n; ++a) {
        if (build_bvec(D, 1u << a, iter_peel, req_nonempty_D, bv)) res.push_back(bv);
    }
    if (max_sz >= 2) {
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b) {
                uint16_t A = (1u << a) | (1u << b);
                if (build_bvec(D, A, iter_peel, req_nonempty_D, bv)) res.push_back(bv);
            }
    }
    if (max_sz >= 3 && n <= 12) {
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b)
                for (int c = b + 1; c < n; ++c) {
                    uint16_t A = (1u << a) | (1u << b) | (1u << c);
                    if (build_bvec(D, A, iter_peel, req_nonempty_D, bv)) res.push_back(bv);
                }
    }
    return res;
}

static bool check_k2(int n, const vector<BranchVec> &bvs) {
    int B = (int)bvs.size();
    for (int i = 0; i < B; ++i)
        for (int j = i + 1; j < B; ++j) {
            bool ok = true;
            for (int v = 0; v < n; ++v)
                if (bvs[i].dp[v] + bvs[j].dp[v] > 0 || bvs[i].dc[v] + bvs[j].dc[v] < 0) { ok = false; break; }
            if (ok) return true;
        }
    return false;
}

static bool check_k3(int n, const vector<BranchVec> &bvs) {
    int B = (int)bvs.size();
    for (int i = 0; i < B; ++i)
        for (int j = i + 1; j < B; ++j) {
            bool feas = true;
            for (int v = 0; v < n; ++v)
                if (bvs[i].dp[v] + bvs[j].dp[v] > 1 || bvs[i].dc[v] + bvs[j].dc[v] < -1) { feas = false; break; }
            if (!feas) continue;
            for (int k = j + 1; k < B; ++k) {
                bool ok = true;
                for (int v = 0; v < n; ++v)
                    if (bvs[i].dp[v] + bvs[j].dp[v] + bvs[k].dp[v] > 0 ||
                        bvs[i].dc[v] + bvs[j].dc[v] + bvs[k].dc[v] < 0) { ok = false; break; }
                if (ok) return true;
            }
        }
    return false;
}

static bool check_mw(int n, const vector<BranchVec> &bvs) {
    int B = (int)bvs.size();
    if (B == 0) return false;
    double w[32];
    for (int c = 0; c < 2 * n; ++c) w[c] = 1.0;
    vector<int> cnt(B, 0);
    for (int t = 1; t <= 120; ++t) {
        int best = -1;
        double best_sc = -1e18;
        for (int i = 0; i < B; ++i) {
            double sc = 0;
            for (int v = 0; v < n; ++v)
                sc += w[v] * (-bvs[i].dp[v]) + w[n + v] * (bvs[i].dc[v]);
            if (sc > best_sc) { best_sc = sc; best = i; }
        }
        if (best_sc < -1e-9) return false;
        cnt[best]++;
        bool ok = true;
        for (int v = 0; v < n; ++v) {
            int sp = 0, sc = 0;
            for (int i = 0; i < B; ++i) if (cnt[i]) {
                sp += cnt[i] * bvs[i].dp[v];
                sc += cnt[i] * bvs[i].dc[v];
            }
            if (sp > 0 || sc < 0) { ok = false; break; }
        }
        if (ok) return true;
        double eta = 0.35;
        for (int v = 0; v < n; ++v) {
            w[v] *= exp(-eta * (-bvs[best].dp[v]));
            w[n + v] *= exp(-eta * (bvs[best].dc[v]));
        }
        double s = 0;
        for (int c = 0; c < 2 * n; ++c) s += w[c];
        for (int c = 0; c < 2 * n; ++c) w[c] /= s;
    }
    return false;
}

static void print_digraph(const Digraph &D) {
    cout << "n=" << D.n << " arcs: ";
    for (int u = 0; u < D.n; ++u) {
        cout << u << "->{";
        bool first = true;
        for (int v = 0; v < D.n; ++v) if (D.out[u] & (1u << v)) {
            if (!first) cout << ",";
            cout << v;
            first = false;
        }
        cout << "} ";
    }
    cout << "\n";
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    cout << "=== PART 1: Exhaustive n=6 2-in-regular SC (555,750) — small-|A| & strictly-inductive ===\n";
    int n = 6;
    vector<uint16_t> pairs_for[6];
    for (int v = 0; v < n; ++v)
        for (int a = 0; a < n; ++a) if (a != v)
            for (int b = a + 1; b < n; ++b) if (b != v)
                pairs_for[v].push_back((1u << a) | (1u << b));

    long long tot = 0;
    long long esc_sz1_k2 = 0, esc_sz1_k3 = 0, esc_sz1_mw = 0;
    long long esc_sz2_k2 = 0, esc_sz2_k3 = 0, esc_sz2_mw = 0;
    long long esc_ind_k2 = 0, esc_ind_k3 = 0, esc_ind_mw = 0;
    vector<Digraph> sz1_mw_esc, ind_mw_esc;

    for (uint16_t p0 : pairs_for[0])
    for (uint16_t p1 : pairs_for[1])
    for (uint16_t p2 : pairs_for[2])
    for (uint16_t p3 : pairs_for[3])
    for (uint16_t p4 : pairs_for[4])
    for (uint16_t p5 : pairs_for[5]) {
        Digraph D{};
        D.n = 6; D.all_mask = 63;
        D.in[0]=p0; D.in[1]=p1; D.in[2]=p2; D.in[3]=p3; D.in[4]=p4; D.in[5]=p5;
        for (int u = 0; u < 6; ++u) D.out[u] = 0;
        for (int v = 0; v < 6; ++v) {
            uint16_t m = D.in[v];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; D.out[u] |= (1u << v); }
        }
        if (!is_sc(D)) continue;
        tot++;

        auto bv1 = get_bvecs(D, 1, true, false);
        bool s1_2 = check_k2(6, bv1);
        if (!s1_2) {
            esc_sz1_k2++;
            bool s1_3 = check_k3(6, bv1);
            if (!s1_3) {
                esc_sz1_k3++;
                if (!check_mw(6, bv1)) {
                    esc_sz1_mw++;
                    if (sz1_mw_esc.size() < 3) sz1_mw_esc.push_back(D);
                }
            }
        }

        if (!s1_2) {
            auto bv2 = get_bvecs(D, 2, true, false);
            bool s2_2 = check_k2(6, bv2);
            if (!s2_2) {
                esc_sz2_k2++;
                bool s2_3 = check_k3(6, bv2);
                if (!s2_3) {
                    esc_sz2_k3++;
                    if (!check_mw(6, bv2)) esc_sz2_mw++;
                }
            }
        }

        // Strictly inductive (Dmask != 0)
        auto bvind = get_bvecs(D, 3, true, true);
        bool i2 = check_k2(6, bvind);
        if (!i2) {
            esc_ind_k2++;
            bool i3 = check_k3(6, bvind);
            if (!i3) {
                esc_ind_k3++;
                if (!check_mw(6, bvind)) {
                    esc_ind_mw++;
                    if (ind_mw_esc.size() < 3) ind_mw_esc.push_back(D);
                }
            }
        }
    }
    cout << "Total n=6 2-in-reg SC: " << tot << "\n";
    cout << "  |A|=1 only:   k=2 esc=" << esc_sz1_k2 << ", k<=3 esc=" << esc_sz1_k3 << ", MW esc=" << esc_sz1_mw << "\n";
    cout << "  |A|<=2 only:  k=2 esc=" << esc_sz2_k2 << ", k<=3 esc=" << esc_sz2_k3 << ", MW esc=" << esc_sz2_mw << "\n";
    cout << "  Strictly ind: k=2 esc=" << esc_ind_k2 << ", k<=3 esc=" << esc_ind_k3 << ", MW esc=" << esc_ind_mw << "\n";
    if (!sz1_mw_esc.empty()) {
        cout << "  Sample |A|=1 MW escaper: "; print_digraph(sz1_mw_esc[0]);
    }
    if (!ind_mw_esc.empty()) {
        cout << "  Sample strictly-inductive MW escaper: "; print_digraph(ind_mw_esc[0]);
    }

    cout << "\n=== PART 2: Random oriented 2-in-regular SC (n=7..16, N=500) — |A|=1 and |A|<=2 ===\n";
    mt19937 rng(20261205);
    for (int nv = 7; nv <= 16; ++nv) {
        int N = (nv <= 14) ? 500 : 300;
        int got = 0, tries = 0;
        int e1_k2 = 0, e1_k3 = 0, e1_mw = 0;
        int e2_k2 = 0, e2_k3 = 0, e2_mw = 0;
        int ei2_k2 = 0, ei2_mw = 0;
        while (got < N && tries < 200000) {
            tries++;
            Digraph D{};
            D.n = nv; D.all_mask = (1u << nv) - 1;
            bool ok = true;
            for (int v = 0; v < nv; ++v) D.in[v] = D.out[v] = 0;
            for (int v = 0; v < nv && ok; ++v) {
                vector<int> cand;
                for (int u = 0; u < nv; ++u)
                    if (u != v && !(D.in[u] & (1u << v))) cand.push_back(u);
                if ((int)cand.size() < 2) { ok = false; break; }
                int i1 = rng() % cand.size(); int u1 = cand[i1]; cand.erase(cand.begin() + i1);
                int i2 = rng() % cand.size(); int u2 = cand[i2];
                D.in[v] = (1u << u1) | (1u << u2);
                D.out[u1] |= (1u << v); D.out[u2] |= (1u << v);
            }
            if (!ok || !is_sc(D)) continue;
            got++;

            auto bv1 = get_bvecs(D, 1, true, false);
            bool ok1 = check_k2(nv, bv1);
            if (!ok1) {
                e1_k2++;
                bool ok13 = check_k3(nv, bv1);
                if (!ok13) {
                    e1_k3++;
                    if (!check_mw(nv, bv1)) e1_mw++;
                }
            }
            if (!ok1) {
                auto bv2 = get_bvecs(D, 2, true, false);
                bool ok2 = check_k2(nv, bv2);
                if (!ok2) {
                    e2_k2++;
                    bool ok23 = check_k3(nv, bv2);
                    if (!ok23) {
                        e2_k3++;
                        if (!check_mw(nv, bv2)) e2_mw++;
                    }
                }
            }
            auto bvi2 = get_bvecs(D, 2, true, true);
            if (!check_k2(nv, bvi2)) {
                ei2_k2++;
                if (!check_mw(nv, bvi2)) ei2_mw++;
            }
        }
        cout << "n=" << setw(2) << nv << " (N=" << got << "): "
             << "|A|=1 [k2:" << e1_k2 << " k3:" << e1_k3 << " mw:" << e1_mw << "]  "
             << "|A|<=2 [k2:" << e2_k2 << " k3:" << e2_k3 << " mw:" << e2_mw << "]  "
             << "|A|<=2(D!=0) [k2:" << ei2_k2 << " mw:" << ei2_mw << "]\n";
    }
    return 0;
}
