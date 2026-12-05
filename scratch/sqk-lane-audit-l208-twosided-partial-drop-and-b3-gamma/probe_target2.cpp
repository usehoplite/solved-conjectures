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

struct BranchInfo {
    uint16_t A;
    uint16_t NpA;
    uint16_t S;
    uint16_t Dmask;
    uint16_t Asafe;
    uint16_t Ale1;
    uint16_t NpAsafe;
    uint16_t NpAle1;
    bool valid;
};

static inline BranchInfo build_branch(const Digraph &D, uint16_t A, bool allow_S) {
    BranchInfo b{};
    b.A = A;
    b.valid = false;
    if (!A || !is_indep(D, A)) return b;
    uint16_t NpA = Nplus_set(D, A);
    b.NpA = NpA;
    uint16_t R = D.all_mask & ~(A | NpA);
    uint16_t Dm = R;
    if (allow_S) {
        while (true) {
            uint16_t src = sources_of(D, Dm);
            if (!src) break;
            Dm &= ~src;
        }
    } else {
        if (sources_of(D, R) != 0) return b;
    }
    uint16_t S = R & ~Dm;
    b.S = S;
    b.Dmask = Dm;

    uint16_t Asafe = 0, Ale1 = 0;
    uint16_t m = A;
    while (m) {
        int a = __builtin_ctz(m);
        m &= m - 1;
        int deg = __builtin_popcount(D.in[a] & Dm);
        if (deg == 0) Asafe |= (1u << a);
        if (deg <= 1) Ale1 |= (1u << a);
    }
    b.Asafe = Asafe;
    b.Ale1 = Ale1;
    b.NpAsafe = Nplus_set(D, Asafe);
    b.NpAle1 = Nplus_set(D, Ale1);

    if (S) {
        uint16_t NppAsafe = Nplus_set(D, b.NpAsafe);
        if ((S & ~NppAsafe) != 0) return b;
    }
    b.valid = true;
    return b;
}

static bool check_thm2C(const Digraph &D, const vector<BranchInfo> &branches) {
    int B = (int)branches.size();
    for (int i = 0; i < B; ++i) {
        const auto &b1 = branches[i];
        if (b1.Ale1 != b1.A) continue;
        for (int j = i + 1; j < B; ++j) {
            const auto &b2 = branches[j];
            if (b2.Ale1 != b2.A) continue;
            if ((b1.A & b2.A) != 0) continue;
            if ((b2.A & ~b1.NpA) != 0) continue;
            if ((b1.A & ~b2.NpA) != 0) continue;
            if ((b2.S & ~b1.NpAsafe) != 0) continue;
            if ((b1.S & ~b2.NpAsafe) != 0) continue;
            return true;
        }
    }
    return false;
}

static bool has_nontrivial_module(const Digraph &D) {
    int n = D.n;
    if (n > 12) return false;
    int lim = 1 << n;
    for (int M = 3; M < lim - 1; ++M) {
        int pc = __builtin_popcount(M);
        if (pc < 2 || pc > n - 1) continue;
        uint16_t ext = D.all_mask & ~M;
        int first = __builtin_ctz(M);
        uint16_t out0 = D.out[first] & ext;
        uint16_t in0 = D.in[first] & ext;
        bool ok = true;
        uint16_t m = M & ~(1u << first);
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if ((D.out[u] & ext) != out0 || (D.in[u] & ext) != in0) {
                ok = false;
                break;
            }
        }
        if (ok) return true;
    }
    return false;
}

struct BranchVec {
    int8_t dp[16];
    int8_t dc[16];
    uint16_t A;
};

static vector<BranchVec> make_bvecs(const Digraph &D, const vector<BranchInfo> &branches) {
    vector<BranchVec> res;
    res.reserve(branches.size());
    int n = D.n;
    for (const auto &b : branches) {
        BranchVec bv{};
        bv.A = b.A;
        uint16_t c2 = b.A | b.NpAsafe;
        uint16_t c1 = (b.Dmask | b.NpAle1) & ~c2;
        for (int v = 0; v < n; ++v) {
            uint16_t bit = 1u << v;
            if (b.A & bit) bv.dp[v] = 1;
            else if (b.Dmask & bit) bv.dp[v] = 0;
            else bv.dp[v] = -1;

            if (c2 & bit) bv.dc[v] = 1;
            else if (c1 & bit) bv.dc[v] = 0;
            else bv.dc[v] = -1;
        }
        res.push_back(bv);
    }
    return res;
}

static bool check_k2_general(int n, const vector<BranchVec> &bvs) {
    int B = (int)bvs.size();
    for (int i = 0; i < B; ++i) {
        for (int j = i + 1; j < B; ++j) {
            bool ok = true;
            for (int v = 0; v < n; ++v) {
                if (bvs[i].dp[v] + bvs[j].dp[v] > 0 || bvs[i].dc[v] + bvs[j].dc[v] < 0) {
                    ok = false; break;
                }
            }
            if (ok) return true;
        }
    }
    return false;
}

static bool check_k3_general(int n, const vector<BranchVec> &bvs) {
    int B = (int)bvs.size();
    for (int i = 0; i < B; ++i) {
        for (int j = i + 1; j < B; ++j) {
            bool feas = true;
            for (int v = 0; v < n; ++v) {
                if (bvs[i].dp[v] + bvs[j].dp[v] > 1 || bvs[i].dc[v] + bvs[j].dc[v] < -1) {
                    feas = false; break;
                }
            }
            if (!feas) continue;
            for (int k = j + 1; k < B; ++k) {
                bool ok = true;
                for (int v = 0; v < n; ++v) {
                    if (bvs[i].dp[v] + bvs[j].dp[v] + bvs[k].dp[v] > 0 ||
                        bvs[i].dc[v] + bvs[j].dc[v] + bvs[k].dc[v] < 0) {
                        ok = false; break;
                    }
                }
                if (ok) return true;
            }
        }
    }
    return false;
}

static bool check_k_general_mw(int n, const vector<BranchVec> &bvs) {
    int B = (int)bvs.size();
    if (B == 0) return false;
    double w[32];
    for (int c = 0; c < 2 * n; ++c) w[c] = 1.0;
    vector<int> cnt(B, 0);
    int T = 100;
    for (int t = 1; t <= T; ++t) {
        int best = -1;
        double best_sc = -1e18;
        for (int i = 0; i < B; ++i) {
            double sc = 0;
            for (int v = 0; v < n; ++v) {
                sc += w[v] * (-bvs[i].dp[v]) + w[n + v] * (bvs[i].dc[v]);
            }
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
        double eta = 0.4;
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

static vector<BranchInfo> get_branches(const Digraph &D, bool allow_S) {
    vector<BranchInfo> res;
    int lim = 1 << D.n;
    for (uint16_t A = 1; A < lim; ++A) {
        if (!is_indep(D, A)) continue;
        BranchInfo b = build_branch(D, A, allow_S);
        if (b.valid) res.push_back(b);
    }
    return res;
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

    cout << "=== PART 1: Exhaustive n=6 2-in-regular SC digraphs ===\n";
    int n = 6;
    vector<uint16_t> pairs_for[6];
    for (int v = 0; v < n; ++v) {
        for (int a = 0; a < n; ++a) if (a != v)
            for (int b = a + 1; b < n; ++b) if (b != v)
                pairs_for[v].push_back((1u << a) | (1u << b));
    }

    long long total_sc = 0;
    long long esc_thm2C = 0;
    long long esc_k2gen = 0;
    long long esc_k3gen = 0;
    long long esc_mw = 0;
    long long esc_thm2C_and_mod = 0;
    vector<Digraph> thm2C_escapers;
    vector<Digraph> k3_escapers;
    vector<Digraph> mw_escapers;

    for (uint16_t p0 : pairs_for[0])
    for (uint16_t p1 : pairs_for[1])
    for (uint16_t p2 : pairs_for[2])
    for (uint16_t p3 : pairs_for[3])
    for (uint16_t p4 : pairs_for[4])
    for (uint16_t p5 : pairs_for[5]) {
        Digraph D{};
        D.n = 6;
        D.all_mask = (1u << 6) - 1;
        D.in[0] = p0; D.in[1] = p1; D.in[2] = p2;
        D.in[3] = p3; D.in[4] = p4; D.in[5] = p5;
        for (int u = 0; u < 6; ++u) D.out[u] = 0;
        for (int v = 0; v < 6; ++v) {
            uint16_t m = D.in[v];
            while (m) {
                int u = __builtin_ctz(m);
                m &= m - 1;
                D.out[u] |= (1u << v);
            }
        }
        if (!is_sc(D)) continue;
        total_sc++;

        auto branches = get_branches(D, true);
        if (check_thm2C(D, branches)) continue;
        esc_thm2C++;
        if (thm2C_escapers.size() < 30) thm2C_escapers.push_back(D);

        if (!has_nontrivial_module(D)) esc_thm2C_and_mod++;

        auto bvs = make_bvecs(D, branches);
        bool ok2 = check_k2_general(6, bvs);
        if (!ok2) esc_k2gen++;
        bool ok3 = ok2 || check_k3_general(6, bvs);
        if (!ok3) {
            esc_k3gen++;
            if (k3_escapers.size() < 30) k3_escapers.push_back(D);
        }
        bool okmw = ok3 || check_k_general_mw(6, bvs);
        if (!okmw) {
            esc_mw++;
            if (mw_escapers.size() < 30) mw_escapers.push_back(D);
        }
    }

    cout << "Total n=6 2-in-regular SC: " << total_sc << "\n";
    cout << "Escapers of Thm 2.C (exact 2-branch): " << esc_thm2C << "\n";
    cout << "Escapers of Thm 2.C + Modular Prime:  " << esc_thm2C_and_mod << "\n";
    cout << "Escapers of Gen 2-branch (Thm 2.D k=2): " << esc_k2gen << "\n";
    cout << "Escapers of Gen <=3-branch (Thm 2.D k<=3): " << esc_k3gen << "\n";
    cout << "Escapers of Gen k-branch (MW): " << esc_mw << "\n";

    cout << "\nSample Thm 2.C escapers (up to 5):\n";
    for (int i = 0; i < min(5, (int)thm2C_escapers.size()); ++i) {
        cout << "  [" << i << "] mod=" << has_nontrivial_module(thm2C_escapers[i]) << " ";
        print_digraph(thm2C_escapers[i]);
    }
    if (!mw_escapers.empty()) {
        cout << "\nSample MW escapers:\n";
        for (int i = 0; i < min(5, (int)mw_escapers.size()); ++i) {
            cout << "  [" << i << "] ";
            print_digraph(mw_escapers[i]);
        }
    }

    cout << "\n=== PART 2: Random oriented 2-in-regular SC digraphs (n=7..12) ===\n";
    mt19937 rng(20261205);
    for (int nv = 7; nv <= 12; ++nv) {
        int N = (nv <= 10) ? 500 : 250;
        int got = 0;
        int e2C = 0, e2C_mod = 0, ek2 = 0, ek3 = 0, emw = 0;
        Digraph sample_esc{};
        bool has_sample = false;

        int tries = 0;
        while (got < N && tries < 200000) {
            tries++;
            Digraph D{};
            D.n = nv;
            D.all_mask = (1u << nv) - 1;
            bool ok = true;
            for (int v = 0; v < nv; ++v) D.in[v] = D.out[v] = 0;
            for (int v = 0; v < nv && ok; ++v) {
                vector<int> cand;
                for (int u = 0; u < nv; ++u) {
                    if (u == v) continue;
                    if (D.in[u] & (1u << v)) continue;
                    cand.push_back(u);
                }
                if ((int)cand.size() < 2) { ok = false; break; }
                int i1 = rng() % cand.size();
                int u1 = cand[i1];
                cand.erase(cand.begin() + i1);
                int i2 = rng() % cand.size();
                int u2 = cand[i2];
                D.in[v] = (1u << u1) | (1u << u2);
                D.out[u1] |= (1u << v);
                D.out[u2] |= (1u << v);
            }
            if (!ok || !is_sc(D)) continue;
            got++;

            auto branches = get_branches(D, true);
            bool ok2C = check_thm2C(D, branches);
            if (!ok2C) {
                e2C++;
                if (!has_nontrivial_module(D)) e2C_mod++;
                auto bvs = make_bvecs(D, branches);
                bool ok2 = check_k2_general(nv, bvs);
                if (!ok2) ek2++;
                bool ok3 = ok2 || check_k3_general(nv, bvs);
                if (!ok3) ek3++;
                bool okmw = ok3 || check_k_general_mw(nv, bvs);
                if (!okmw) {
                    emw++;
                    if (!has_sample) { sample_esc = D; has_sample = true; }
                }
            }
        }
        cout << "n=" << nv << " (N=" << got << "): Thm2C_esc=" << e2C
             << " (+Mod=" << e2C_mod << ")"
             << " Gen2_esc=" << ek2
             << " Gen3_esc=" << ek3
             << " GenMW_esc=" << emw << "\n";
        if (has_sample) {
            cout << "  Sample MW escaper at n=" << nv << ": ";
            print_digraph(sample_esc);
        }
    }
    return 0;
}
