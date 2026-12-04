#include <bits/stdc++.h>
using namespace std;

// Check B-covered-irreducible, alpha<=2, Delta(D_bar)<=3 digraphs for:
// (1) Non-edge inside T = V \ S_ok
// (2) M(b) cap T != empty (for b in B(u), u in T)
// (3) B(u) cap T != empty (for u in T)
// (4) |M_QK(u)| == 1 for u in T

struct Digraph {
    int n;
    uint32_t out[24], in[24];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void set_arc(int u, int v, bool val) {
        if (u == v) return;
        if (val) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t non_nbrs(int u) const {
        uint32_t full = (1u << n) - 1u;
        return full & ~(out[u] | in[u] | (1u << u));
    }
};

struct Analysis {
    bool alpha_le_2;
    int max_dbar;
    int bcov_cnt;
    uint32_t T_mask;
    uint32_t B_all[24];
    uint32_t M_all[24];
    int mqk_cnt[24];
    bool has_nonedge_in_T;
    bool has_Mb_cap_T;
    bool has_Bu_cap_T;
    bool has_mqk1_in_T;
};

Analysis analyze(const Digraph& D) {
    Analysis A{};
    A.alpha_le_2 = true;
    A.max_dbar = 0;
    A.bcov_cnt = 0;
    A.T_mask = 0;
    int n = D.n;
    uint32_t full = (1u << n) - 1u;

    for (int u = 0; u < n; ++u) {
        A.M_all[u] = D.non_nbrs(u);
        int deg = __builtin_popcount(A.M_all[u]);
        if (deg > A.max_dbar) A.max_dbar = deg;
        // Check alpha <= 2: M(u) must be a clique (no non-edges inside M(u))
        uint32_t m = A.M_all[u];
        while (m) {
            int x = __builtin_ctz(m);
            m &= m - 1;
            if ((A.M_all[u] & D.non_nbrs(x)) != 0) A.alpha_le_2 = false;
        }
    }

    // Compute B(u) and B-covered and S_ok
    for (int u = 0; u < n; ++u) {
        uint32_t n1 = D.out[u] | (1u << u);
        uint32_t n2 = n1;
        uint32_t tmp = D.out[u];
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            n2 |= D.out[v];
        }
        uint32_t Bu = full & ~(n2 | A.M_all[u]);
        A.B_all[u] = Bu;
        // Check if u is B-covered: exists b in Bu with M(u) cap N^-(b) == empty
        bool bcov = false;
        uint32_t bt = Bu;
        while (bt) {
            int b = __builtin_ctz(bt);
            bt &= bt - 1;
            if ((A.M_all[u] & D.in[b]) == 0) { bcov = true; break; }
        }
        if (bcov) A.bcov_cnt++;

        // Compute M_QK(u)
        uint32_t Mu = A.M_all[u];
        if (Mu == 0) {
            // {u} is QK iff Bu == 0
            A.mqk_cnt[u] = (Bu == 0 ? 1 : 0);
            if (Bu != 0) A.T_mask |= (1u << u);
        } else {
            // For each m in Mu, check if {u, m} is QK of D
            uint32_t mqk = 0;
            uint32_t mt = Mu;
            while (mt) {
                int m = __builtin_ctz(mt);
                mt &= mt - 1;
                // 2-step reach of {u, m}
                uint32_t r2 = n2 | (1u << m) | D.out[m];
                uint32_t om = D.out[m];
                while (om) {
                    int y = __builtin_ctz(om);
                    om &= om - 1;
                    r2 |= D.out[y];
                }
                if (r2 == full) mqk |= (1u << m);
            }
            A.mqk_cnt[u] = __builtin_popcount(mqk);
            // u in S_ok iff exists prob dist on mqk covering every x in Mu at >= 1/2
            // Since |Mu| <= 3 and Mu is semicomplete:
            // If |mqk| == 0 -> not S_ok.
            // If exists m in mqk dominating Mu -> S_ok.
            // If Mu is C3: S_ok iff |mqk| >= 2.
            bool ok = false;
            if (mqk != 0) {
                // Check if any single m in mqk dominates Mu
                uint32_t t = mqk;
                while (t) {
                    int m = __builtin_ctz(t);
                    t &= t - 1;
                    if ((Mu & ~(D.out[m] | (1u << m))) == 0) { ok = true; break; }
                }
                // Check if any pair in mqk covers Mu at >= 1/2 (i.e. union of N+[m1], N+[m2] == Mu)
                if (!ok && __builtin_popcount(mqk) >= 2) {
                    uint32_t t1 = mqk;
                    while (t1 && !ok) {
                        int m1 = __builtin_ctz(t1); t1 &= t1 - 1;
                        uint32_t c1 = Mu & (D.out[m1] | (1u << m1));
                        uint32_t t2 = t1;
                        while (t2) {
                            int m2 = __builtin_ctz(t2); t2 &= t2 - 1;
                            uint32_t c2 = Mu & (D.out[m2] | (1u << m2));
                            if ((c1 | c2) == Mu) { ok = true; break; }
                        }
                    }
                }
                // For |Mu| <= 3, if C3 then |mqk|>=2 already handled by pair!
            }
            if (!ok) A.T_mask |= (1u << u);
        }
    }

    // Check structural properties
    uint32_t t = A.T_mask;
    while (t) {
        int u = __builtin_ctz(t); t &= t - 1;
        if ((A.M_all[u] & A.T_mask) != 0) A.has_nonedge_in_T = true;
        if ((A.B_all[u] & A.T_mask) != 0) A.has_Bu_cap_T = true;
        if (A.mqk_cnt[u] == 1) A.has_mqk1_in_T = true;
        uint32_t bt = A.B_all[u];
        while (bt) {
            int b = __builtin_ctz(bt); bt &= bt - 1;
            if ((A.M_all[b] & A.T_mask) != 0) A.has_Mb_cap_T = true;
        }
    }
    return A;
}

void print_digraph(const Digraph& D, const Analysis& A, const string& label) {
    cout << "=== FOUND: " << label << " (n=" << D.n << ", |T|=" << __builtin_popcount(A.T_mask)
         << ", bcov=" << A.bcov_cnt << ", max_dbar=" << A.max_dbar << ") ===\n";
    cout << "  T = {";
    for (int i = 0; i < D.n; ++i) if ((A.T_mask >> i) & 1u) cout << i << " ";
    cout << "}\n";
    for (int i = 0; i < D.n; ++i) if ((A.T_mask >> i) & 1u) {
        cout << "  u=" << i << ": M(u)={";
        for (int j = 0; j < D.n; ++j) if ((A.M_all[i] >> j) & 1u) cout << j << " ";
        cout << "}, B(u)={";
        for (int j = 0; j < D.n; ++j) if ((A.B_all[i] >> j) & 1u) cout << j << " ";
        cout << "}, |M_QK(u)|=" << A.mqk_cnt[i] << "\n";
    }
    cout << "  non-edges: ";
    for (int i = 0; i < D.n; ++i)
        for (int j = i + 1; j < D.n; ++j)
            if (!D.has_arc(i, j) && !D.has_arc(j, i)) cout << "(" << i << "," << j << ") ";
    cout << "\n  arcs: ";
    for (int i = 0; i < D.n; ++i)
        for (int j = 0; j < D.n; ++j)
            if (D.has_arc(i, j)) cout << "(" << i << "," << j << ") ";
    cout << "\n";
}

// Guided SA to construct B-covered-irreducible alpha<=2 Delta(D_bar)<=3 with target property
bool search_target(int target_id, const string& name, mt19937_64& rng) {
    // target_id: 0 = non-edge in T, 1 = M(b) cap T != empty, 2 = B(u) cap T != empty, 3 = |M_QK(u)|==1 in T
    for (int n : {8, 9, 10, 11, 12, 13, 14}) {
        for (int restart = 0; restart < 120; ++restart) {
            // Seed a valid alpha<=2, Delta(D_bar)<=3 digraph
            Digraph D(n);
            // Start with random tournament
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);

            // Plant non-edges for u=0 (M(0)={1,2,3} C3) and u=1 (if target==0) or u=4
            auto make_nonedge = [&](int a, int b) { D.set_arc(a, b, false); D.set_arc(b, a, false); };
            auto orient = [&](int a, int b) { D.set_arc(a, b, true); D.set_arc(b, a, false); };

            if (target_id == 0 && n >= 10) {
                // Force u0=0, u1=1 non-adjacent!
                // M(0) = {1, 2, 3} C3: 1->2->3->1
                make_nonedge(0, 1); make_nonedge(0, 2); make_nonedge(0, 3);
                orient(1, 2); orient(2, 3); orient(3, 1);
                // M(1) = {0, 4, 5} C3: 0->4->5->0
                make_nonedge(1, 4); make_nonedge(1, 5);
                orient(0, 4); orient(4, 5); orient(5, 0);
            } else if (target_id == 1 && n >= 10) {
                // Force u0=0 in T (M(0)={1,2,3}), u1=4 in T (M(4)={5,6,7}), b=5 in B(0) -> M(b) contains 4!
                make_nonedge(0, 1); make_nonedge(0, 2); make_nonedge(0, 3);
                orient(1, 2); orient(2, 3); orient(3, 1);
                make_nonedge(4, 5); make_nonedge(4, 6); make_nonedge(4, 7);
                orient(5, 6); orient(6, 7); orient(7, 5);
            } else if (target_id == 2 && n >= 10) {
                // Force u0=0 in T, u1=4 in T with 4 in B(0)
                make_nonedge(0, 1); make_nonedge(0, 2); make_nonedge(0, 3);
                orient(1, 2); orient(2, 3); orient(3, 1);
                make_nonedge(4, 5); make_nonedge(4, 6); make_nonedge(4, 7);
                orient(5, 6); orient(6, 7); orient(7, 5);
                orient(4, 0);
            } else if (target_id == 3 && n >= 8) {
                make_nonedge(0, 1); make_nonedge(0, 2); make_nonedge(0, 3);
                orient(1, 2); orient(2, 3); orient(3, 1);
            }

            auto score_fn = [&](const Digraph& G, const Analysis& A) -> double {
                double sc = 0;
                if (!A.alpha_le_2) sc -= 100.0;
                if (A.max_dbar > 3) sc -= 50.0 * (A.max_dbar - 3);
                sc -= 10.0 * A.bcov_cnt;
                int tcnt = __builtin_popcount(A.T_mask);
                if (target_id == 0) {
                    if (A.has_nonedge_in_T) sc += 200.0;
                    // Reward 0 and 1 both in T and non-adjacent
                    if ((A.T_mask & 1u)) sc += 20.0;
                    if ((A.T_mask & 2u)) sc += 20.0;
                    if (!G.has_arc(0, 1) && !G.has_arc(1, 0)) sc += 15.0;
                    // Reward |M_QK(0)|, |M_QK(1)| small
                    sc -= 5.0 * (A.mqk_cnt[0] + A.mqk_cnt[1]);
                } else if (target_id == 1) {
                    if (A.has_Mb_cap_T) sc += 200.0;
                    sc += 15.0 * min(tcnt, 3);
                    if ((A.T_mask & 1u)) sc += 20.0;
                    if ((A.T_mask & 16u)) sc += 20.0;
                    // Reward b in B(0) having M(b) cap T != empty
                    sc -= 4.0 * (A.mqk_cnt[0] + A.mqk_cnt[4]);
                    if ((A.B_all[0] & (1u << 5))) sc += 25.0;
                } else if (target_id == 2) {
                    if (A.has_Bu_cap_T) sc += 200.0;
                    sc += 15.0 * min(tcnt, 3);
                    if ((A.T_mask & 1u)) sc += 20.0;
                    if ((A.T_mask & 16u)) sc += 20.0;
                    if ((A.B_all[0] & (1u << 4))) sc += 25.0;
                    sc -= 4.0 * (A.mqk_cnt[0] + A.mqk_cnt[4]);
                } else if (target_id == 3) {
                    if (A.has_mqk1_in_T) sc += 200.0;
                    if ((A.T_mask & 1u)) sc += 20.0;
                    if (A.mqk_cnt[0] == 1) sc += 40.0;
                    else sc -= 5.0 * abs(A.mqk_cnt[0] - 1);
                }
                return sc;
            };

            Analysis curA = analyze(D);
            double curS = score_fn(D, curA);
            double temp = 5.0;
            for (int step = 0; step < 3000; ++step) {
                if (curA.alpha_le_2 && curA.max_dbar <= 3 && curA.bcov_cnt == 0) {
                    bool hit = (target_id == 0 && curA.has_nonedge_in_T) ||
                               (target_id == 1 && curA.has_Mb_cap_T) ||
                               (target_id == 2 && curA.has_Bu_cap_T) ||
                               (target_id == 3 && curA.has_mqk1_in_T);
                    if (hit) {
                        print_digraph(D, curA, name);
                        return true;
                    }
                }
                Digraph nD = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int op = rng() % 4;
                if (op == 0) {
                    // flip orientation (if single arc) or add arc
                    bool uv = nD.has_arc(u, v), vu = nD.has_arc(v, u);
                    if (uv && !vu) { nD.set_arc(u, v, false); nD.set_arc(v, u, true); }
                    else if (!uv && vu) { nD.set_arc(u, v, true); nD.set_arc(v, u, false); }
                    else if (!uv && !vu) { nD.set_arc(u, v, true); }
                    else { nD.set_arc(u, v, false); }
                } else if (op == 1) {
                    // toggle arc u->v (allows digons and non-edges)
                    nD.set_arc(u, v, !nD.has_arc(u, v));
                } else {
                    // orient u->v or v->u
                    if (rng() & 1) { nD.set_arc(u, v, true); nD.set_arc(v, u, false); }
                    else { nD.set_arc(u, v, false); nD.set_arc(v, u, true); }
                }
                Analysis nA = analyze(nD);
                double nS = score_fn(nD, nA);
                if (nS >= curS || uniform_real_distribution<double>(0, 1)(rng) < exp((nS - curS) / temp)) {
                    D = nD; curA = nA; curS = nS;
                }
                temp *= 0.9985;
            }
        }
    }
    cout << "=== NOT FOUND: " << name << " ===\n";
    return false;
}

int main() {
    mt19937_64 rng(20261204ULL);
    search_target(0, "Non-edge inside T", rng);
    search_target(1, "M(b) cap T != empty", rng);
    search_target(2, "B(u) cap T != empty", rng);
    search_target(3, "|M_QK(u)| == 1 in T", rng);
    return 0;
}
