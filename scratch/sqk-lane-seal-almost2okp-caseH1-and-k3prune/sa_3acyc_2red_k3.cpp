#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint64_t out[64];
    uint64_t in[64];
    uint64_t A[3];
};

static inline int popcnt(uint64_t m) { return __builtin_popcountll(m); }

static inline uint64_t Np(const Digraph& D, uint64_t S, uint64_t V) {
    uint64_t r = 0, tmp = S;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        r |= D.out[u];
    }
    return r & V;
}

static inline uint64_t ok_acyclic(const Digraph& D, uint64_t S) {
    uint64_t rem = S, K = 0;
    while (rem) {
        uint64_t tmp = rem;
        int found = -1;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if ((D.in[u] & rem) == 0) { found = u; break; }
        }
        if (found < 0) return ~0ULL;
        K |= (1ULL << found);
        rem &= ~((1ULL << found) | (D.out[found] & rem));
    }
    return K;
}

static inline bool is_qk(const Digraph& D, uint64_t Q, uint64_t V) {
    uint64_t r1 = Q, tmp = Q;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if (D.out[u] & Q) return false;
        r1 |= (D.out[u] & V);
    }
    uint64_t r2 = r1;
    tmp = r1;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        r2 |= (D.out[u] & V);
    }
    return r2 == V;
}

static inline pair<uint64_t, uint64_t> two_set_2okp(const Digraph& D, uint64_t V, uint64_t A1, uint64_t A2) {
    A1 &= V; A2 &= V;
    uint64_t X = A2 & ~Np(D, A1, V);
    uint64_t tA1 = A1 | X;
    uint64_t tA2 = A2 & ~X;
    uint64_t U = tA1 & ~Np(D, tA2, V);
    uint64_t K_UX = ok_acyclic(D, U & X);
    uint64_t K_U1 = ok_acyclic(D, (U & A1) & ~Np(D, K_UX, V));
    uint64_t K_U = K_UX | K_U1;
    uint64_t Wp = tA2 & ~Np(D, K_U, V);
    uint64_t K_Wp = ok_acyclic(D, Wp);
    uint64_t Q1 = K_U | K_Wp;

    uint64_t B1 = tA1 & ~K_U;
    uint64_t Y0 = (tA2 & ~K_Wp) & ~Np(D, B1, V);
    uint64_t K_Y0 = ok_acyclic(D, Y0);
    uint64_t B1p = B1 & ~Np(D, K_Y0, V);
    uint64_t K_B1X = ok_acyclic(D, B1p & X);
    uint64_t K_B11 = ok_acyclic(D, (B1p & A1) & ~Np(D, K_B1X, V));
    uint64_t Q2 = K_Y0 | K_B1X | K_B11;
    return {Q1, Q2};
}

struct PeelRes { uint64_t I, P, S_iso, R_sf; };

static inline PeelRes peel_sf(const Digraph& D, uint64_t V) {
    uint64_t rem = V, I = 0, P = 0, S_iso = 0;
    while (rem) {
        uint64_t srcs = 0, tmp = rem;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if ((D.in[u] & rem) == 0) srcs |= (1ULL << u);
        }
        if (!srcs) break;
        int act = -1;
        tmp = srcs;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if (D.out[u] & rem) { act = u; break; }
        }
        if (act >= 0) {
            I |= (1ULL << act);
            uint64_t nb = D.out[act] & rem;
            P |= nb;
            rem &= ~((1ULL << act) | nb);
        } else {
            int u = __builtin_ctzll(srcs);
            S_iso |= (1ULL << u);
            rem &= ~(1ULL << u);
        }
    }
    return {I, P, S_iso, rem};
}

// 2-Redundant K3-Pruning on one cyclic permutation (p1, p2, p3)
static inline int pruned_k3_perm(const Digraph& D, int p1, int p2, int p3, bool prune_all) {
    uint64_t allV = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    uint64_t K3 = ok_acyclic(D, D.A[p3]);
    uint64_t R = allV & ~(K3 | Np(D, K3, allV));
    PeelRes pr = peel_sf(D, R);
    uint64_t SrcR = 0, tmp = R;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[u] & R) == 0) SrcR |= (1ULL << u);
    }
    uint64_t U = pr.S_iso & SrcR;
    auto [Q1, Q2] = two_set_2okp(D, pr.R_sf, D.A[p1], D.A[p2]);
    int best = D.n;
    for (uint64_t Qbase : {pr.I | Q1, pr.I | Q2}) {
        uint64_t C = K3, Q = Qbase;
        while (true) {
            uint64_t hit = C & Np(D, Q, allV);
            uint64_t newC = C & ~hit;
            uint64_t cur = Q | newC;
            uint64_t r1 = cur | Np(D, cur, allV);
            uint64_t r2 = r1 | Np(D, r1, allV);
            uint64_t addU = U & ~r2;
            if (newC == C && addU == 0) break;
            C = newC;
            Q |= addU;
        }
        uint64_t fullQ = Q | C;
        // Prune 2-redundant vertices (first from C, and if prune_all also from Q)
        uint64_t cand = prune_all ? fullQ : C;
        bool changed = true;
        while (changed) {
            changed = false;
            uint64_t t = cand & fullQ;
            while (t) {
                int v = __builtin_ctzll(t);
                t &= t - 1;
                uint64_t testQ = fullQ & ~(1ULL << v);
                if (is_qk(D, testQ, allV)) {
                    fullQ = testQ;
                    changed = true;
                    break;
                }
            }
        }
        best = min(best, popcnt(fullQ));
    }
    return best;
}

int main() {
    mt19937_64 rng(99160);
    vector<int> ns = {15, 18, 21, 24, 27, 30, 33, 36, 39};
    int total_evals = 0, fails_k3 = 0, fails_all = 0;
    int best_k3 = -100, best_all = -100;
    for (int mode = 0; mode < 4; ++mode) {
        bool oriented = (mode % 2 == 0);
        bool sinkfree = (mode < 2);
        int me = 0, fk = 0, fa = 0, bk = -100, ba = -100;
        for (int n : ns) {
            int half = n / 2;
            for (int trial = 0; trial < 25; ++trial) {
                Digraph D{};
                D.n = n;
                int s1 = n / 3, s2 = n / 3;
                D.A[0] = (1ULL << s1) - 1;
                D.A[1] = (((1ULL << (s1 + s2)) - 1) & ~D.A[0]);
                D.A[2] = (((1ULL << n) - 1) & ~(D.A[0] | D.A[1]));
                auto part = [&](int u) { return (u < s1) ? 0 : (u < s1 + s2 ? 1 : 2); };
                auto add_edge = [&](int u, int v) { D.out[u] |= (1ULL << v); D.in[v] |= (1ULL << u); };
                auto del_edge = [&](int u, int v) { D.out[u] &= ~(1ULL << v); D.in[v] &= ~(1ULL << u); };
                for (int u = 0; u < n; ++u) {
                    for (int v = 0; v < n; ++v) {
                        if (u == v) continue;
                        if (part(u) == part(v) && u > v) continue;
                        if (oriented && ((D.out[v] >> u) & 1)) continue;
                        if ((rng() % 100) < 20) add_edge(u, v);
                    }
                }
                for (int u = 0; u < n; ++u) {
                    if (D.in[u] == 0) {
                        for (int t = 0; t < 30; ++t) {
                            int v = rng() % n;
                            if (v == u) continue;
                            if (part(v) == part(u) && v > u) continue;
                            if (oriented && ((D.out[u] >> v) & 1)) continue;
                            add_edge(v, u); break;
                        }
                    }
                    if (sinkfree && D.out[u] == 0) {
                        for (int t = 0; t < 30; ++t) {
                            int v = rng() % n;
                            if (v == u) continue;
                            if (part(u) == part(v) && u > v) continue;
                            if (oriented && ((D.out[v] >> u) & 1)) continue;
                            add_edge(u, v); break;
                        }
                    }
                }
                bool sf = true;
                for (int u = 0; u < n; ++u) if (D.in[u] == 0) sf = false;
                if (!sf) continue;
                auto eval = [&](bool pa) {
                    int r0 = pruned_k3_perm(D, 0, 1, 2, pa);
                    int r1 = pruned_k3_perm(D, 1, 2, 0, pa);
                    int r2 = pruned_k3_perm(D, 2, 0, 1, pa);
                    return min({r0, r1, r2}) - half;
                };
                int cur = eval(false);
                me++; total_evals++;
                bk = max(bk, cur); best_k3 = max(best_k3, cur);
                if (cur > 0) {
                    fk++; fails_k3++;
                    int ca = eval(true);
                    ba = max(ba, ca); best_all = max(best_all, ca);
                    if (ca > 0) { fa++; fails_all++; }
                }
                for (int step = 0; step < 300; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (part(u) == part(v) && u > v) continue;
                    bool had = (D.out[u] >> v) & 1;
                    if (!had && oriented && ((D.out[v] >> u) & 1)) continue;
                    if (had) {
                        if (popcnt(D.in[v]) <= 1) continue;
                        if (sinkfree && popcnt(D.out[u]) <= 1) continue;
                        del_edge(u, v);
                    } else add_edge(u, v);
                    int nxt = eval(false);
                    me++; total_evals++;
                    bk = max(bk, nxt); best_k3 = max(best_k3, nxt);
                    if (nxt > 0) {
                        fk++; fails_k3++;
                        int ca = eval(true);
                        ba = max(ba, ca); best_all = max(best_all, ca);
                        if (ca > 0) {
                            fa++; fails_all++;
                            cout << "FOUND 3-ACYC CE! mode=" << mode << " n=" << n << " k3=" << nxt << " all=" << ca << "\n";
                            break;
                        }
                    }
                    if (nxt >= cur || (rng() % 100) < 12) cur = nxt;
                    else { if (had) add_edge(u, v); else del_edge(u, v); }
                }
            }
        }
        cout << "Mode " << mode << " (sf=" << sinkfree << ",ori=" << oriented
             << "): evals=" << me << " fails_k3=" << fk << " fails_all=" << fa
             << " best_k3=" << bk << "\n";
    }
    cout << "TOTAL: evals=" << total_evals << " fails_k3=" << fails_k3
         << " fails_all=" << fails_all << " best_k3=" << best_k3 << "\n";
    return 0;
}
