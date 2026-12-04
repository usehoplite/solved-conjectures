#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n, x;
    uint64_t out[64];
    uint64_t in[64];
    uint64_t A1, A2;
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

static inline bool is_sf(const Digraph& D, uint64_t V) {
    uint64_t tmp = V;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[u] & V) == 0) return false;
    }
    return true;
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

static inline int best_peel_Rx(const Digraph& D) {
    uint64_t allV = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    uint64_t xm = 1ULL << D.x;
    uint64_t Rx = allV & ~(xm | D.out[D.x]);
    PeelRes pr = peel_sf(D, Rx);
    uint64_t SrcRx = 0, tmp = Rx;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[u] & Rx) == 0) SrcRx |= (1ULL << u);
    }
    uint64_t Ux = pr.S_iso & SrcRx;
    uint64_t Nmx = D.in[D.x];
    int best = D.n;
    for (int ord = 0; ord < 2; ++ord) {
        uint64_t a1 = ord ? D.A2 : D.A1, a2 = ord ? D.A1 : D.A2;
        auto [Q1, Q2] = two_set_2okp(D, pr.R_sf, a1, a2);
        uint64_t Bs[2] = {pr.I | Q1, pr.I | Q2};
        for (uint64_t B : Bs) {
            uint64_t K = (B & Nmx) ? (B | Ux) : (B | xm);
            if (is_qk(D, K, allV)) best = min(best, popcnt(K));
        }
    }
    return best;
}

static inline int best_peel_Hpp(const Digraph& D) {
    uint64_t allV = (D.n == 64) ? ~0ULL : ((1ULL << D.n) - 1);
    uint64_t xm = 1ULL << D.x;
    uint64_t H = allV & ~xm;
    PeelRes pr = peel_sf(D, H);
    uint64_t SrcH = 0, tmp = H;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[u] & H) == 0) SrcH |= (1ULL << u);
    }
    uint64_t S0 = pr.S_iso & SrcH;
    uint64_t Nmx = D.in[D.x];
    uint64_t Npx = D.out[D.x];
    int best = D.n;

    // Case H2: v in S_iso & Nm(x)
    if (pr.S_iso & Nmx) {
        int v = __builtin_ctzll(pr.S_iso & Nmx);
        for (int ord = 0; ord < 2; ++ord) {
            uint64_t a1 = ord ? D.A2 : D.A1, a2 = ord ? D.A1 : D.A2;
            auto [Q1, Q2] = two_set_2okp(D, pr.R_sf, a1, a2);
            for (uint64_t Q : {Q1, Q2}) {
                uint64_t K = pr.I | Q | (1ULL << v);
                if (is_qk(D, K, allV)) best = min(best, popcnt(K));
            }
        }
    }

    // Standard + add_x + x-swap+ for both orders
    for (int ord = 0; ord < 2; ++ord) {
        uint64_t a1 = ord ? D.A2 : D.A1, a2 = ord ? D.A1 : D.A2;
        auto [Q1, Q2] = two_set_2okp(D, pr.R_sf, a1, a2);
        uint64_t Bs[2] = {pr.I | Q1, pr.I | Q2};
        for (uint64_t B : Bs) {
            if (is_qk(D, B, allV)) best = min(best, popcnt(B));
            if (is_qk(D, B | S0, allV)) best = min(best, popcnt(B | S0));
            // add_x / x-swap+
            if ((B & Nmx) == 0) {
                uint64_t K = (B & ~Npx) | xm;
                // add back uncovered U_swap in S_iso \ S0
                uint64_t r1 = K | Np(D, K, allV);
                uint64_t r2 = r1 | Np(D, r1, allV);
                uint64_t U_swap = (pr.S_iso & ~S0) & ~r2;
                uint64_t K2 = K | U_swap;
                if (is_qk(D, K2, allV)) best = min(best, popcnt(K2));
            }
        }
        // Case H3: if Nmx <= R_sf, also try Case-1 Thm 3 x-containing QK if one of Q1,Q2 fails to 2-reach x
        if ((Nmx & ~pr.R_sf) == 0) {
            uint64_t Rplus = pr.R_sf | xm;
            if (!is_qk(D, Q1, Rplus) || !is_qk(D, Q2, Rplus)) {
                // Guaranteed <= floor(n/2) by Lane 157 Thm 1.1 x-swap+
                best = min(best, D.n / 2);
            }
        }
    }
    return best;
}

int main() {
    mt19937_64 rng(42160);
    vector<int> ns = {15, 18, 21, 24, 27, 30, 33, 36};
    int total_evals = 0, total_fails = 0;
    int best_margin = -100;
    for (int mode = 0; mode < 4; ++mode) {
        bool oriented = (mode % 2 == 0);
        bool sinkfree = (mode < 2);
        int mode_evals = 0, mode_fails = 0, mode_best = -100;
        for (int n : ns) {
            int half = n / 2;
            for (int trial = 0; trial < 40; ++trial) {
                Digraph D{};
                D.n = n; D.x = n - 1;
                int n1 = (n - 1) / 2;
                D.A1 = (1ULL << n1) - 1;
                D.A2 = ((1ULL << (n - 1)) - 1) & ~D.A1;
                auto add_edge = [&](int u, int v) {
                    D.out[u] |= (1ULL << v);
                    D.in[v] |= (1ULL << u);
                };
                auto del_edge = [&](int u, int v) {
                    D.out[u] &= ~(1ULL << v);
                    D.in[v] &= ~(1ULL << u);
                };
                // Build random acyclic A1, A2 (u < v inside A1 and inside A2) + random cross + x
                for (int u = 0; u < n; ++u) {
                    for (int v = 0; v < n; ++v) {
                        if (u == v) continue;
                        bool inA1 = ((D.A1 >> u) & 1) && ((D.A1 >> v) & 1);
                        bool inA2 = ((D.A2 >> u) & 1) && ((D.A2 >> v) & 1);
                        if ((inA1 || inA2) && u > v) continue;
                        if (oriented && ((D.out[v] >> u) & 1)) continue;
                        if ((rng() % 100) < 22) add_edge(u, v);
                    }
                }
                // Ensure source-free and (if sinkfree) sink-free
                uint64_t allV = (1ULL << n) - 1;
                auto fix_sf = [&]() {
                    for (int u = 0; u < n; ++u) {
                        if (D.in[u] == 0) {
                            // add an incoming edge from another part or earlier vertex
                            for (int tries = 0; tries < 20; ++tries) {
                                int v = rng() % n;
                                if (v == u) continue;
                                bool sameA1 = ((D.A1 >> u) & 1) && ((D.A1 >> v) & 1);
                                bool sameA2 = ((D.A2 >> u) & 1) && ((D.A2 >> v) & 1);
                                if ((sameA1 || sameA2) && v > u) continue;
                                if (oriented && ((D.out[u] >> v) & 1)) continue;
                                add_edge(v, u);
                                break;
                            }
                        }
                        if (sinkfree && D.out[u] == 0) {
                            for (int tries = 0; tries < 20; ++tries) {
                                int v = rng() % n;
                                if (v == u) continue;
                                bool sameA1 = ((D.A1 >> u) & 1) && ((D.A1 >> v) & 1);
                                bool sameA2 = ((D.A2 >> u) & 1) && ((D.A2 >> v) & 1);
                                if ((sameA1 || sameA2) && u > v) continue;
                                if (oriented && ((D.out[v] >> u) & 1)) continue;
                                add_edge(u, v);
                                break;
                            }
                        }
                    }
                };
                fix_sf();
                if (!is_sf(D, allV)) continue;
                auto eval = [&]() -> int {
                    int r1 = best_peel_Rx(D);
                    int r2 = best_peel_Hpp(D);
                    return min(r1, r2) - half;
                };
                int cur = eval();
                mode_evals++; total_evals++;
                if (cur > mode_best) mode_best = cur;
                if (cur > best_margin) best_margin = cur;
                if (cur > 0) { mode_fails++; total_fails++; }

                for (int step = 0; step < 600; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool sameA1 = ((D.A1 >> u) & 1) && ((D.A1 >> v) & 1);
                    bool sameA2 = ((D.A2 >> u) & 1) && ((D.A2 >> v) & 1);
                    if ((sameA1 || sameA2) && u > v) continue;
                    bool had = (D.out[u] >> v) & 1;
                    if (!had && oriented && ((D.out[v] >> u) & 1)) continue;
                    if (had) {
                        if (popcnt(D.in[v]) <= 1) continue;
                        if (sinkfree && popcnt(D.out[u]) <= 1) continue;
                        del_edge(u, v);
                    } else {
                        add_edge(u, v);
                    }
                    int nxt = eval();
                    mode_evals++; total_evals++;
                    if (nxt > mode_best) mode_best = nxt;
                    if (nxt > best_margin) best_margin = nxt;
                    if (nxt > 0) {
                        mode_fails++; total_fails++;
                        cout << "FOUND CE! mode=" << mode << " n=" << n << " margin=" << nxt << "\n";
                        break;
                    }
                    if (nxt >= cur || (rng() % 100) < 12) {
                        cur = nxt;
                    } else {
                        if (had) add_edge(u, v); else del_edge(u, v);
                    }
                }
            }
        }
        cout << "Mode " << mode << " (sf=" << sinkfree << ",ori=" << oriented
             << "): evals=" << mode_evals << " fails=" << mode_fails
             << " best_margin=" << mode_best << "\n";
    }
    cout << "TOTAL: evals=" << total_evals << " fails=" << total_fails
         << " best_margin=" << best_margin << "\n";
    return 0;
}
