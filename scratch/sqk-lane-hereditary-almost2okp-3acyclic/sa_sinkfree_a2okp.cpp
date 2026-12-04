#include <bits/stdc++.h>
using namespace std;

// Bitmask digraph up to 64 vertices
struct Digraph {
    int n;
    uint64_t out[64];
    uint64_t in[64];
    uint64_t A1, A2; // partition of H = V \ {x}, where x = n-1
    int x;
};

static inline int popcnt(uint64_t m) { return __builtin_popcountll(m); }

// Out-kernel of an acyclic subdigraph S (returns 0xFFFFFFFFFFFFFFFFULL if not acyclic)
static inline uint64_t ok_acyclic(const Digraph& D, uint64_t S) {
    uint64_t rem = S, K = 0;
    while (rem) {
        // find a source in rem
        uint64_t srcs = 0;
        uint64_t tmp = rem;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if ((D.in[u] & rem) == 0) {
                srcs |= (1ULL << u);
                break;
            }
        }
        if (!srcs) return ~0ULL;
        int u = __builtin_ctzll(srcs);
        K |= (1ULL << u);
        rem &= ~((1ULL << u) | (D.out[u] & rem));
    }
    return K;
}

static inline uint64_t Np_set(const Digraph& D, uint64_t S, uint64_t V) {
    uint64_t r = 0, tmp = S;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        r |= D.out[u];
    }
    return r & V;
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

// Two-Set Lemma 2.2a+ on 2-OKP subdigraph V with acyclic partition (A1, A2)
static inline pair<uint64_t, uint64_t> two_set_2okp(const Digraph& D, uint64_t V, uint64_t A1, uint64_t A2) {
    A1 &= V; A2 &= V;
    uint64_t X = A2 & ~Np_set(D, A1, V);
    uint64_t tA1 = A1 | X;
    uint64_t tA2 = A2 & ~X;
    uint64_t U = tA1 & ~Np_set(D, tA2, V);
    uint64_t KU = ok_acyclic(D, U);
    uint64_t Wp = tA2 & ~Np_set(D, KU, V);
    uint64_t KWp = ok_acyclic(D, Wp);
    uint64_t Q1 = KU | KWp;
    uint64_t B1 = tA1 & ~KU;
    uint64_t Y = tA2 & ~KWp;
    uint64_t Y0 = Y & ~Np_set(D, B1, V);
    uint64_t KY0 = ok_acyclic(D, Y0);
    uint64_t B1p = B1 & ~Np_set(D, KY0, V);
    uint64_t KB1p = ok_acyclic(D, B1p);
    uint64_t Q2 = KY0 | KB1p;
    return {Q1, Q2};
}

// Greedy active-source peeling of induced subdigraph V
struct PeelRes {
    uint64_t I, S_iso, R_sf;
};

static inline PeelRes peel_sf(const Digraph& D, uint64_t V) {
    uint64_t rem = V, I = 0, S_iso = 0;
    while (rem) {
        int act = -1, iso = -1;
        uint64_t tmp = rem;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if ((D.in[u] & rem) == 0) {
                if (D.out[u] & rem) { act = u; break; }
                else if (iso == -1) iso = u;
            }
        }
        if (act != -1) {
            I |= (1ULL << act);
            rem &= ~((1ULL << act) | (D.out[act] & rem));
        } else if (iso != -1) {
            S_iso |= (1ULL << iso);
            rem &= ~(1ULL << iso);
        } else {
            break;
        }
    }
    return {I, S_iso, rem};
}

// peel_Rx with both orders of (A1, A2)
int eval_peel_Rx(const Digraph& D) {
    uint64_t full = (1ULL << D.n) - 1;
    uint64_t xbit = 1ULL << D.x;
    uint64_t Rx = full & ~(xbit | D.out[D.x]);
    auto pr = peel_sf(D, Rx);
    int best = 999;
    for (int sw = 0; sw < 2; ++sw) {
        uint64_t a1 = sw ? D.A2 : D.A1;
        uint64_t a2 = sw ? D.A1 : D.A2;
        auto [Q1, Q2] = two_set_2okp(D, pr.R_sf, a1, a2);
        uint64_t Qs[2] = {Q1, Q2};
        for (int i = 0; i < 2; ++i) {
            uint64_t B = pr.I | Qs[i];
            if ((B & D.in[D.x]) == 0) {
                uint64_t K = B | xbit;
                if (is_qk(D, K, full)) best = min(best, popcnt(K));
            } else {
                // U = S_iso not 2-reached by B
                uint64_t r1 = B | Np_set(D, B, full);
                uint64_t r2 = r1 | Np_set(D, r1, full);
                uint64_t U = pr.S_iso & ~r2;
                uint64_t K = B | U;
                if (is_qk(D, K, full)) best = min(best, popcnt(K));
            }
        }
    }
    return best;
}

// Case-1 2-OKP+1v (on source-free R_sf u {x}) with x-swap
// Given source-free R_sf (2-OKP) and x with N^-(x) cap R_sf != empty:
// Two-set gives Q1, Q2 on R_sf; if Qi hits N^-(x) or N^+(Qi) hits N^-(x), Qi 2-reaches x.
// Else x not in N^+[Qi] and Qi not in N^-(x)? Wait: N^+[Q1] u N^+[Q2] = R_sf!
// So at least ONE of Q1, Q2 1-reaches N^-(x), hence 2-reaches x!
// Wait: what if Q1 2-reaches x and |Q1| > half? If Q2 does NOT hit N^-(x) and does NOT hit N^+(x), Q2 u {x} is QK!
// Even better: try Q1, Q2, and x-swap (Qi \ N^+(x)) u {x} if valid.
int eval_peel_Hplus(const Digraph& D) {
    uint64_t full = (1ULL << D.n) - 1;
    uint64_t xbit = 1ULL << D.x;
    uint64_t H = full & ~xbit;
    auto pr = peel_sf(D, H);
    uint64_t r1I = pr.I | Np_set(D, pr.I, H);
    uint64_t r2I = r1I | Np_set(D, r1I, H);
    uint64_t S0 = pr.S_iso & ~r2I;
    int best = 999;
    for (int sw = 0; sw < 2; ++sw) {
        uint64_t a1 = sw ? D.A2 : D.A1;
        uint64_t a2 = sw ? D.A1 : D.A2;
        auto [Q1, Q2] = two_set_2okp(D, pr.R_sf, a1, a2);
        uint64_t Qs[2] = {Q1, Q2};
        for (int i = 0; i < 2; ++i) {
            uint64_t B = pr.I | Qs[i];
            // Case H1 / H3 direct: B | S0
            uint64_t K = B | S0;
            if (is_qk(D, K, full)) best = min(best, popcnt(K));
            // Case H2: add one v in S_iso & N^-(x)
            uint64_t s_in = pr.S_iso & D.in[D.x];
            if (s_in) {
                int v = __builtin_ctzll(s_in);
                uint64_t K2 = K | (1ULL << v);
                if (is_qk(D, K2, full)) best = min(best, popcnt(K2));
            }
            // add_x: B | {x} if B misses N^-(x) and N^+(x)
            if ((B & (D.in[D.x] | D.out[D.x])) == 0) {
                uint64_t Kx = B | xbit;
                if (is_qk(D, Kx, full)) best = min(best, popcnt(Kx));
            }
            // x-swap: (B \ N^+(x)) | {x} if (B \ N^+(x)) misses N^-(x)
            uint64_t Bswap = B & ~D.out[D.x];
            if ((Bswap & D.in[D.x]) == 0) {
                uint64_t Kxs = Bswap | xbit;
                if (is_qk(D, Kxs, full)) best = min(best, popcnt(Kxs));
            }
        }
    }
    return best;
}

bool is_source_free_and_sink_free(const Digraph& D) {
    for (int u = 0; u < D.n; ++u) {
        if (D.in[u] == 0 || D.out[u] == 0) return false;
    }
    return true;
}

bool check_acyclic(const Digraph& D, uint64_t S) {
    return ok_acyclic(D, S) != ~0ULL;
}

// Generate random sink-free Almost-2-Acyclic digraph (A1, A2 acyclic with fixed topo orders)
Digraph gen_random(int n, int k1, bool allow_digons, mt19937_64& rng) {
    Digraph D;
    D.n = n;
    D.x = n - 1;
    memset(D.out, 0, sizeof(D.out));
    memset(D.in, 0, sizeof(D.in));
    D.A1 = ((1ULL << k1) - 1);
    D.A2 = ((1ULL << (n - 1)) - 1) & ~D.A1;

    auto add_arc = [&](int u, int v) {
        if (u == v) return;
        if (!allow_digons && ((D.out[v] >> u) & 1)) return;
        D.out[u] |= (1ULL << v);
        D.in[v] |= (1ULL << u);
    };

    // Random arcs respecting topo order inside A1 (0..k1-1) and A2 (k1..n-2)
    double p_in = 0.25, p_cross = 0.20, p_x = 0.25;
    for (int i = 0; i < k1; ++i)
        for (int j = i + 1; j < k1; ++j)
            if ((rng() % 100) < (uint64_t)(p_in * 100)) add_arc(i, j);
    for (int i = k1; i < n - 1; ++i)
        for (int j = i + 1; j < n - 1; ++j)
            if ((rng() % 100) < (uint64_t)(p_in * 100)) add_arc(i, j);
    for (int i = 0; i < k1; ++i)
        for (int j = k1; j < n - 1; ++j) {
            if ((rng() % 100) < (uint64_t)(p_cross * 100)) add_arc(i, j);
            if ((rng() % 100) < (uint64_t)(p_cross * 100)) add_arc(j, i);
        }
    for (int i = 0; i < n - 1; ++i) {
        if ((rng() % 100) < (uint64_t)(p_x * 100)) add_arc(D.x, i);
        if ((rng() % 100) < (uint64_t)(p_x * 100)) add_arc(i, D.x);
    }
    // Repair source-free and sink-free
    for (int u = 0; u < n; ++u) {
        if (D.in[u] == 0) {
            // pick a valid predecessor
            vector<int> cand;
            for (int v = 0; v < n; ++v) {
                if (v == u) continue;
                if (!allow_digons && ((D.out[u] >> v) & 1)) continue;
                if (u < k1 && v < k1 && v > u) continue;
                if (u >= k1 && u < n - 1 && v >= k1 && v < n - 1 && v > u) continue;
                cand.push_back(v);
            }
            if (!cand.empty()) add_arc(cand[rng() % cand.size()], u);
        }
        if (D.out[u] == 0) {
            vector<int> cand;
            for (int v = 0; v < n; ++v) {
                if (v == u) continue;
                if (!allow_digons && ((D.out[v] >> u) & 1)) continue;
                if (u < k1 && v < k1 && u > v) continue;
                if (u >= k1 && u < n - 1 && v >= k1 && v < n - 1 && u > v) continue;
                cand.push_back(v);
            }
            if (!cand.empty()) add_arc(u, cand[rng() % cand.size()]);
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(20261204157ULL);
    for (int mode = 0; mode < 2; ++mode) {
        bool allow_digons = (mode == 1);
        int best_margin = -999;
        int ce_found = 0;
        long long total_evals = 0;
        for (int n : {11, 13, 15, 17, 19, 21, 25, 31}) {
            int half = n / 2;
            for (int trial = 0; trial < 40; ++trial) {
                int k1 = (n - 1) / 2;
                Digraph D = gen_random(n, k1, allow_digons, rng);
                if (!is_source_free_and_sink_free(D)) continue;
                int rx = eval_peel_Rx(D);
                int hp = eval_peel_Hplus(D);
                int cur = min(rx, hp) - half;
                total_evals++;
                // SA to maximize min(rx, hp) - half
                for (int step = 0; step < 1500; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    // respect topo order inside A1 and A2
                    if (u < k1 && v < k1 && u > v) continue;
                    if (u >= k1 && u < n - 1 && v >= k1 && v < n - 1 && u > v) continue;
                    bool had = (D.out[u] >> v) & 1;
                    if (!had && !allow_digons && ((D.out[v] >> u) & 1)) continue;
                    // toggle arc (u, v)
                    if (had) {
                        D.out[u] &= ~(1ULL << v);
                        D.in[v] &= ~(1ULL << u);
                        if (D.out[u] == 0 || D.in[v] == 0) {
                            D.out[u] |= (1ULL << v);
                            D.in[v] |= (1ULL << u);
                            continue;
                        }
                    } else {
                        D.out[u] |= (1ULL << v);
                        D.in[v] |= (1ULL << u);
                    }
                    int nrx = eval_peel_Rx(D);
                    int nhp = eval_peel_Hplus(D);
                    int nxt = min(nrx, nhp) - half;
                    total_evals++;
                    // secondary tie-breaker: rx + hp
                    int cur_s = cur * 100 + rx + hp;
                    int nxt_s = nxt * 100 + nrx + nhp;
                    double temp = 1.5 * (1.0 - (double)step / 1500.0) + 0.05;
                    if (nxt_s >= cur_s || (double)(rng() % 10000) / 10000.0 < exp((nxt_s - cur_s) / (temp * 30.0))) {
                        rx = nrx; hp = nhp; cur = nxt;
                        if (cur > best_margin) best_margin = cur;
                        if (cur > 0) {
                            ce_found++;
                            cout << "SINK-FREE CE! mode=" << (allow_digons ? "digons" : "oriented")
                                 << " n=" << n << " half=" << half << " rx=" << rx << " hp=" << hp << "\n";
                            // print edges
                            for (int i = 0; i < n; ++i) {
                                cout << i << ":";
                                for (int j = 0; j < n; ++j) if ((D.out[i] >> j) & 1) cout << " " << j;
                                cout << " | ";
                            }
                            cout << "\n";
                            break;
                        }
                    } else {
                        // revert
                        if (had) {
                            D.out[u] |= (1ULL << v);
                            D.in[v] |= (1ULL << u);
                        } else {
                            D.out[u] &= ~(1ULL << v);
                            D.in[v] &= ~(1ULL << u);
                        }
                    }
                }
                if (ce_found >= 3) break;
            }
            if (ce_found >= 3) break;
        }
        cout << "Mode=" << (allow_digons ? "digons" : "oriented")
             << " total_evals=" << total_evals << " best_margin=" << best_margin
             << " ce_found=" << ce_found << "\n";
    }
    return 0;
}
