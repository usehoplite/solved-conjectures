#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint64_t out[64];
    uint64_t in[64];
    uint64_t A[3];
};

static inline int popcnt(uint64_t m) { return __builtin_popcountll(m); }

static inline uint64_t ok_acyclic(const Digraph& D, uint64_t S) {
    uint64_t rem = S, K = 0;
    while (rem) {
        int pick = -1;
        uint64_t tmp = rem;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if ((D.in[u] & rem) == 0) { pick = u; break; }
        }
        if (pick == -1) return ~0ULL;
        K |= (1ULL << pick);
        rem &= ~((1ULL << pick) | (D.out[pick] & rem));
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

// 2-Redundant K3-Pruned Iterative K3-Peeling (exact valid QK check)
int eval_pruned_k3(const Digraph& D, int c3) {
    uint64_t full = (1ULL << D.n) - 1;
    uint64_t A1 = D.A[(c3 + 1) % 3], A2 = D.A[(c3 + 2) % 3], A3 = D.A[c3];
    uint64_t K3 = ok_acyclic(D, A3);
    if (K3 == ~0ULL) return 999;
    // Prune 2-redundant vertices from K3: v in K3 such that N^+(v) <= N^+[K3\{v}] and v is 2-reached by K3\{v}
    uint64_t K3p = K3;
    bool changed = true;
    while (changed) {
        changed = false;
        uint64_t tmp = K3p;
        while (tmp) {
            int v = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            uint64_t Ksub = K3p & ~(1ULL << v);
            uint64_t r1 = Ksub | Np_set(D, Ksub, full);
            if ((D.out[v] & ~r1) == 0) {
                uint64_t r2 = r1 | Np_set(D, r1, full);
                if ((r2 >> v) & 1) {
                    K3p = Ksub;
                    changed = true;
                    break;
                }
            }
        }
    }
    uint64_t R = full & ~(K3 | Np_set(D, K3, full));
    int best = 999;
    for (int sw = 0; sw < 2; ++sw) {
        auto [Q1, Q2] = two_set_2okp(D, R, sw ? A2 : A1, sw ? A1 : A2);
        uint64_t Qs[2] = {Q1, Q2};
        for (int i = 0; i < 2; ++i) {
            for (uint64_t Kinit : {K3, K3p}) {
                uint64_t K = Kinit, Qcur = Qs[i];
                for (int it = 0; it <= D.n; ++it) {
                    uint64_t bad = K & Np_set(D, Qcur, full);
                    if (bad) {
                        K &= ~bad;
                    } else {
                        uint64_t Qt = K | Qcur;
                        uint64_t r1 = Qt | Np_set(D, Qt, full);
                        uint64_t r2 = r1 | Np_set(D, r1, full);
                        uint64_t unc = full & ~r2;
                        if (!unc) break;
                        uint64_t add = ok_acyclic(D, unc);
                        if (add == ~0ULL) break;
                        // Only add vertices independent of Qt
                        uint64_t conf = Np_set(D, Qt, full);
                        add &= ~conf;
                        if (!add) break;
                        Qcur |= add;
                    }
                }
                uint64_t Qt = K | Qcur;
                if (is_qk(D, Qt, full)) best = min(best, popcnt(Qt));
            }
        }
    }
    return best;
}

int eval_3perm_pruned(const Digraph& D) {
    int b = 999;
    for (int c = 0; c < 3; ++c) b = min(b, eval_pruned_k3(D, c));
    return b;
}

Digraph gen_3acyc(int n, bool allow_digons, bool allow_sinks, mt19937_64& rng) {
    Digraph D;
    D.n = n;
    memset(D.out, 0, sizeof(D.out));
    memset(D.in, 0, sizeof(D.in));
    int s0 = n / 3, s1 = (2 * n) / 3;
    D.A[0] = ((1ULL << s0) - 1);
    D.A[1] = ((1ULL << s1) - 1) & ~D.A[0];
    D.A[2] = ((1ULL << n) - 1) & ~(D.A[0] | D.A[1]);
    auto col = [&](int u) { return u < s0 ? 0 : (u < s1 ? 1 : 2); };
    auto add_arc = [&](int u, int v) {
        if (u == v) return;
        if (!allow_digons && ((D.out[v] >> u) & 1)) return;
        if (col(u) == col(v) && u > v) return;
        D.out[u] |= (1ULL << v);
        D.in[v] |= (1ULL << u);
    };
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            if (u == v) continue;
            if (col(u) == col(v)) {
                if (u < v && (rng() % 100) < 20) add_arc(u, v);
            } else {
                if ((rng() % 100) < 18) add_arc(u, v);
            }
        }
    }
    for (int u = 0; u < n; ++u) {
        if (D.in[u] == 0) {
            vector<int> cand;
            for (int v = 0; v < n; ++v) {
                if (v == u) continue;
                if (!allow_digons && ((D.out[u] >> v) & 1)) continue;
                if (col(u) == col(v) && v > u) continue;
                cand.push_back(v);
            }
            if (!cand.empty()) add_arc(cand[rng() % cand.size()], u);
        }
        if (!allow_sinks && D.out[u] == 0) {
            vector<int> cand;
            for (int v = 0; v < n; ++v) {
                if (v == u) continue;
                if (!allow_digons && ((D.out[v] >> u) & 1)) continue;
                if (col(u) == col(v) && u > v) continue;
                cand.push_back(v);
            }
            if (!cand.empty()) add_arc(u, cand[rng() % cand.size()]);
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(202612041573ULL);
    for (int mode = 0; mode < 2; ++mode) {
        bool allow_digons = (mode == 1);
        int best_margin = -999, ce = 0;
        long long evals = 0;
        for (int n : {15, 18, 21, 24, 27, 30}) {
            int half = n / 2;
            int s0 = n / 3, s1 = (2 * n) / 3;
            auto col = [&](int u) { return u < s0 ? 0 : (u < s1 ? 1 : 2); };
            for (int tr = 0; tr < 30; ++tr) {
                Digraph D = gen_3acyc(n, allow_digons, true, rng);
                bool ok = true;
                for (int u = 0; u < n; ++u) if (D.in[u] == 0) ok = false;
                if (!ok) continue;
                int val = eval_3perm_pruned(D);
                int cur = val - half;
                evals++;
                if (cur > best_margin) best_margin = cur;
                for (int step = 0; step < 800; ++step) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (col(u) == col(v) && u > v) continue;
                    bool had = (D.out[u] >> v) & 1;
                    if (!had && !allow_digons && ((D.out[v] >> u) & 1)) continue;
                    if (had) {
                        D.out[u] &= ~(1ULL << v);
                        D.in[v] &= ~(1ULL << u);
                        if (D.in[v] == 0) {
                            D.out[u] |= (1ULL << v);
                            D.in[v] |= (1ULL << u);
                            continue;
                        }
                    } else {
                        D.out[u] |= (1ULL << v);
                        D.in[v] |= (1ULL << u);
                    }
                    int nval = eval_3perm_pruned(D);
                    int nxt = nval - half;
                    evals++;
                    double temp = 1.2 * (1.0 - (double)step / 800.0) + 0.05;
                    if (nxt >= cur || (double)(rng() % 10000) / 10000.0 < exp((nxt - cur) / temp)) {
                        cur = nxt; val = nval;
                        if (cur > best_margin) best_margin = cur;
                        if (cur > 0) { ce++; break; }
                    } else {
                        if (had) { D.out[u] |= (1ULL << v); D.in[v] |= (1ULL << u); }
                        else { D.out[u] &= ~(1ULL << v); D.in[v] &= ~(1ULL << u); }
                    }
                }
            }
        }
        cout << "3-Acyclic Pruned-K3 SA mode=" << (allow_digons ? "digons+sinks" : "oriented+sinks")
             << " evals=" << evals << " best_margin=" << best_margin << " ce=" << ce << "\n";
    }
    return 0;
}
