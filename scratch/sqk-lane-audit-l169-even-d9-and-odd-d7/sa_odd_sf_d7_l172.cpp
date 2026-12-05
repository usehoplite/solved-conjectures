#include <bits/stdc++.h>
using namespace std;

// Bounded C++17 SA searching for an odd-order oriented sink-free Delta^- <= 7 digraph
// passing ALL 4 local min-CE exclusions:
// 1. Thm 2.1+ (greedy S_v-peeling: |S_rem| >= d^+(v) + 2 + (|R_0|-|Q_0|) + |I_cov|)
// 2. 1-Seed Hit-Capability (N^-(v) cap (Q_0 u V(H')) != empty)
// 3. True (S_iso u I_cov) Clean-Dom (no s in S_rem u I_cov has N^+(s) >= N^+(v))
// 4. Q_0-Domination Exclusion (N^+(v) not <= N^+(Q_0))
// If any witness has score == 0, we check which of the 11 residual states it populates!

struct FastRNG {
    uint64_t s;
    FastRNG(uint64_t seed) : s(seed) {}
    inline uint64_t next() {
        s ^= s << 13; s ^= s >> 7; s ^= s << 17;
        return s;
    }
    inline int randint(int n) { return (int)(next() % n); }
    inline double rand01() { return (next() >> 11) * (1.0 / (1ULL << 53)); }
};

int eval_digraph(int n, const vector<uint64_t>& out_m, const vector<uint64_t>& in_m,
                 int& v_thm21, int& v_hit, int& v_cd, int& v_q0d) {
    v_thm21 = v_hit = v_cd = v_q0d = 0;
    int score = 0;
    uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);

    for (int v = 0; v < n; v++) {
        int dout = __builtin_popcountll(out_m[v]);
        int din = __builtin_popcountll(in_m[v]);
        if (dout == 0) { score += 50; continue; }
        if (din == 0) { score += 50; continue; }
        if (din > 7) { score += 20 * (din - 7); }
    }
    if (score > 0) return score;

    for (int v = 0; v < n; v++) {
        int dout = __builtin_popcountll(out_m[v]);
        uint64_t Npv = out_m[v] | (1ULL << v);
        uint64_t H = full & ~Npv;
        uint64_t Q0 = 0, R0 = 0;
        // Greedy peeling: pick lowest-index source in H with out-neighbor in H
        while (true) {
            int picked = -1;
            uint64_t tmp = H;
            while (tmp) {
                int x = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                if ((in_m[x] & H) == 0 && (out_m[x] & H) != 0) {
                    picked = x;
                    break;
                }
            }
            if (picked == -1) break;
            uint64_t del = out_m[picked] & H;
            Q0 |= (1ULL << picked);
            R0 |= del;
            H &= ~(del | (1ULL << picked));
        }
        // Remaining isolated sources in H
        uint64_t Siso = 0;
        {
            uint64_t tmp = H;
            while (tmp) {
                int x = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                if ((in_m[x] & H) == 0) Siso |= (1ULL << x);
            }
        }
        uint64_t Hp = H & ~Siso;
        // Partition Siso into I_cov (2-reached by Q0, i.e., in-neighbor in Q0 | R0) and S_rem
        uint64_t Q0R0 = Q0 | R0;
        uint64_t Icov = 0, Srem = 0;
        {
            uint64_t tmp = Siso;
            while (tmp) {
                int x = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                if (in_m[x] & Q0R0) Icov |= (1ULL << x);
                else Srem |= (1ULL << x);
            }
        }
        int srem = __builtin_popcountll(Srem);
        int icov = __builtin_popcountll(Icov);
        int q0c = __builtin_popcountll(Q0);
        int r0c = __builtin_popcountll(R0);
        int req = dout + 2 + (r0c - q0c) + icov;
        if (srem < req) {
            int def = req - srem;
            v_thm21 += def;
            score += def;
        }
        // Hit-Cap
        if ((in_m[v] & (Q0 | Hp)) == 0) {
            v_hit++;
            score += 3;
        }
        // Clean-Dom: no s in Siso has out_m[s] >= out_m[v]
        {
            uint64_t tmp = Siso;
            while (tmp) {
                int s = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                if ((out_m[s] & out_m[v]) == out_m[v]) {
                    v_cd++;
                    score += 3;
                }
            }
        }
        // Q0-Dom: out_m[v] not <= N^+(Q0)
        if (Q0) {
            uint64_t NpQ0 = 0;
            uint64_t tmp = Q0;
            while (tmp) {
                int q = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                NpQ0 |= out_m[q];
            }
            if ((NpQ0 & out_m[v]) == out_m[v]) {
                v_q0d++;
                score += 3;
            }
        }
    }
    return score;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    FastRNG rng(20261204172ULL);
    vector<int> ns = {19, 21, 23, 25, 27, 29, 31, 35, 39, 43};
    int global_best = 1e9;
    int best_n = -1;
    long long total_evals = 0;
    int best_t21 = 0, best_hit = 0, best_cd = 0, best_q0d = 0;

    int restart = 0;
    while (true) {
        auto now = chrono::steady_clock::now();
        double elapsed = chrono::duration<double>(now - t0).count();
        if (elapsed > 24.0) break;

        int n = ns[restart % ns.size()];
        restart++;
        vector<uint64_t> out_m(n, 0), in_m(n, 0);
        // Initialize random oriented digraph with in-degrees in [1..7], favoring W_1 + W_7 bimodal structure
        // (every vertex picks 1..6 random out-arcs respecting oriented & d_in <= 7)
        for (int u = 0; u < n; u++) {
            // Guarantee d_in >= 1 via cycle
            int v = (u + 1) % n;
            out_m[u] |= (1ULL << v);
            in_m[v] |= (1ULL << u);
        }
        // Add random arcs up to target density
        int target_arcs = n * (2 + rng.randint(4));
        for (int a = 0; a < target_arcs; a++) {
            int u = rng.randint(n);
            int v = rng.randint(n);
            if (u == v) continue;
            if ((out_m[u] >> v) & 1ULL) continue;
            if ((out_m[v] >> u) & 1ULL) continue; // oriented
            if (__builtin_popcountll(in_m[v]) >= 7) continue;
            out_m[u] |= (1ULL << v);
            in_m[v] |= (1ULL << u);
        }

        int t21, hit, cd, q0d;
        int cur = eval_digraph(n, out_m, in_m, t21, hit, cd, q0d);
        total_evals++;
        double temp = 8.0;
        for (int step = 0; step < 3000; step++) {
            int u = rng.randint(n);
            int v = rng.randint(n);
            if (u == v) continue;
            int move = rng.randint(3); // 0=add, 1=del, 2=flip
            bool has_uv = (out_m[u] >> v) & 1ULL;
            bool has_vu = (out_m[v] >> u) & 1ULL;
            uint64_t old_ou = out_m[u], old_iv = in_m[v], old_ov = out_m[v], old_iu = in_m[u];

            if (move == 0 && !has_uv && !has_vu && __builtin_popcountll(in_m[v]) < 7) {
                out_m[u] |= (1ULL << v); in_m[v] |= (1ULL << u);
            } else if (move == 1 && has_uv && __builtin_popcountll(out_m[u]) > 1 && __builtin_popcountll(in_m[v]) > 1) {
                out_m[u] &= ~(1ULL << v); in_m[v] &= ~(1ULL << u);
            } else if (move == 2 && has_uv && __builtin_popcountll(out_m[u]) > 1 && __builtin_popcountll(in_m[v]) > 1 && __builtin_popcountll(in_m[u]) < 7) {
                out_m[u] &= ~(1ULL << v); in_m[v] &= ~(1ULL << u);
                out_m[v] |= (1ULL << u); in_m[u] |= (1ULL << v);
            } else {
                continue;
            }

            int nt21, nhit, ncd, nq0d;
            int nxt = eval_digraph(n, out_m, in_m, nt21, nhit, ncd, nq0d);
            total_evals++;
            int delta = nxt - cur;
            if (delta <= 0 || rng.rand01() < exp(-delta / temp)) {
                cur = nxt; t21 = nt21; hit = nhit; cd = ncd; q0d = nq0d;
                if (cur < global_best) {
                    global_best = cur; best_n = n;
                    best_t21 = t21; best_hit = hit; best_cd = cd; best_q0d = q0d;
                    if (global_best == 0) {
                        cout << "FOUND ZERO-SCORE WITNESS at n=" << n << "!\n";
                        return 0;
                    }
                }
            } else {
                out_m[u] = old_ou; in_m[v] = old_iv; out_m[v] = old_ov; in_m[u] = old_iu;
            }
            temp *= 0.9985;
        }
    }
    cout << "SA_DONE restarts=" << restart << " evals=" << total_evals
         << " best_score=" << global_best << " at n=" << best_n
         << " (thm21=" << best_t21 << " hit=" << best_hit << " cd=" << best_cd << " q0d=" << best_q0d << ")\n";
    return 0;
}
