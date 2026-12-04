#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

// Evaluate V0/V1 relaxation, full Theorem 2.1+, and Clean-Dom on an oriented SF Delta^-<=6 digraph (n <= 64)
struct Eval {
    int thm21_def;      // sum of max(0, -margin_21plus)
    int v0v1_def;       // sum of max(0, (d^+ + 2 + is_v1) - |S_v|)
    int cleandom_fails; // count of v with N^+(v) <= N^+(S_iso(v))
    int min_21;
    int w1_cnt, w2_cnt, w1_v0_cnt, w2_src_hits;
};

Eval evaluate(int n, const vector<uint64_t>& out, const vector<uint64_t>& in) {
    uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    Eval res{0, 0, 0, 1000000, 0, 0, 0, 0};
    for (int v = 0; v < n; ++v) {
        int din = __builtin_popcountll(in[v]);
        if (din == 1) res.w1_cnt++;
        else if (din == 2) res.w2_cnt++;
    }

    for (int v = 0; v < n; ++v) {
        uint64_t Npv = out[v];
        int dpv = __builtin_popcountll(Npv);
        uint64_t rem = full & ~((1ULL << v) | Npv);

        // Sources of D - N^+[v]
        uint64_t Sv = 0;
        uint64_t tmp = rem;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if ((in[u] & rem) == 0) Sv |= (1ULL << u);
        }
        int sv_cnt = __builtin_popcountll(Sv);

        // Count W_>=2 sources
        uint64_t stmp = Sv;
        while (stmp) {
            int u = __builtin_ctzll(stmp);
            stmp &= stmp - 1;
            if (__builtin_popcountll(in[u]) >= 2) res.w2_src_hits++;
        }

        // Greedy peeling of non-isolated sources in J_rem
        uint64_t jrem = rem;
        uint64_t Q0 = 0, R0 = 0;
        while (true) {
            // Find a source s in jrem that has out-degree >= 1 in jrem
            int pick = -1;
            uint64_t t2 = jrem;
            while (t2) {
                int u = __builtin_ctzll(t2);
                t2 &= t2 - 1;
                if ((in[u] & jrem) == 0 && (out[u] & jrem) != 0) {
                    pick = u;
                    break;
                }
            }
            if (pick == -1) break;
            Q0 |= (1ULL << pick);
            uint64_t del = ((1ULL << pick) | out[pick]) & jrem;
            R0 |= del;
            jrem &= ~del;
        }

        // Remaining isolated vertices in jrem: split into S_iso (those in Sv) and I_cov (not in Sv)
        uint64_t Siso = 0, Icov = 0;
        uint64_t t2 = jrem;
        while (t2) {
            int u = __builtin_ctzll(t2);
            t2 &= t2 - 1;
            if ((in[u] & jrem) == 0) {
                if ((Sv >> u) & 1) Siso |= (1ULL << u);
                else Icov |= (1ULL << u);
            }
        }

        int is_v1 = (Q0 != 0) ? 1 : 0;
        if (is_v1 == 0 && __builtin_popcountll(in[v]) == 1) res.w1_v0_cnt++;

        int q0_cnt = __builtin_popcountll(Q0);
        int r0_cnt = __builtin_popcountll(R0);
        int siso_cnt = __builtin_popcountll(Siso);
        int icov_cnt = __builtin_popcountll(Icov);

        // Odd n (e = 0):
        // V0/V1 relaxation: |Sv| >= dpv + 2 + is_v1
        int v0v1_need = dpv + 2 + is_v1;
        if (sv_cnt < v0v1_need) res.v0v1_def += (v0v1_need - sv_cnt);

        // Theorem 2.1+: |Siso| >= dpv + 2 + (|R0| - 2|Q0|) + |Icov|
        int margin21 = siso_cnt - (dpv + 2 + (r0_cnt - 2 * q0_cnt) + icov_cnt);
        if (margin21 < 0) res.thm21_def += (-margin21);
        if (margin21 < res.min_21) res.min_21 = margin21;

        // Clean-Dom Exclusion: N^+(v) not <= N^+(Siso)
        uint64_t cov_siso = 0;
        uint64_t st = Siso;
        while (st) {
            int u = __builtin_ctzll(st);
            st &= st - 1;
            cov_siso |= out[u];
        }
        if ((Npv & ~cov_siso) == 0) res.cleandom_fails++;
    }
    return res;
}

int main() {
    mt19937_64 rng(20261204);
    for (int mode = 0; mode < 2; ++mode) {
        cout << (mode == 0 ? "=== Mode A: SA minimizing (v0v1_def + 3*cleandom_fails) on odd ori SF Delta^-<=6 ===\n"
                           : "=== Mode B: SA minimizing (thm21_def + 3*cleandom_fails) on odd ori SF Delta^-<=6 ===\n");
        for (int n : {15, 19, 21, 25, 29, 31}) {
            int best_score = 1e9;
            Eval best_ev{};
            vector<uint64_t> best_out;

            for (int restart = 0; restart < 8; ++restart) {
                vector<uint64_t> out(n, 0), in(n, 0);
                // Initialize with random oriented SF Delta^-<=6 (mix of d^-=1, 2, 6)
                for (int u = 0; u < n; ++u) {
                    int target_in = (u % 4 == 0) ? 5 : ((u % 4 == 1) ? 2 : 1);
                    int tries = 0;
                    while (__builtin_popcountll(in[u]) < target_in && tries++ < 40) {
                        int v = rng() % n;
                        if (v == u) continue;
                        if (((out[v] >> u) & 1) || ((out[u] >> v) & 1)) continue;
                        out[v] |= (1ULL << u);
                        in[u] |= (1ULL << v);
                    }
                }
                // Ensure sink-free & source-free
                for (int u = 0; u < n; ++u) {
                    if (out[u] == 0) {
                        for (int k = 0; k < n; ++k) {
                            int v = (u + 1 + k) % n;
                            if (!((out[v] >> u) & 1) && __builtin_popcountll(in[v]) < 6) {
                                out[u] |= (1ULL << v);
                                in[v] |= (1ULL << u);
                                break;
                            }
                        }
                    }
                }
                auto get_score = [&](const Eval& e) {
                    return (mode == 0 ? e.v0v1_def : e.thm21_def) + 3 * e.cleandom_fails;
                };
                Eval cur = evaluate(n, out, in);
                int cur_s = get_score(cur);

                double T = 3.0;
                for (int step = 0; step < 8000; ++step) {
                    T *= 0.9994;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    // Try toggle/flip arc between u and v while preserving oriented, SF (d^+, d^- >= 1), Delta^- <= 6
                    bool uv = (out[u] >> v) & 1;
                    bool vu = (out[v] >> u) & 1;
                    int move = rng() % 2; // 0: toggle, 1: flip
                    if (!uv && !vu) {
                        if (__builtin_popcountll(in[v]) >= 6) continue;
                        out[u] |= (1ULL << v); in[v] |= (1ULL << u);
                        Eval nxt = evaluate(n, out, in);
                        int nxt_s = get_score(nxt);
                        if (nxt_s <= cur_s || exp((cur_s - nxt_s) / T) > (rng() % 10000) / 10000.0) {
                            cur = nxt; cur_s = nxt_s;
                        } else {
                            out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u);
                        }
                    } else if (uv) {
                        if (move == 0) {
                            if (__builtin_popcountll(out[u]) <= 1 || __builtin_popcountll(in[v]) <= 1) continue;
                            out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u);
                            Eval nxt = evaluate(n, out, in);
                            int nxt_s = get_score(nxt);
                            if (nxt_s <= cur_s || exp((cur_s - nxt_s) / T) > (rng() % 10000) / 10000.0) {
                                cur = nxt; cur_s = nxt_s;
                            } else {
                                out[u] |= (1ULL << v); in[v] |= (1ULL << u);
                            }
                        } else {
                            if (__builtin_popcountll(out[u]) <= 1 || __builtin_popcountll(in[v]) <= 1 || __builtin_popcountll(in[u]) >= 6) continue;
                            out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u);
                            out[v] |= (1ULL << u); in[u] |= (1ULL << v);
                            Eval nxt = evaluate(n, out, in);
                            int nxt_s = get_score(nxt);
                            if (nxt_s <= cur_s || exp((cur_s - nxt_s) / T) > (rng() % 10000) / 10000.0) {
                                cur = nxt; cur_s = nxt_s;
                            } else {
                                out[v] &= ~(1ULL << u); in[u] &= ~(1ULL << v);
                                out[u] |= (1ULL << v); in[v] |= (1ULL << u);
                            }
                        }
                    }
                    if (cur_s < best_score) {
                        best_score = cur_s;
                        best_ev = cur;
                        best_out = out;
                    }
                }
            }
            cout << "  n=" << n << " best_score=" << best_score
                 << " (v0v1_def=" << best_ev.v0v1_def
                 << " thm21_def=" << best_ev.thm21_def
                 << " cdom_fails=" << best_ev.cleandom_fails
                 << " w1=" << best_ev.w1_cnt << " w2=" << best_ev.w2_cnt
                 << " w1_v0=" << best_ev.w1_v0_cnt << " w2_src=" << best_ev.w2_src_hits << ")\n";
            if (best_score == 0) {
                cout << "    FOUND ZERO-DEFICIT WITNESS! masks=[";
                for (int i = 0; i < n; ++i) cout << (i ? "," : "") << best_out[i];
                cout << "]\n";
            }
        }
    }
    return 0;
}
