#include <bits/stdc++.h>
using namespace std;

// Fast evaluation of oriented SF Delta^- <= 6 digraphs on n <= 64
struct Digraph {
    int n;
    uint64_t out[64], in[64];
    int dout[64], din[64];
};

// Check Theorem 2.1+ and (S_iso u I_cov) Clean-Dom for all vertices
// Also check pure V0/V1 deficit
struct EvalRes {
    int min_thm21;      // min_v (|S_iso| - (d^+(v) + 2 + (|R0|-2|Q0|) + |I_cov| + e))
    int sum_thm21_neg;  // sum of negative parts
    int min_v0v1;       // min_v (|S_v| - (d^+(v) + 2 + is_v1 + e))
    int sum_v0v1_neg;
    int clean_dom_fails; // count of vertices with s in S_iso u I_cov dominating N^+(v)
};

EvalRes evaluate(const Digraph &D) {
    int n = D.n;
    int e = (n % 2 == 0) ? 1 : 0;
    uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    EvalRes res{1000, 0, 1000, 0, 0};

    for (int v = 0; v < n; v++) {
        uint64_t nvp = (1ULL << v) | D.out[v];
        uint64_t U = full ^ nvp;
        // S_v = sources of D[U]
        uint64_t Sv = 0;
        uint64_t m = U;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            if ((D.in[u] & U) == 0) Sv |= (1ULL << u);
        }
        bool is_v1 = false;
        m = Sv;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            if ((D.out[u] & U) != 0) { is_v1 = true; break; }
        }
        int v0v1_margin = __builtin_popcountll(Sv) - (D.dout[v] + 2 + (is_v1 ? 1 : 0) + e);
        res.min_v0v1 = min(res.min_v0v1, v0v1_margin);
        if (v0v1_margin < 0) res.sum_v0v1_neg += -v0v1_margin;

        // Greedy Q0 peeling (pick min out-degree in U to try to minimize |R0|-2|Q0|,
        // or standard first-source — note Thm 2.1+ holds for EVERY greedy peeling!)
        uint64_t Q0 = 0, R0 = 0;
        uint64_t curU = U;
        while (true) {
            int best = -1, best_deg = 100;
            uint64_t cm = curU;
            while (cm) {
                int u = __builtin_ctzll(cm);
                cm &= cm - 1;
                if ((D.in[u] & curU) == 0) {
                    int dg = __builtin_popcountll(D.out[u] & curU);
                    if (dg > 0 && dg < best_deg) {
                        best_deg = dg;
                        best = u;
                    }
                }
            }
            if (best == -1) break;
            Q0 |= (1ULL << best);
            uint64_t rem = (1ULL << best) | (D.out[best] & curU);
            R0 |= rem;
            curU ^= rem;
        }
        uint64_t S_iso = 0, I_cov = 0;
        uint64_t r0_nq0 = R0 ^ Q0;
        uint64_t cm = curU;
        while (cm) {
            int u = __builtin_ctzll(cm);
            cm &= cm - 1;
            if ((D.in[u] & curU) == 0) {
                if ((D.in[u] & r0_nq0) != 0) I_cov |= (1ULL << u);
                else S_iso |= (1ULL << u);
            }
        }
        int rhs = D.dout[v] + 2 + (__builtin_popcountll(R0) - 2 * __builtin_popcountll(Q0))
                  + __builtin_popcountll(I_cov) + e;
        int margin = __builtin_popcountll(S_iso) - rhs;
        res.min_thm21 = min(res.min_thm21, margin);
        if (margin < 0) res.sum_thm21_neg += -margin;

        // Clean-Dom check on S_iso u I_cov
        uint64_t cand = S_iso | I_cov;
        bool cd_fail = false;
        while (cand) {
            int s = __builtin_ctzll(cand);
            cand &= cand - 1;
            if ((D.out[v] & D.out[s]) == D.out[v]) { cd_fail = true; break; }
        }
        if (cd_fail) res.clean_dom_fails++;
    }
    return res;
}

// Check if oriented, sink-free, source-free, Delta^- <= 6
bool is_valid(const Digraph &D) {
    for (int u = 0; u < D.n; u++) {
        if (D.din[u] < 1 || D.din[u] > 6 || D.dout[u] < 1) return false;
        if (D.out[u] & (1ULL << u)) return false;
        if (D.out[u] & D.in[u]) return false;
    }
    return true;
}

int main() {
    mt19937_64 rng(12345);
    // Test 1: Check C_{5, mu=1} and test SA starting from C_{5, mu=1} & random odd graphs
    // Mode 1: Optimize pure V0/V1 + (S_iso u I_cov) Clean-Dom
    // Mode 2: Optimize Full Thm 2.1+
    vector<int> ns = {15, 19, 21, 25, 29, 31};
    for (int mode = 0; mode < 2; mode++) {
        cout << (mode == 0 ? "=== MODE 0: Pure V0/V1 + Clean-Dom ===" : "=== MODE 1: Full Thm 2.1+ ===") << "\n";
        for (int n : ns) {
            int best_score = 1e9;
            EvalRes best_ev{};
            for (int restart = 0; restart < 20; restart++) {
                Digraph D{};
                D.n = n;
                // Initialize hub+leaf structure (k hubs with d_in=6, rest leaves with d_in=1)
                int k = max(3, n / 5);
                if (restart % 2 == 0) {
                    // Random valid oriented SF Delta^- <= 6
                    for (int u = 0; u < n; u++) {
                        int v = (u + 1) % n;
                        D.out[u] |= (1ULL << v);
                        D.in[v] |= (1ULL << u);
                        D.dout[u]++; D.din[v]++;
                    }
                    for (int t = 0; t < 2 * n; t++) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v || ((D.out[u] | D.in[u]) & (1ULL << v)) || D.din[v] >= 6) continue;
                        D.out[u] |= (1ULL << v); D.in[v] |= (1ULL << u);
                        D.dout[u]++; D.din[v]++;
                    }
                } else {
                    // Hub-leaf seed
                    for (int i = 0; i < k; i++) {
                        int u = i, v1 = (i + 1) % k, v2 = (i + 2) % k;
                        if (v1 != u && !((D.out[u] | D.in[u]) & (1ULL << v1)) && D.din[v1] < 6) {
                            D.out[u] |= (1ULL << v1); D.in[v1] |= (1ULL << u); D.dout[u]++; D.din[v1]++;
                        }
                        if (v2 != u && !((D.out[u] | D.in[u]) & (1ULL << v2)) && D.din[v2] < 6) {
                            D.out[u] |= (1ULL << v2); D.in[v2] |= (1ULL << u); D.dout[u]++; D.din[v2]++;
                        }
                    }
                    for (int v = k; v < n; v++) {
                        int h = (v - k) % k;
                        int tgt = (h + 3) % k;
                        if (D.din[tgt] >= 6) {
                            for (int j = 0; j < k; j++) if (j != h && D.din[j] < 6) { tgt = j; break; }
                        }
                        D.out[h] |= (1ULL << v); D.in[v] |= (1ULL << h); D.dout[h]++; D.din[v]++;
                        if (tgt != h && D.din[tgt] < 6) {
                            D.out[v] |= (1ULL << tgt); D.in[tgt] |= (1ULL << v); D.dout[v]++; D.din[tgt]++;
                        } else {
                            int tgt2 = (v + 1 < n) ? v + 1 : k;
                            if (tgt2 != v && !((D.out[v]|D.in[v]) & (1ULL<<tgt2)) && D.din[tgt2] < 6) {
                                D.out[v] |= (1ULL << tgt2); D.in[tgt2] |= (1ULL << v); D.dout[v]++; D.din[tgt2]++;
                            }
                        }
                    }
                    // Fix any sinks/sources
                    for (int u = 0; u < n; u++) {
                        if (D.dout[u] == 0) {
                            for (int v = 0; v < n; v++) if (v != u && !((D.out[u]|D.in[u])&(1ULL<<v)) && D.din[v] < 6) {
                                D.out[u] |= (1ULL<<v); D.in[v] |= (1ULL<<u); D.dout[u]++; D.din[v]++; break;
                            }
                        }
                        if (D.din[u] == 0) {
                            for (int v = 0; v < n; v++) if (v != u && !((D.out[v]|D.in[v])&(1ULL<<u))) {
                                D.out[v] |= (1ULL<<u); D.in[u] |= (1ULL<<v); D.dout[v]++; D.din[u]++; break;
                            }
                        }
                    }
                }
                if (!is_valid(D)) continue;
                auto ev = evaluate(D);
                int cur = (mode == 0) ? (ev.sum_v0v1_neg * 10 + ev.clean_dom_fails) : ev.sum_thm21_neg;
                double T = 3.0;
                for (int step = 0; step < 6000; step++) {
                    if (step % 300 == 0) T *= 0.85;
                    int op = rng() % 3;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool has_uv = (D.out[u] >> v) & 1;
                    bool has_vu = (D.out[v] >> u) & 1;
                    Digraph D2 = D;
                    if (op == 0 && !has_uv && !has_vu && D.din[v] < 6) {
                        D2.out[u] |= (1ULL << v); D2.in[v] |= (1ULL << u);
                        D2.dout[u]++; D2.din[v]++;
                    } else if (op == 1 && has_uv && D.dout[u] > 1 && D.din[v] > 1) {
                        D2.out[u] ^= (1ULL << v); D2.in[v] ^= (1ULL << u);
                        D2.dout[u]--; D2.din[v]--;
                    } else if (op == 2 && has_uv && D.dout[u] > 1 && D.din[v] > 1 && D.din[u] < 6) {
                        D2.out[u] ^= (1ULL << v); D2.in[v] ^= (1ULL << u);
                        D2.dout[u]--; D2.din[v]--;
                        D2.out[v] |= (1ULL << u); D2.in[u] |= (1ULL << v);
                        D2.dout[v]++; D2.din[u]++;
                    } else continue;

                    auto ev2 = evaluate(D2);
                    int nxt = (mode == 0) ? (ev2.sum_v0v1_neg * 10 + ev2.clean_dom_fails) : ev2.sum_thm21_neg;
                    if (nxt <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / T)) {
                        D = D2; cur = nxt; ev = ev2;
                        if (cur < best_score) { best_score = cur; best_ev = ev; }
                    }
                }
            }
            cout << "  n=" << n << ": best_score=" << best_score
                 << " (v0v1_neg=" << best_ev.sum_v0v1_neg
                 << ", cd_fails=" << best_ev.clean_dom_fails
                 << ", thm21_neg=" << best_ev.sum_thm21_neg
                 << ", min_thm21=" << best_ev.min_thm21 << ")\n";
        }
    }
    return 0;
}
