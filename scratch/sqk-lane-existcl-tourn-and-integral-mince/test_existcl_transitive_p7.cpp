#include <bits/stdc++.h>
using namespace std;

// Check if we can break Exist-CL on P_7 (w=1 on 0..6, w=0 on B) where B uses ONLY
// valid 3-subsets S_b of P_7 (those whose complement P_7 \ S_b has NO source!).
// There are 21 transitive 3-subsets + 7 out-neighborhood 3-cycles = 28 valid 3-subsets of P_7!

inline uint64_t compute_kings(int n, const uint64_t* adj, uint64_t M) {
    uint64_t kings = 0;
    uint64_t tmp = M;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint64_t reach = (1ULL << u) | (adj[u] & M);
        uint64_t out1 = adj[u] & M;
        while (out1) {
            int y = __builtin_ctzll(out1);
            out1 &= out1 - 1;
            reach |= (adj[y] & M);
        }
        if ((reach & M) == M) kings |= (1ULL << u);
    }
    return kings;
}

int main() {
    int p = 7;
    int qr[7] = {0,1,1,0,1,0,0};
    uint64_t p7[7] = {0};
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < 7; ++j)
            if (i != j && qr[(j - i + 7) % 7]) p7[i] |= (1ULL << j);

    // Find all 3-subsets of P_7 whose complement has no source
    vector<uint64_t> valid_S;
    for (uint64_t m = 0; m < (1ULL << 7); ++m) {
        if (__builtin_popcountll(m) != 3) continue;
        uint64_t comp = ((1ULL << 7) - 1ULL) ^ m;
        bool has_src = false;
        for (int i = 0; i < 7; ++i) {
            if (!((comp >> i) & 1ULL)) continue;
            if (((p7[i] | (1ULL << i)) & comp) == comp) has_src = true;
        }
        if (!has_src) valid_S.push_back(m);
    }
    cout << "Valid 3-subsets of P_7 (complement has no source): " << valid_S.size() << endl;

    // Test 1: n = 7 + 21 (the 21 transitive 3-subsets) or 7 + 28 (all 28 valid 3-subsets)
    // Optimize ONLY the tournament on B to minimize succeeding pivots!
    for (int use_cnt : {21, 28}) {
        vector<uint64_t> S_list;
        for (auto m : valid_S) {
            // Check if m is transitive
            bool is_cycle = true;
            for (int i = 0; i < 7; ++i) {
                if (!((m >> i) & 1ULL)) continue;
                if (__builtin_popcountll(p7[i] & m) != 1) is_cycle = false;
            }
            if (use_cnt == 28 || !is_cycle) S_list.push_back(m);
        }
        int m = S_list.size();
        int n = 7 + m;
        uint64_t G = (1ULL << 7) - 1ULL;
        uint64_t all_mask = (1ULL << n) - 1ULL;

        mt19937_64 rng(9999 + use_cnt);
        int best_succ = n + 1, best_sG = 7, best_sB = m;
        vector<uint64_t> badj(n);

        for (int r = 0; r < 20; ++r) {
            vector<uint64_t> adj(n, 0);
            for (int i = 0; i < 7; ++i) adj[i] = p7[i];
            for (int k = 0; k < m; ++k) {
                int z = 7 + k;
                adj[z] |= S_list[k];
                for (int i = 0; i < 7; ++i)
                    if (!((S_list[k] >> i) & 1ULL)) adj[i] |= (1ULL << z);
            }
            for (int i = 7; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) adj[i] |= (1ULL << j);
                    else adj[j] |= (1ULL << i);

            // Smooth objective: count pairs (v, g) where g in G cap King(H_v)!
            auto eval = [&](int& sG, int& sB, int& tot_pairs) {
                sG = 0; sB = 0; tot_pairs = 0;
                for (int v = 0; v < n; ++v) {
                    uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
                    uint64_t K = Hv ? compute_kings(n, adj.data(), Hv) : (1ULL << v);
                    uint64_t kg = K & G;
                    if (kg) {
                        if (v < 7) sG++; else sB++;
                        tot_pairs += __builtin_popcountll(kg);
                    }
                }
                return sG + sB;
            };

            int cG, cB, cp;
            int cur = eval(cG, cB, cp);
            double cscore = cur * 4.0 + cp;
            if (cur < best_succ) { best_succ = cur; best_sG = cG; best_sB = cB; badj = adj; }

            for (int it = 0; it < 20000 && best_succ > 0; ++it) {
                double temp = 3.0 * pow(0.01, (double)it / 20000.0);
                int u = 7 + (rng() % m);
                int v = 7 + (rng() % (m - 1));
                if (v >= u) v++;
                adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                int nG, nB, np;
                int nxt = eval(nG, nB, np);
                double nscore = nxt * 4.0 + np;
                if (nscore <= cscore || uniform_real_distribution<double>(0,1)(rng) < exp(-(nscore - cscore)/temp)) {
                    cur = nxt; cG = nG; cB = nB; cp = np; cscore = nscore;
                    if (cur < best_succ) { best_succ = cur; best_sG = cG; best_sB = cB; badj = adj; }
                } else {
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                }
            }
            if (best_succ == 0) break;
        }
        cout << "[P_7 + " << m << " valid 3-subsets] n=" << n
             << " min_succ=" << best_succ << " (G=" << best_sG << ", B=" << best_sB << ")" << endl;
        if (best_succ == 0) {
            cout << "  *** EXIST-CL COUNTEREXAMPLE FOUND AT n=" << n << " ***\n";
            cout << "  adj = [";
            for (int i = 0; i < n; ++i) cout << (i ? "," : "") << badj[i];
            cout << "]\n";
        }
    }
    return 0;
}
