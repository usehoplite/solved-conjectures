#include <bits/stdc++.h>
using namespace std;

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
    int qr[7] = {0,1,1,0,1,0,0};
    uint64_t p7[7] = {0};
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < 7; ++j)
            if (i != j && qr[(j - i + 7) % 7]) p7[i] |= (1ULL << j);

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

    // Try m in {9, 12, 15, 18, 21} with BOTH arc flips in B AND changing S_z among valid_S!
    for (int m : {9, 12, 15, 18, 21}) {
        int n = 7 + m;
        uint64_t G = (1ULL << 7) - 1ULL;
        uint64_t all_mask = (1ULL << n) - 1ULL;
        mt19937_64 rng(5555 + m);
        int best_succ = n + 1, best_sG = 7, best_sB = m, best_pairs = 1e9;
        vector<uint64_t> badj(n);

        for (int r = 0; r < 25; ++r) {
            vector<uint64_t> adj(n, 0);
            vector<int> s_idx(m);
            for (int i = 0; i < 7; ++i) adj[i] = p7[i];
            for (int k = 0; k < m; ++k) {
                s_idx[k] = rng() % valid_S.size();
                int z = 7 + k;
                adj[z] |= valid_S[s_idx[k]];
                for (int i = 0; i < 7; ++i)
                    if (!((valid_S[s_idx[k]] >> i) & 1ULL)) adj[i] |= (1ULL << z);
            }
            for (int i = 7; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) adj[i] |= (1ULL << j);
                    else adj[j] |= (1ULL << i);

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
            double cscore = cur * 3.0 + cp;
            if (cur < best_succ || (cur == best_succ && cp < best_pairs)) {
                best_succ = cur; best_sG = cG; best_sB = cB; best_pairs = cp; badj = adj;
            }

            for (int it = 0; it < 25000 && best_succ > 0; ++it) {
                double temp = 2.5 * pow(0.01, (double)it / 25000.0);
                if (rng() % 3 < 2) {
                    int u = 7 + (rng() % m);
                    int v = 7 + (rng() % (m - 1));
                    if (v >= u) v++;
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    int nG, nB, np;
                    int nxt = eval(nG, nB, np);
                    double nscore = nxt * 3.0 + np;
                    if (nscore <= cscore || uniform_real_distribution<double>(0,1)(rng) < exp(-(nscore - cscore)/temp)) {
                        cur = nxt; cG = nG; cB = nB; cp = np; cscore = nscore;
                        if (cur < best_succ || (cur == best_succ && cp < best_pairs)) {
                            best_succ = cur; best_sG = cG; best_sB = cB; best_pairs = cp; badj = adj;
                        }
                    } else {
                        adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    }
                } else {
                    int k = rng() % m;
                    int old_s = s_idx[k];
                    int new_s = rng() % valid_S.size();
                    if (new_s == old_s) continue;
                    int z = 7 + k;
                    uint64_t diff = valid_S[old_s] ^ valid_S[new_s];
                    adj[z] ^= diff;
                    for (int i = 0; i < 7; ++i)
                        if ((diff >> i) & 1ULL) adj[i] ^= (1ULL << z);
                    int nG, nB, np;
                    int nxt = eval(nG, nB, np);
                    double nscore = nxt * 3.0 + np;
                    if (nscore <= cscore || uniform_real_distribution<double>(0,1)(rng) < exp(-(nscore - cscore)/temp)) {
                        s_idx[k] = new_s;
                        cur = nxt; cG = nG; cB = nB; cp = np; cscore = nscore;
                        if (cur < best_succ || (cur == best_succ && cp < best_pairs)) {
                            best_succ = cur; best_sG = cG; best_sB = cB; best_pairs = cp; badj = adj;
                        }
                    } else {
                        adj[z] ^= diff;
                        for (int i = 0; i < 7; ++i)
                            if ((diff >> i) & 1ULL) adj[i] ^= (1ULL << z);
                    }
                }
            }
            if (best_succ == 0) break;
        }
        cout << "[Free-S P_7 + " << m << "B] n=" << n
             << " min_succ=" << best_succ << " (G=" << best_sG << ", B=" << best_sB << ", pairs=" << best_pairs << ")" << endl;
        if (best_succ == 0) {
            cout << "  *** EXIST-CL REFUTED ON STRICT TOURNAMENT n=" << n << " ***\n";
            cout << "  adj = [";
            for (int i = 0; i < n; ++i) cout << (i ? "," : "") << badj[i];
            cout << "]\n";
            break;
        }
    }
    return 0;
}
