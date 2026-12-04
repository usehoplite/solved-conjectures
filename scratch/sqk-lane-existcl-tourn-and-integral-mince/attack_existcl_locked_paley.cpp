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

// Lock core = Paley P_p on 0..p-1 with w=1, and m zero-weight vertices p..p+m-1.
// Enforce every zero-weight vertex z has |N^+_core(z)| <= (p-1)/2 (so z is strictly in B!).
// Thus G = {0..p-1} (exact!) and B = {p..p+m-1} (exact!).
// Minimize the number of vertices v in V(T) for which King(H_v) cap G != empty!
void attack_locked_paley(int p, int m, int iters, int restarts, uint64_t seed) {
    int n = p + m;
    assert(n <= 64);
    mt19937_64 rng(seed);
    uint64_t G = (1ULL << p) - 1ULL;
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);

    vector<int> qr(p, 0);
    for (int x = 1; x < p; ++x) qr[(x * x) % p] = 1;

    int best_succ = n + 1;
    int best_succ_G = p + 1, best_succ_B = m + 1;
    vector<uint64_t> badj(n);

    for (int r = 0; r < restarts; ++r) {
        vector<uint64_t> adj(n, 0);
        // Core P_p
        for (int i = 0; i < p; ++i)
            for (int j = 0; j < p; ++j)
                if (i != j && qr[(j - i + p) % p]) adj[i] |= (1ULL << j);

        // Each z in B picks exactly (p-1)/2 out-neighbors in core
        for (int z = p; z < n; ++z) {
            vector<int> perm(p);
            iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), rng);
            int k = (p - 1) / 2;
            for (int t = 0; t < k; ++t) adj[z] |= (1ULL << perm[t]);
            for (int t = k; t < p; ++t) adj[perm[t]] |= (1ULL << z);
        }
        // Tournament on B
        for (int i = p; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (rng() & 1) adj[i] |= (1ULL << j);
                else adj[j] |= (1ULL << i);

        auto eval = [&](int& sG, int& sB) {
            sG = 0; sB = 0;
            for (int v = 0; v < n; ++v) {
                uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
                if (Hv == 0) { if (v < p) sG++; else sB++; continue; }
                uint64_t K = compute_kings(n, adj.data(), Hv);
                if (K & G) { if (v < p) sG++; else sB++; }
            }
            return sG + sB;
        };

        int cG, cB;
        int cur = eval(cG, cB);
        if (cur < best_succ) { best_succ = cur; best_succ_G = cG; best_succ_B = cB; badj = adj; }

        for (int it = 0; it < iters && best_succ > 0; ++it) {
            double temp = 1.2 * pow(0.02, (double)it / iters);
            if (rng() % 2 == 0) {
                // Flip an arc inside B
                if (m < 2) continue;
                int u = p + (rng() % m);
                int v = p + (rng() % (m - 1));
                if (v >= u) v++;
                adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                int nG, nB;
                int nxt = eval(nG, nB);
                if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp(-(nxt - cur) / temp)) {
                    cur = nxt; cG = nG; cB = nB;
                    if (cur < best_succ) { best_succ = cur; best_succ_G = cG; best_succ_B = cB; badj = adj; }
                } else {
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                }
            } else {
                // Swap one in-core and one out-core neighbor of some z in B (preserving |N^+_core(z)| = (p-1)/2)
                int z = p + (rng() % m);
                uint64_t outC = adj[z] & G;
                uint64_t inC = (~adj[z]) & G;
                if (!outC || !inC) continue;
                vector<int> ov, iv;
                for (int i = 0; i < p; ++i) {
                    if ((outC >> i) & 1ULL) ov.push_back(i);
                    else iv.push_back(i);
                }
                int a = ov[rng() % ov.size()];
                int b = iv[rng() % iv.size()];
                // Flip z->a to a->z, and b->z to z->b
                adj[z] ^= (1ULL << a) | (1ULL << b);
                adj[a] ^= (1ULL << z);
                adj[b] ^= (1ULL << z);
                int nG, nB;
                int nxt = eval(nG, nB);
                if (nxt <= cur || uniform_real_distribution<double>(0,1)(rng) < exp(-(nxt - cur) / temp)) {
                    cur = nxt; cG = nG; cB = nB;
                    if (cur < best_succ) { best_succ = cur; best_succ_G = cG; best_succ_B = cB; badj = adj; }
                } else {
                    adj[z] ^= (1ULL << a) | (1ULL << b);
                    adj[a] ^= (1ULL << z);
                    adj[b] ^= (1ULL << z);
                }
            }
        }
        if (best_succ == 0) break;
    }

    cout << "[Locked P_" << p << " + " << m << "B] n=" << n
         << " min_succ=" << best_succ << " (in G: " << best_succ_G << ", in B: " << best_succ_B << ")" << endl;
    if (best_succ == 0) {
        cout << "  *** EXIST-CL REFUTED ON STRICT TOURNAMENT n=" << n << " (P_" << p << " + " << m << "B) ***\n";
        cout << "  adj = [";
        for (int i = 0; i < n; ++i) cout << (i ? "," : "") << badj[i];
        cout << "]\n";
    }
}

int main() {
    attack_locked_paley(7, 14, 15000, 12, 8001);
    attack_locked_paley(7, 21, 15000, 12, 8002);
    attack_locked_paley(7, 28, 15000, 10, 8003);
    attack_locked_paley(7, 35, 15000, 8, 8004);
    attack_locked_paley(11, 25, 15000, 8, 8005);
    return 0;
}
