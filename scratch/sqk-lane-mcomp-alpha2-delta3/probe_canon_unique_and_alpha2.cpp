#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    Digraph(const vector<u64>& adj) : n(adj.size()), out(adj), in(adj.size(), 0) {
        for (int u = 0; u < n; u++)
            for (u64 t = out[u]; t; t &= t - 1)
                in[__builtin_ctzll(t)] |= (1ULL << u);
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
};

void dissect_n12() {
    vector<u64> adj = {2312,769,1538,3076,3206,2332,809,1603,2192,304,608,1216};
    Digraph D(adj);
    int n = 12;
    u64 all = (1ULL << n) - 1;
    cout << "=== Dissecting Z4 n=12 Canonical S_u 4-cycle ===\n";
    for (int u = 0; u < 4; u++) {
        u64 M = all & ~(D.out[u] | D.in[u] | (1ULL << u));
        u64 N2u = (1ULL << u) | D.out[u];
        for (u64 t = D.out[u]; t; t &= t - 1) N2u |= D.out[__builtin_ctzll(t)];
        u64 Bu = D.in[u] & ~N2u;
        cout << "u=" << u << " B(u)={";
        for (int v = 0; v < n; v++) if ((Bu>>v)&1) cout << v << ",";
        cout << "} M(u)={";
        for (int v = 0; v < n; v++) if ((M>>v)&1) cout << v << ",";
        cout << "} degs_in_M: ";
        for (int v = 0; v < n; v++) if ((M>>v)&1) {
            int d = __builtin_popcountll(D.out[v] & M);
            u64 N2v = (1ULL << v) | D.out[v];
            for (u64 t = D.out[v]; t; t &= t - 1) N2v |= D.out[__builtin_ctzll(t)];
            int uncov = __builtin_popcountll(Bu & ~N2v);
            cout << v << "(d=" << d << ",uncov=" << uncov << ") ";
        }
        cout << "\n";
    }
}

// Build Z_k symmetric digraph on k*m vertices where orbit 0 is C_k: u_{i+1} -> u_i
Digraph build_zk(int k, int m, const vector<int>& intra, const vector<int>& inter) {
    Digraph D(k * m);
    for (int i = 0; i < k; i++) D.add_arc(i, (i + k - 1) % k);
    int half = k / 2; // shifts 1..half
    int idx = 0;
    for (int r = 1; r < m; r++) {
        for (int d = 1; d <= half; d++) {
            int rel = intra[idx++];
            for (int i = 0; i < k; i++) {
                int u = k * r + i, v = k * r + (i + d) % k;
                if (2 * d == k) {
                    if (rel == 1) { D.add_arc(u, v); D.add_arc(v, u); }
                } else {
                    if (rel == 1 || rel == 3) D.add_arc(u, v);
                    if (rel == 2 || rel == 3) D.add_arc(v, u);
                }
            }
        }
    }
    int eidx = 0;
    for (int r = 0; r < m; r++) {
        for (int s = r + 1; s < m; s++) {
            for (int d = 0; d < k; d++) {
                int rel = inter[eidx++];
                for (int i = 0; i < k; i++) {
                    int u = k * r + i, v = k * s + (i + d) % k;
                    if (rel == 1 || rel == 3) D.add_arc(u, v);
                    if (rel == 2 || rel == 3) D.add_arc(v, u);
                }
            }
        }
    }
    return D;
}

int main() {
    dissect_n12();

    // Search for Z_4 and Z_5 symmetric alpha<=2 where ALL max-out-degree kings of D[M(u0)] fail to 2-dom u1!
    // Key: use smooth score = (maxdeg_fail_outdeg - best_nonfail_outdeg)!
    mt19937_64 rng(2026);
    for (int k : {4, 5}) {
        for (int m : {4, 5, 6}) {
            if (k * m > 32) continue;
            int half = k / 2;
            int n_intra = (m - 1) * half;
            int n_inter = k * (m * (m - 1) / 2);
            int best_gap = -100;
            bool found_all_max = false;
            for (int restart = 0; restart < 300 && !found_all_max; restart++) {
                vector<int> intra(n_intra), inter(n_inter);
                for (int i = 0; i < n_intra; i++) {
                    int d = (i % half) + 1;
                    intra[i] = (2 * d == k) ? 0 : (rng() % 3);
                }
                for (int i = 0; i < n_inter; i++) inter[i] = rng() % 3;

                auto eval = [&](const vector<int>& ia, const vector<int>& ie) -> int {
                    Digraph D = build_zk(k, m, ia, ie);
                    int n = D.n;
                    u64 all = (1ULL << n) - 1;
                    int bad = 0;
                    for (int u = 0; u < n; u++) {
                        u64 M = all & ~(D.out[u] | D.in[u] | (1ULL << u));
                        for (u64 t = M; t; t &= t - 1) {
                            int v = __builtin_ctzll(t);
                            bad += __builtin_popcountll(M & ~(D.out[v] | D.in[v] | (1ULL << v)));
                        }
                    }
                    if (bad > 0) return -10000 - bad;
                    u64 N2_0 = 1ULL | D.out[0];
                    for (u64 t = D.out[0]; t; t &= t - 1) N2_0 |= D.out[__builtin_ctzll(t)];
                    if (!(((D.in[0] & ~N2_0) >> 1) & 1ULL)) return -1000;
                    u64 M0 = all & ~(D.out[0] | D.in[0] | 1ULL);
                    int best_fail_d = -10, best_pass_d = -10;
                    for (u64 t = M0; t; t &= t - 1) {
                        int v = __builtin_ctzll(t);
                        int d = __builtin_popcountll(D.out[v] & M0);
                        u64 N2v = (1ULL << v) | D.out[v];
                        for (u64 s = D.out[v]; s; s &= s - 1) N2v |= D.out[__builtin_ctzll(s)];
                        if (!((N2v >> 1) & 1ULL)) best_fail_d = max(best_fail_d, d);
                        else best_pass_d = max(best_pass_d, d);
                    }
                    if (best_fail_d < 0) return -500;
                    return (best_fail_d - best_pass_d) * 100 + best_fail_d;
                };
                int cur = eval(intra, inter);
                for (int step = 0; step < 3000 && !found_all_max; step++) {
                    bool do_intra = (rng() % (n_intra + n_inter)) < (u64)n_intra;
                    int pos, oldv, newv;
                    if (do_intra) {
                        pos = rng() % n_intra;
                        int d = (pos % half) + 1;
                        if (2 * d == k) continue;
                        oldv = intra[pos];
                        newv = rng() % 3;
                        intra[pos] = newv;
                    } else {
                        pos = rng() % n_inter;
                        oldv = inter[pos];
                        newv = rng() % 3;
                        inter[pos] = newv;
                    }
                    int nxt = eval(intra, inter);
                    if (nxt >= cur || (nxt > cur - 150 && (rng() % 100) < 5)) {
                        cur = nxt;
                        if (cur > -500) {
                            int gap = (cur >= 0) ? (cur / 100) : ((cur - 99) / 100);
                            if (gap > best_gap) best_gap = gap;
                            if (gap > 0) {
                                found_all_max = true;
                                Digraph D = build_zk(k, m, intra, inter);
                                cout << "[FOUND STRICT ALL-MAXDEG-KING " << k << "-CYCLE!!] n=" << D.n << " gap=" << gap << "\n";
                                cout << "  adj = [";
                                for (int i = 0; i < D.n; i++) cout << (i?",":"") << D.out[i];
                                cout << "]\n";
                            }
                        }
                    } else {
                        if (do_intra) intra[pos] = oldv;
                        else inter[pos] = oldv;
                    }
                }
            }
            cout << "Z_" << k << " m=" << m << " (n=" << k*m << ") ori: best_gap(fail_d - pass_d) = " << best_gap << "\n";
        }
    }
    return 0;
}
