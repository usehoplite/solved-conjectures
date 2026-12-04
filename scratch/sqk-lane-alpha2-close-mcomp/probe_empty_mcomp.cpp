#include <bits/stdc++.h>
using namespace std;

// Fast bitmask digraph utilities for n <= 24
struct Digraph {
    int n;
    uint32_t out[24], in[24], adj[24];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); memset(adj, 0, sizeof(adj)); }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
};

// Enumerate all QKs of induced subdigraph D[mask]
// Returns true if callback returns true (early exit)
void enum_qks_rec(const Digraph &D, uint32_t mask, uint32_t cand, uint32_t cur_q, uint32_t cur_npp,
                  const function<bool(uint32_t)> &cb, bool &stop) {
    if (stop) return;
    if (cur_npp == mask) {
        if (cb(cur_q)) stop = true;
        return;
    }
    if (cand == 0) return;
    // Branch on lowest vertex in cand? Better: pick an undominated vertex v in mask \ cur_npp
    // Wait: v must be 2-dominated by some vertex in cand!
    uint32_t rem = mask & ~cur_npp;
    // Pick v in rem with smallest number of 2-dominators in cand
    int best_v = -1, best_cnt = 100;
    uint32_t best_doms = 0;
    for (uint32_t r = rem; r; r &= r - 1) {
        int v = __builtin_ctz(r);
        // vertices u in cand that 2-dominate v within D[mask]:
        // u == v, or u->v, or exists w in mask with u->w->v
        uint32_t in_v = D.in[v] & mask;
        uint32_t doms = (1u << v) | in_v;
        // vertices u in cand with (D.out[u] & in_v) != 0
        uint32_t c2 = cand & ~doms;
        for (uint32_t c = c2; c; c &= c - 1) {
            int u = __builtin_ctz(c);
            if (D.out[u] & in_v) doms |= (1u << u);
        }
        doms &= cand;
        int cnt = __builtin_popcount(doms);
        if (cnt == 0) return; // dead branch
        if (cnt < best_cnt) {
            best_cnt = cnt;
            best_v = v;
            best_doms = doms;
            if (cnt == 1) break;
        }
    }
    // Branch: pick one u from best_doms, then forbid u
    uint32_t next_cand = cand;
    for (uint32_t d = best_doms; d; d &= d - 1) {
        int u = __builtin_ctz(d);
        // Include u in cur_q
        uint32_t n1 = (D.out[u] & mask) | (1u << u);
        uint32_t n2 = n1;
        for (uint32_t x = D.out[u] & mask; x; x &= x - 1) {
            int w = __builtin_ctz(x);
            n2 |= (D.out[w] & mask);
        }
        uint32_t new_cand = next_cand & ~((1u << u) | D.adj[u]);
        enum_qks_rec(D, mask, new_cand, cur_q | (1u << u), cur_npp | n2, cb, stop);
        if (stop) return;
        next_cand &= ~(1u << u);
    }
}

bool is_qk(const Digraph &D, uint32_t q) {
    uint32_t full = (1u << D.n) - 1;
    // Independence already guaranteed if constructed properly, check anyway
    uint32_t n1 = q;
    for (uint32_t x = q; x; x &= x - 1) {
        int u = __builtin_ctz(x);
        if (D.adj[u] & q) return false;
        n1 |= D.out[u];
    }
    uint32_t n2 = n1;
    for (uint32_t x = n1; x; x &= x - 1) {
        int u = __builtin_ctz(x);
        n2 |= D.out[u];
    }
    return n2 == full;
}

// Count M-Completion QKs (or stop at first if count_all==false)
int count_mcomp(const Digraph &D, bool stop_at_one = true) {
    uint32_t full = (1u << D.n) - 1;
    int cnt = 0;
    for (int u = 0; u < D.n; u++) {
        uint32_t M = full & ~((1u << u) | D.adj[u]);
        if (M == 0) {
            if (is_qk(D, 1u << u)) {
                cnt++;
                if (stop_at_one) return cnt;
            }
            continue;
        }
        bool stop = false;
        enum_qks_rec(D, M, M, 0, 0, [&](uint32_t qm) -> bool {
            uint32_t q = qm | (1u << u);
            if (is_qk(D, q)) {
                cnt++;
                if (stop_at_one) return true;
            }
            return false;
        }, stop);
        if (stop_at_one && cnt > 0) return cnt;
    }
    return cnt;
}

// Score for SA: number of (u, Q_M) pairs that are valid, or min undominated vertices across all (u, Q_M)
// Wait: we want to MAXIMIZE min_{u, Q_M in Q(D[M(u)])} |V \ N^{++}[{u} U Q_M]|
// Or simply minimize count_mcomp(D, false)!
int min_undom_mcomp(const Digraph &D, int &num_valid) {
    uint32_t full = (1u << D.n) - 1;
    num_valid = 0;
    int best_undom = D.n;
    for (int u = 0; u < D.n; u++) {
        uint32_t M = full & ~((1u << u) | D.adj[u]);
        if (M == 0) {
            uint32_t n1 = (1u << u) | D.out[u];
            uint32_t n2 = n1;
            for (uint32_t x = n1; x; x &= x - 1) n2 |= D.out[__builtin_ctz(x)];
            int undom = __builtin_popcount(full & ~n2);
            if (undom == 0) num_valid++;
            best_undom = min(best_undom, undom);
            continue;
        }
        bool stop = false;
        int local_cap = 0;
        enum_qks_rec(D, M, M, 0, 0, [&](uint32_t qm) -> bool {
            uint32_t q = qm | (1u << u);
            uint32_t n1 = q;
            for (uint32_t x = q; x; x &= x - 1) n1 |= D.out[__builtin_ctz(x)];
            uint32_t n2 = n1;
            for (uint32_t x = n1; x; x &= x - 1) n2 |= D.out[__builtin_ctz(x)];
            int undom = __builtin_popcount(full & ~n2);
            if (undom == 0) num_valid++;
            best_undom = min(best_undom, undom);
            if (++local_cap >= 200) return true;
            return false;
        }, stop);
    }
    return best_undom;
}

int main() {
    mt19937 rng(42);
    // 1. Test structured graphs: circulants, C_k, C_k blowups, Kneser/Petersen orientations
    cout << "=== Testing random + SA for EMPTY M-Completion(D) ===" << endl;
    for (int allow_digon : {0, 1}) {
        for (int n : {6, 7, 8, 9, 10, 12, 14}) {
            int found = 0;
            int min_v = 1e9;
            // Random sampling across densities
            for (int t = 0; t < 2000; t++) {
                Digraph D(n);
                double p = 0.15 + 0.7 * (t % 10) / 9.0;
                uniform_real_distribution<double> U(0, 1);
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (allow_digon) {
                            if (U(rng) < p) D.add_arc(i, j);
                            if (U(rng) < p) D.add_arc(j, i);
                        } else {
                            if (U(rng) < p) {
                                if (rng() & 1) D.add_arc(i, j);
                                else D.add_arc(j, i);
                            }
                        }
                    }
                }
                int c = count_mcomp(D, true);
                if (c == 0) {
                    found++;
                    cout << "FOUND EMPTY M-COMP! allow_digon=" << allow_digon << " n=" << n << endl;
                    for (int i = 0; i < n; i++) {
                        cout << i << ":";
                        for (int j = 0; j < n; j++) if ((D.out[i] >> j) & 1) cout << " " << j;
                        cout << endl;
                    }
                    break;
                }
            }
            if (found) continue;
            // SA to minimize num_valid
            for (int restart = 0; restart < 40; restart++) {
                Digraph D(n);
                double p = 0.25 + 0.5 * (restart % 5) / 4.0;
                uniform_real_distribution<double> U(0, 1);
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (allow_digon) {
                            if (U(rng) < p) D.add_arc(i, j);
                            if (U(rng) < p) D.add_arc(j, i);
                        } else {
                            if (U(rng) < p) {
                                if (rng() & 1) D.add_arc(i, j);
                                else D.add_arc(j, i);
                            }
                        }
                    }
                }
                int cur_val;
                min_undom_mcomp(D, cur_val);
                min_v = min(min_v, cur_val);
                for (int step = 0; step < 600 && cur_val > 0; step++) {
                    Digraph D2 = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (allow_digon) {
                        D2.out[u] ^= (1u << v);
                        D2.in[v] ^= (1u << u);
                        if (((D2.out[u] >> v) & 1) || ((D2.out[v] >> u) & 1)) {
                            D2.adj[u] |= (1u << v); D2.adj[v] |= (1u << u);
                        } else {
                            D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                        }
                    } else {
                        int st = ((D2.out[u] >> v) & 1) ? 1 : (((D2.out[v] >> u) & 1) ? 2 : 0);
                        int nst = (st + 1 + (rng() % 2)) % 3;
                        D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                        D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                        D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                        if (nst == 1) D2.add_arc(u, v);
                        else if (nst == 2) D2.add_arc(v, u);
                    }
                    int val2;
                    min_undom_mcomp(D2, val2);
                    double T = max(0.05, 3.0 * (1.0 - step / 600.0));
                    if (val2 <= cur_val || U(rng) < exp((cur_val - val2) / T)) {
                        D = D2; cur_val = val2;
                        min_v = min(min_v, cur_val);
                    }
                }
                if (cur_val == 0) {
                    // Double check exact count_mcomp
                    if (count_mcomp(D, true) == 0) {
                        found++;
                        cout << "SA FOUND EMPTY M-COMP! allow_digon=" << allow_digon << " n=" << n << endl;
                        for (int i = 0; i < n; i++) {
                            cout << i << ":";
                            for (int j = 0; j < n; j++) if ((D.out[i] >> j) & 1) cout << " " << j;
                            cout << endl;
                        }
                        break;
                    }
                }
            }
            if (!found) {
                cout << "allow_digon=" << allow_digon << " n=" << n << ": 0 empty found (min_valid=" << min_v << ")" << endl;
            }
        }
    }
    return 0;
}
