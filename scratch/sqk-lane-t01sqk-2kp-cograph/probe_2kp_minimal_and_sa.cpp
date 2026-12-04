#include <bits/stdc++.h>
using namespace std;
using Mask = uint64_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_indep(Mask S) const {
        Mask tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if (out[u] & S) return false;
        }
        return true;
    }
    Mask out_closed(Mask S) const {
        Mask res = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    Mask reach2(Mask S) const { return out_closed(out_closed(S)); }
    bool is_qk(Mask S) const { return is_indep(S) && reach2(S) == ((1ULL << n) - 1); }
    bool is_t01_qk(Mask S, int v) const { return is_qk(S) && ((out_closed(S) >> v) & 1ULL); }
};

bool ok_bt(const Digraph& D, Mask uncov, Mask allowed, Mask& K) {
    if (uncov == 0) return true;
    Mask tmp = uncov;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        Mask cov_by = (D.in[u] & allowed) | (((allowed >> u) & 1ULL) ? (1ULL << u) : 0);
        if (cov_by == 0) return false;
        if ((cov_by & (cov_by - 1)) == 0) {
            int w = __builtin_ctzll(cov_by);
            K |= (1ULL << w);
            Mask nuncov = uncov & ~((1ULL << w) | D.out[w]);
            Mask nallow = allowed & ~((1ULL << w) | D.out[w] | D.in[w]);
            if (ok_bt(D, nuncov, nallow, K)) return true;
            K &= ~(1ULL << w);
            return false;
        }
    }
    int best_u = -1, best_c = 100;
    tmp = uncov;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        Mask cov_by = (D.in[u] & allowed) | (((allowed >> u) & 1ULL) ? (1ULL << u) : 0);
        int c = __builtin_popcountll(cov_by);
        if (c < best_c) { best_c = c; best_u = u; }
    }
    Mask cov_by = (D.in[best_u] & allowed) | (((allowed >> best_u) & 1ULL) ? (1ULL << best_u) : 0);
    while (cov_by) {
        int w = __builtin_ctzll(cov_by);
        cov_by &= cov_by - 1;
        K |= (1ULL << w);
        Mask nuncov = uncov & ~((1ULL << w) | D.out[w]);
        Mask nallow = allowed & ~((1ULL << w) | D.out[w] | D.in[w]);
        if (ok_bt(D, nuncov, nallow, K)) return true;
        K &= ~(1ULL << w);
    }
    return false;
}

Mask get_out_kernel(const Digraph& D, Mask sub) {
    Mask K = 0;
    bool ok = ok_bt(D, sub, sub, K);
    assert(ok);
    return K;
}

Mask shrink_to_minimal_t01_qk(const Digraph& D, Mask Q, int v) {
    bool changed = true;
    while (changed) {
        changed = false;
        Mask tmp = Q;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            Mask Q2 = Q & ~(1ULL << u);
            if (Q2 && D.is_t01_qk(Q2, v)) { Q = Q2; changed = true; break; }
        }
    }
    return Q;
}

void test_2kp_minimal_comp(mt19937_64& rng) {
    int tested = 0, large_min_Q1 = 0, fail_comp_v = 0, fail_comp = 0;
    for (int n = 5; n <= 11; ++n) {
        int half = n / 2;
        for (int trial = 0; trial < 4000; ++trial) {
            int mode = trial % 2;
            double p = 0.15 + 0.65 * ((trial / 2) % 5) / 4.0;
            Digraph D(n);
            Mask A1 = 0, A2 = 0;
            uniform_real_distribution<double> U(0.0, 1.0);
            if (mode == 0) {
                int n1 = 1 + (rng() % (n - 1));
                for (int i = 0; i < n1; ++i) A1 |= (1ULL << i);
                for (int i = n1; i < n; ++i) A2 |= (1ULL << i);
                for (int i = 0; i < n1; ++i)
                    for (int j = i + 1; j < n1; ++j)
                        if (U(rng) < p) D.add_arc(i, j);
                for (int i = n1; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (U(rng) < p) D.add_arc(i, j);
                for (int i = 0; i < n1; ++i)
                    for (int j = n1; j < n; ++j) {
                        if (U(rng) < p) D.add_arc(i, j);
                        if (U(rng) < p) D.add_arc(j, i);
                    }
                for (int i = 0; i < n; ++i) if (D.in[i] == 0) {
                    if (i < n1) D.add_arc(n1 + rng() % (n - n1), i);
                    else D.add_arc(rng() % n1, i);
                }
            } else {
                vector<int> col(n);
                for (int i = 0; i < n; ++i) col[i] = rng() % 4;
                for (int i = 0; i < n; ++i) {
                    if (col[i] < 2) A1 |= (1ULL << i);
                    else A2 |= (1ULL << i);
                }
                if (A1 == 0 || A2 == 0) continue;
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j)
                        if (col[i] != col[j] && U(rng) < p) D.add_arc(i, j);
                for (int i = 0; i < n; ++i) if (D.in[i] == 0) {
                    vector<int> cands;
                    for (int j = 0; j < n; ++j) if (col[j] != col[i]) cands.push_back(j);
                    D.add_arc(cands[rng() % cands.size()], i);
                }
            }
            if (!D.source_free()) continue;
            int v = rng() % n;
            if (!((A1 >> v) & 1ULL)) swap(A1, A2);
            tested++;

            Mask K1_p = get_out_kernel(D, A1 & ~((1ULL << v) | D.out[v]));
            Mask K1 = K1_p;
            if ((D.in[v] & K1_p) == 0) K1 |= (1ULL << v);
            Mask K2 = get_out_kernel(D, A2 & ~D.out_closed(K1));
            Mask Q1 = (K1 & ~D.out_closed(K2)) | K2;
            if (!D.is_t01_qk(Q1, v)) continue;
            Q1 = shrink_to_minimal_t01_qk(D, Q1, v);
            if (__builtin_popcountll(Q1) <= half) continue;
            large_min_Q1++;
            Mask comp = ((1ULL << n) - 1) & ~Q1;
            Mask comp_v = comp | (1ULL << v);
            bool in_c = false, in_cv = false;
            for (Mask sub = comp; sub > 0; sub = (sub - 1) & comp) {
                if (__builtin_popcountll(sub) <= half && D.is_t01_qk(sub, v)) { in_c = true; break; }
            }
            for (Mask sub = comp_v; sub > 0; sub = (sub - 1) & comp_v) {
                if (__builtin_popcountll(sub) <= half && D.is_t01_qk(sub, v)) { in_cv = true; break; }
            }
            if (!in_c) fail_comp++;
            if (!in_cv) fail_comp_v++;
        }
    }
    cout << "=== 2-KP Minimal T01-QK Complement Test ===\n";
    cout << "tested=" << tested << " | large_min_Q1=" << large_min_Q1
         << " | fail_in_V\\Q1=" << fail_comp
         << " | fail_in_(V\\Q1)Uv=" << fail_comp_v << "\n";
}

// Compute min T01-QK size exactly (fast branch-and-bound)
int min_t01_qk_size(const Digraph& D, int v) {
    int n = D.n;
    int best = n + 1;
    function<void(int, Mask, int)> dfs = [&](int idx, Mask cur, int sz) {
        if (sz >= best) return;
        if (cur && D.is_t01_qk(cur, v)) { best = sz; return; }
        if (idx == n) return;
        for (int i = idx; i < n; ++i) {
            if ((D.out[i] & cur) == 0 && (D.in[i] & cur) == 0)
                dfs(i + 1, cur | (1ULL << i), sz + 1);
        }
    };
    dfs(0, 0, 0);
    return best;
}

// SA attack on 2-KP T01-SQK (n = 7..13)
void sa_2kp_t01(mt19937_64& rng) {
    cout << "\n=== SA Attack on 2-KP T01-SQK (n=7..12) ===\n";
    for (int n = 7; n <= 12; ++n) {
        int half = n / 2;
        int max_min_t01 = 0, ce = 0;
        for (int restart = 0; restart < 25; ++restart) {
            int n1 = n / 2;
            // 2-acyclic: A1 = [0..n1-1], A2 = [n1..n-1]
            Digraph D(n);
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < n1; ++i)
                for (int j = i + 1; j < n1; ++j)
                    if (U(rng) < 0.3) D.add_arc(i, j);
            for (int i = n1; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (U(rng) < 0.3) D.add_arc(i, j);
            for (int i = 0; i < n1; ++i)
                for (int j = n1; j < n; ++j) {
                    if (U(rng) < 0.3) D.add_arc(i, j);
                    if (U(rng) < 0.3) D.add_arc(j, i);
                }
            for (int i = 0; i < n; ++i) if (D.in[i] == 0) {
                if (i < n1) D.add_arc(n1 + rng() % (n - n1), i);
                else D.add_arc(rng() % n1, i);
            }
            int cur_val = min_t01_qk_size(D, 0);
            if (cur_val > max_min_t01) max_min_t01 = cur_val;
            for (int step = 0; step < 300; ++step) {
                int u = rng() % n, w = rng() % n;
                if (u == w) continue;
                // Preserve 2-acyclic: inside A1 only u < w; inside A2 only u < w
                if ((u < n1 && w < n1 && u > w) || (u >= n1 && w >= n1 && u > w)) swap(u, w);
                Digraph D2 = D;
                if ((D2.out[u] >> w) & 1ULL) {
                    D2.out[u] &= ~(1ULL << w);
                    D2.in[w] &= ~(1ULL << u);
                } else {
                    D2.add_arc(u, w);
                }
                if (!D2.source_free()) continue;
                int nxt_val = min_t01_qk_size(D2, 0);
                if (nxt_val >= cur_val || U(rng) < 0.15) {
                    D = D2; cur_val = nxt_val;
                    if (cur_val > max_min_t01) max_min_t01 = cur_val;
                    if (cur_val > half) { ce++; break; }
                }
            }
        }
        cout << "  n=" << n << " (floor(n/2)=" << half << "): max_min_t01=" << max_min_t01 << " CE=" << ce << "\n";
    }
}

int main() {
    mt19937_64 rng(98765);
    test_2kp_minimal_comp(rng);
    sa_2kp_t01(rng);
    return 0;
}
