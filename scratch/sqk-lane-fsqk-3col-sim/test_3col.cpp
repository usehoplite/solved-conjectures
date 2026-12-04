#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32];
    u32 in[32];
    int col[32];
    u32 cmask[3];
    u32 all_mask;

    void init(int n_, const vector<int>& c) {
        n = n_;
        all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = c[i]; }
        cmask[0] = cmask[1] = cmask[2] = 0;
        for (int i = 0; i < n; ++i) cmask[col[i]] |= (1u << i);
    }
    void add_arc(int u, int v) {
        if (u == v || col[u] == col[v]) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void toggle_arc(int u, int v) {
        if (u == v || col[u] == col[v]) return;
        out[u] ^= (1u << v);
        in[v] ^= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 Nplus(u32 S) const {
        u32 res = 0;
        for (u32 m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    u32 Nplus_closed(u32 S) const { return S | Nplus(S); }
    bool is_indep(u32 S) const { return (Nplus(S) & S) == 0; }
    bool is_qk(u32 S) const {
        if (!is_indep(S)) return false;
        u32 d1 = Nplus_closed(S);
        u32 d2 = d1 | Nplus(d1);
        return d2 == all_mask;
    }
    // Bipartite kernel maximizing X-part on induced subgraph X | Y
    u32 bip_kernel_max(u32 X, u32 Y) const {
        u32 A = X, B = 0;
        while (true) {
            u32 newB = Y & ~Nplus(A);
            u32 newA = A & ~Nplus(newB);
            if (newA == A && newB == B) break;
            A = newA; B = newB;
        }
        return A | B;
    }
};

// Build canonical families:
// F1 (6 QKs): K^{max C_i}(D[C_i u C_j]) for ordered (i, j)
// F2 (6 QKs): R_{i,j} = K u (C_i \ N^+(K)) where K = K^{max C_j}(D - N^+[C_i])
void get_canonical_qks(const Digraph& D, vector<u32>& F1, vector<u32>& F2) {
    F1.clear(); F2.clear();
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            if (i == j) continue;
            int k = 3 - i - j;
            u32 q1 = D.bip_kernel_max(D.cmask[i], D.cmask[j]);
            assert(D.is_qk(q1));
            F1.push_back(q1);

            u32 rem = D.all_mask & ~D.Nplus_closed(D.cmask[i]);
            u32 X = rem & D.cmask[j];
            u32 Y = rem & D.cmask[k];
            u32 K = D.bip_kernel_max(X, Y);
            u32 q2 = K | (D.cmask[i] & ~D.Nplus(K));
            assert(D.is_qk(q2));
            F2.push_back(q2);
        }
    }
}

bool has_disjoint_pair(const vector<u32>& Q) {
    int m = (int)Q.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((Q[i] & Q[j]) == 0) return true;
    return false;
}

int min_pair_intersection(const vector<u32>& Q) {
    int best = 1e9;
    int m = (int)Q.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            best = min(best, __builtin_popcount(Q[i] & Q[j]));
    return best;
}

bool has_qk_avoiding_rec(const Digraph& D, u32 Q, u32 dom1, u32 avail) {
    u32 dom2 = dom1 | D.Nplus(dom1);
    if (dom2 == D.all_mask) return true;
    u32 uncov = D.all_mask & ~dom2;
    int best_v = -1;
    u32 best_cands = 0;
    int best_cnt = 1e9;
    for (u32 m = uncov; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        u32 reach = (1u << v) | D.in[v];
        for (u32 w = D.in[v]; w; w &= w - 1) reach |= D.in[__builtin_ctz(w)];
        u32 cands = reach & avail;
        int cnt = __builtin_popcount(cands);
        if (cnt == 0) return false;
        if (cnt < best_cnt) {
            best_cnt = cnt;
            best_v = v;
            best_cands = cands;
            if (cnt == 1) break;
        }
    }
    for (u32 c = best_cands; c; c &= c - 1) {
        int u = __builtin_ctz(c);
        u32 nQ = Q | (1u << u);
        u32 ndom1 = dom1 | (1u << u) | D.out[u];
        u32 navail = avail & ~((1u << u) | D.out[u] | D.in[u]);
        if (has_qk_avoiding_rec(D, nQ, ndom1, navail)) return true;
    }
    return false;
}

bool has_any_disjoint_qk_from_list(const Digraph& D, const vector<u32>& Qlist) {
    for (u32 q : Qlist) {
        if (has_qk_avoiding_rec(D, 0, 0, D.all_mask & ~q)) return true;
    }
    return false;
}

bool has_two_disjoint_qks_full(const Digraph& D, vector<u32>& all_qks, int limit = 50000) {
    all_qks.clear();
    function<void(u32, u32, u32)> dfs = [&](u32 Q, u32 dom1, u32 avail) {
        if ((int)all_qks.size() >= limit) return;
        u32 dom2 = dom1 | D.Nplus(dom1);
        if (dom2 == D.all_mask) {
            all_qks.push_back(Q);
            return;
        }
        u32 uncov = D.all_mask & ~dom2;
        int best_v = -1;
        u32 best_cands = 0;
        int best_cnt = 1e9;
        for (u32 m = uncov; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            u32 reach = (1u << v) | D.in[v];
            for (u32 w = D.in[v]; w; w &= w - 1) reach |= D.in[__builtin_ctz(w)];
            u32 cands = reach & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_v = v;
                best_cands = cands;
                if (cnt == 1) break;
            }
        }
        u32 cur_avail = avail;
        for (u32 c = best_cands; c; c &= c - 1) {
            int u = __builtin_ctz(c);
            dfs(Q | (1u << u), dom1 | (1u << u) | D.out[u],
                cur_avail & ~((1u << u) | D.out[u] | D.in[u]));
            cur_avail &= ~(1u << u);
        }
    };
    dfs(0, 0, D.all_mask);
    return has_disjoint_pair(all_qks);
}

Digraph random_3col_sf(int n, double p, bool oriented, mt19937& rng) {
    vector<int> c(n);
    for (int i = 0; i < n; ++i) c[i] = i % 3;
    Digraph D;
    D.init(n, c);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (c[i] == c[j]) continue;
            if (oriented) {
                if (U(rng) < p) {
                    if (U(rng) < 0.5) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            } else {
                if (U(rng) < p) D.add_arc(i, j);
                if (U(rng) < p) D.add_arc(j, i);
            }
        }
    }
    for (int v = 0; v < n; ++v) {
        if (D.in[v] == 0) {
            vector<int> cands;
            for (int u = 0; u < n; ++u)
                if (c[u] != c[v] && (!oriented || !D.has_arc(v, u))) cands.push_back(u);
            if (cands.empty()) {
                for (int u = 0; u < n; ++u) if (c[u] != c[v]) cands.push_back(u);
                int u = cands[rng() % cands.size()];
                if (oriented && D.has_arc(v, u)) D.toggle_arc(v, u);
                D.add_arc(u, v);
            } else {
                int u = cands[rng() % cands.size()];
                D.add_arc(u, v);
            }
        }
    }
    return D;
}

void run_sa(int n, bool oriented, int restarts, int steps, int mode, mt19937& rng) {
    int hits_no_F1 = 0, hits_no_F2 = 0, hits_no_F12 = 0, hits_no_full = 0;
    int best_min_inter = 0;
    Digraph best_D;
    bool have_best = false;

    for (int r = 0; r < restarts; ++r) {
        double p = 0.25 + 0.5 * ((double)(r % 5) / 4.0);
        Digraph D = random_3col_sf(n, p, oriented, rng);
        vector<u32> F1, F2, F12;
        auto eval = [&](const Digraph& G) -> int {
            get_canonical_qks(G, F1, F2);
            F12 = F1;
            F12.insert(F12.end(), F2.begin(), F2.end());
            if (mode == 0) return min_pair_intersection(F12);
            if (mode == 1) return min_pair_intersection(F2);
            return min_pair_intersection(F1);
        };
        int cur = eval(D);
        for (int s = 0; s < steps; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.col[u] == D.col[v]) continue;
            bool rev_was = false;
            if (oriented) {
                if (D.has_arc(u, v)) {
                    D.toggle_arc(u, v);
                    if (!D.is_source_free()) { D.toggle_arc(u, v); continue; }
                } else if (D.has_arc(v, u)) {
                    D.toggle_arc(v, u);
                    D.add_arc(u, v);
                    rev_was = true;
                    if (!D.is_source_free()) { D.toggle_arc(u, v); D.add_arc(v, u); continue; }
                } else {
                    D.add_arc(u, v);
                }
            } else {
                D.toggle_arc(u, v);
                if (!D.is_source_free()) { D.toggle_arc(u, v); continue; }
            }
            int nxt = eval(D);
            double temp = 0.4 * (1.0 - (double)s / steps) + 0.02;
            uniform_real_distribution<double> U(0.0, 1.0);
            if (nxt >= cur || U(rng) < exp((nxt - cur) / temp)) {
                cur = nxt;
                if (cur > best_min_inter) {
                    best_min_inter = cur;
                    best_D = D;
                    have_best = true;
                }
            } else {
                if (oriented) {
                    if (rev_was) { D.toggle_arc(u, v); D.add_arc(v, u); }
                    else D.toggle_arc(u, v);
                } else {
                    D.toggle_arc(u, v);
                }
            }
        }
        get_canonical_qks(D, F1, F2);
        F12 = F1; F12.insert(F12.end(), F2.begin(), F2.end());
        if (!has_disjoint_pair(F1)) hits_no_F1++;
        if (!has_disjoint_pair(F2)) hits_no_F2++;
        if (!has_disjoint_pair(F12)) {
            hits_no_F12++;
            if (!has_any_disjoint_qk_from_list(D, F12)) {
                vector<u32> all_qks;
                if (!has_two_disjoint_qks_full(D, all_qks)) {
                    hits_no_full++;
                    cout << "!!! FOUND 3-COL NO-DISJOINT-QKS (FULL) n=" << n
                         << " oriented=" << oriented << " |Q|=" << all_qks.size() << "\n";
                    for (int i = 0; i < n; ++i) {
                        cout << "  v=" << i << " (c=" << D.col[i] << ") ->";
                        for (int j = 0; j < n; ++j) if (D.has_arc(i, j)) cout << " " << j;
                        cout << "\n";
                    }
                }
            }
        }
    }
    cout << "[mode=" << mode << " n=" << n << " ori=" << oriented << "] "
         << "best_min_inter=" << best_min_inter
         << " no_F1=" << hits_no_F1 << "/" << restarts
         << " no_F2=" << hits_no_F2 << "/" << restarts
         << " no_F12=" << hits_no_F12 << "/" << restarts
         << " no_full=" << hits_no_full << "/" << restarts << "\n";
    if (have_best && best_min_inter > 0 && mode == 0) {
        cout << "  Sample no-F12 digraph (n=" << best_D.n << ", min_inter=" << best_min_inter << "):\n";
        for (int i = 0; i < best_D.n; ++i) {
            cout << "    " << i << "(c" << best_D.col[i] << "):";
            for (int j = 0; j < best_D.n; ++j) if (best_D.has_arc(i, j)) cout << " " << j;
            cout << "\n";
        }
    }
}

int main() {
    mt19937 rng(42);
    for (int n : {9, 12, 15, 18}) {
        for (bool ori : {true, false}) {
            run_sa(n, ori, 40, 4000, 0, rng);
        }
    }
    return 0;
}
