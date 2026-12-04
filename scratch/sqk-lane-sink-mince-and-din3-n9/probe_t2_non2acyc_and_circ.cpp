#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
};

bool is_sc(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) return false;
    vis = 1; q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.in[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == all;
}

bool is_2conn(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int skip = 0; skip < n; ++skip) {
        int start = (skip == 0 ? 1 : 0);
        uint32_t vis = (1u << start), q = (1u << start), forbid = (1u << skip);
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = (D.out[u] | D.in[u]) & ~vis & ~forbid; vis |= nxt; q |= nxt; }
        if ((vis | forbid) != all) return false;
    }
    return true;
}

bool is_acyclic_mask(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t sinks = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.out[v] & rem) == 0) sinks |= (1u << v);
        }
        if (!sinks) return false;
        rem ^= sinks;
    }
    return true;
}

bool is_2acyclic(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    if (n <= 13) {
        for (uint32_t A = 1; A < (1u << n); A += 2) {
            if (is_acyclic_mask(D, A) && is_acyclic_mask(D, all ^ A)) return true;
        }
        return false;
    }
    function<bool(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t A, uint32_t B) -> bool {
        if (idx == n) return true;
        uint32_t bit = (1u << idx);
        if (is_acyclic_mask(D, A | bit) && dfs(idx + 1, A | bit, B)) return true;
        if (is_acyclic_mask(D, B | bit) && dfs(idx + 1, A, B | bit)) return true;
        return false;
    };
    return dfs(1, 1u, 0u);
}

bool circulant_has_large_np_qk(const Digraph& D, int& best_np) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    best_np = 0;
    uint32_t Q0 = 1u;
    uint32_t forb0 = 1u | D.out[0] | D.in[0];
    uint32_t n1_0 = D.out[0];
    int need = (n + 1) / 2;
    bool found = false;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t forb, uint32_t n1) {
        if (found) return;
        if (idx == n) {
            uint32_t cov = Q | n1;
            int np_sz = __builtin_popcount(cov);
            if (np_sz <= best_np && np_sz < need) return;
            uint32_t n2 = 0;
            for (uint32_t m = n1; m; m &= m - 1) n2 |= D.out[__builtin_ctz(m)];
            if ((cov | n2) == all) {
                if (np_sz > best_np) best_np = np_sz;
                if (np_sz >= need) found = true;
            }
            return;
        }
        if (!((forb >> idx) & 1u)) {
            dfs(idx + 1, Q | (1u << idx), forb | (1u << idx) | D.out[idx] | D.in[idx], n1 | D.out[idx]);
        }
        if (!found) dfs(idx + 1, Q, forb, n1);
    };
    dfs(1, Q0, forb0, n1_0);
    return found;
}

vector<uint32_t> get_all_qks(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<uint32_t> res;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t forbidden, uint32_t n1) {
        if (idx == n) {
            uint32_t cov = Q | n1;
            uint32_t n2 = 0;
            for (uint32_t m = n1; m; m &= m - 1) n2 |= D.out[__builtin_ctz(m)];
            if ((cov | n2) == all) res.push_back(Q);
            return;
        }
        dfs(idx + 1, Q, forbidden, n1);
        if (!((forbidden >> idx) & 1u)) {
            dfs(idx + 1, Q | (1u << idx), forbidden | (1u << idx) | D.out[idx] | D.in[idx], n1 | D.out[idx]);
        }
    };
    dfs(0, 0, 0, 0);
    return res;
}

int main() {
    cout << "=== 1. Non-2-acyclic 3-regular oriented SC circulants (n=7..18) ===\n";
    for (int n = 7; n <= 18; ++n) {
        int total = 0, non2 = 0, fail_large_np = 0;
        vector<tuple<int,int,int>> non2_list;
        for (int a = 1; a < n; ++a) {
            if (2*a == n) continue;
            for (int b = a + 1; b < n; ++b) {
                if (2*b == n || a + b == n) continue;
                for (int c = b + 1; c < n; ++c) {
                    if (2*c == n || a + c == n || b + c == n) continue;
                    if (__gcd(__gcd(a, b), __gcd(c, n)) != 1) continue;
                    Digraph D(n);
                    for (int i = 0; i < n; ++i) {
                        D.add_arc(i, (i + a) % n);
                        D.add_arc(i, (i + b) % n);
                        D.add_arc(i, (i + c) % n);
                    }
                    total++;
                    if (n <= 16) {
                        if (!is_2acyclic(D)) {
                            non2++;
                            if (non2_list.size() < 5) non2_list.push_back({a,b,c});
                        }
                    }
                    int best_np = 0;
                    if (!circulant_has_large_np_qk(D, best_np)) fail_large_np++;
                }
            }
        }
        cout << "  n=" << n << ": total=" << total;
        if (n <= 16) cout << ", non2acyc=" << non2;
        cout << ", fail(|N^+[Q]|>=n/2)=" << fail_large_np;
        if (!non2_list.empty()) {
            cout << " ex:";
            for (auto [a,b,c] : non2_list) cout << " {" << a << "," << b << "," << c << "}";
        }
        cout << "\n";
    }

    cout << "\n=== 2. Searching NON-2-ACYCLIC 2-conn SC Delta^- <= 3 digraphs on n=9, 10 ===\n";
    mt19937 rng(777);
    for (int n : {9, 10}) {
        int found_non2 = 0;
        int min_good_gen = 1e9, min_good_pure = 1e9;
        int min_l2_bad_cnt = 0, all_min_l2_bad_cnt = 0;
        int vcrit_cnt = 0;
        Digraph worst;
        for (int t = 0; t < 30000; ++t) {
            Digraph D(n);
            bool ok = true;
            vector<int> cand(n);
            iota(cand.begin(), cand.end(), 0);
            for (int v = 0; v < n; ++v) {
                shuffle(cand.begin(), cand.end(), rng);
                int added = 0;
                for (int u : cand) {
                    if (u == v || ((D.out[v] >> u) & 1u)) continue;
                    D.add_arc(u, v);
                    if (++added == 3) break;
                }
                if (added < 3) { ok = false; break; }
            }
            if (!ok || !is_sc(D) || !is_2conn(D)) continue;
            if (is_2acyclic(D)) continue;
            found_non2++;
            bool vcrit = true;
            for (int v = 0; v < n; ++v) {
                Digraph Dv(n - 1);
                for (int i = 0, ii = 0; i < n; ++i) {
                    if (i == v) continue;
                    for (int j = 0, jj = 0; j < n; ++j) {
                        if (j == v) continue;
                        if ((D.out[i] >> j) & 1u) Dv.add_arc(ii, jj);
                        jj++;
                    }
                    ii++;
                }
                if (!is_2acyclic(Dv)) { vcrit = false; break; }
            }
            if (vcrit) vcrit_cnt++;

            uint32_t all = (1u << n) - 1;
            auto qks = get_all_qks(D);
            int m = (int)qks.size();
            vector<uint32_t> np(m);
            vector<int> l2sz(m);
            int min_l2 = n + 1;
            for (int i = 0; i < m; ++i) {
                uint32_t c = qks[i];
                for (uint32_t x = qks[i]; x; x &= x - 1) c |= D.out[__builtin_ctz(x)];
                np[i] = c;
                l2sz[i] = n - __builtin_popcount(c);
                min_l2 = min(min_l2, l2sz[i]);
            }
            int gg = 0, gp = 0, ml2_b = 0, ml2_t = 0;
            for (int i = 0; i < m; ++i) {
                uint32_t L2 = all ^ np[i];
                bool g1 = false, g2 = false;
                for (int j = 0; j < m; ++j) {
                    if ((qks[i] & qks[j]) == 0 && (np[i] | np[j]) == all) {
                        g1 = true;
                        uint32_t K2 = qks[j] & L2;
                        uint32_t npK2 = K2;
                        for (uint32_t x = K2; x; x &= x - 1) npK2 |= D.out[__builtin_ctz(x)];
                        if ((L2 & ~npK2) == 0) { g2 = true; break; }
                    }
                }
                if (g1) gg++;
                if (g2) gp++;
                if (l2sz[i] == min_l2) { ml2_t++; if (!g1) ml2_b++; }
            }
            if (gg < min_good_gen) { min_good_gen = gg; worst = D; }
            min_good_pure = min(min_good_pure, gp);
            if (ml2_b > 0) min_l2_bad_cnt++;
            if (ml2_b == ml2_t) all_min_l2_bad_cnt++;
        }
        cout << "  n=" << n << ": found " << found_non2 << " non-2-acyc (vcrit=" << vcrit_cnt << ")"
             << " | min_good_gen=" << min_good_gen
             << " min_good_pure=" << min_good_pure
             << " | min_l2_bad(any/all)=" << min_l2_bad_cnt << "/" << all_min_l2_bad_cnt << "\n";
        if (found_non2 > 0) {
            cout << "    worst non-2-acyc out=[";
            for (int i = 0; i < n; ++i) cout << worst.out[i] << (i+1<n?",":"");
            cout << "]\n";
        }
    }
    return 0;
}
