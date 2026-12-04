#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    uint64_t nplus_closed(uint64_t mask) const {
        uint64_t res = mask, m = mask;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            res |= out[u];
        }
        return res;
    }
    uint64_t find_ok_subset(uint64_t S) const {
        vector<int> vs;
        for (int i = 0; i < n; i++) if (S & (1ULL << i)) vs.push_back(i);
        int m = (int)vs.size();
        uint64_t ans = ~0ULL;
        function<bool(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t cur, uint64_t ban) {
            if (idx == m) {
                if ((nplus_closed(cur) & S) == S) { ans = cur; return true; }
                return false;
            }
            int v = vs[idx];
            if (!(ban & (1ULL << v))) {
                if (dfs(idx + 1, cur | (1ULL << v), ban | out[v] | in[v] | (1ULL << v))) return true;
            }
            return dfs(idx + 1, cur, ban);
        };
        dfs(0, 0, 0);
        return ans;
    }
};

uint64_t out_of_set(const Digraph& D, uint64_t S) {
    uint64_t res = 0, m = S;
    while (m) {
        int u = __builtin_ctzll(m);
        m &= m - 1;
        res |= D.out[u];
    }
    return res;
}

// Returns true if split (A1, A2) succeeds via 2-KP, Case 1, or Subcase 2a
bool split_succeeds(const Digraph& D, uint64_t A1, uint64_t A2, int r) {
    uint64_t rbit = 1ULL << r;
    uint64_t nplusA1 = out_of_set(D, A1);
    uint64_t tA1 = A1 | (A2 & ~nplusA1);
    uint64_t tA2 = A2 & nplusA1;
    if ((D.in[r] & tA1) == 0 || (D.in[r] & tA2) == 0) return true; // 2-KP!
    uint64_t W = tA2 | rbit;
    uint64_t U = tA1 & ~out_of_set(D, W);
    uint64_t KU = D.find_ok_subset(U);
    if (out_of_set(D, KU) & rbit) return true; // Case 1!
    uint64_t Wp = W & ~out_of_set(D, KU);
    if (D.find_ok_subset(Wp) != ~0ULL) return true; // Subcase 2a!
    return false; // Subcase 2b!
}

int count_good_splits(const Digraph& D, const uint64_t C[4], int r) {
    static const int pairs[6][4] = {
        {0,1, 2,3}, {2,3, 0,1},
        {0,2, 1,3}, {1,3, 0,2},
        {0,3, 1,2}, {1,2, 0,3}
    };
    int good = 0;
    for (int s = 0; s < 6; s++) {
        uint64_t A1 = C[pairs[s][0]] | C[pairs[s][1]];
        uint64_t A2 = C[pairs[s][2]] | C[pairs[s][3]];
        if (split_succeeds(D, A1, A2, r)) good++;
    }
    return good;
}

// Also check ALL out-kernels K_U of U!
bool split_succeeds_all_KU(const Digraph& D, uint64_t A1, uint64_t A2, int r) {
    uint64_t rbit = 1ULL << r;
    uint64_t nplusA1 = out_of_set(D, A1);
    uint64_t tA1 = A1 | (A2 & ~nplusA1);
    uint64_t tA2 = A2 & nplusA1;
    if ((D.in[r] & tA1) == 0 || (D.in[r] & tA2) == 0) return true;
    uint64_t W = tA2 | rbit;
    uint64_t U = tA1 & ~out_of_set(D, W);
    // Enumerate all out-kernels of U
    vector<int> vs;
    for (int i = 0; i < D.n; i++) if (U & (1ULL << i)) vs.push_back(i);
    int m = (int)vs.size();
    bool ok = false;
    function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t cur, uint64_t ban) {
        if (ok) return;
        if (idx == m) {
            if ((D.nplus_closed(cur) & U) == U) {
                if (out_of_set(D, cur) & rbit) { ok = true; return; }
                uint64_t Wp = W & ~out_of_set(D, cur);
                if (D.find_ok_subset(Wp) != ~0ULL) { ok = true; return; }
            }
            return;
        }
        int v = vs[idx];
        if (!(ban & (1ULL << v))) {
            dfs(idx + 1, cur | (1ULL << v), ban | D.out[v] | D.in[v] | (1ULL << v));
        }
        dfs(idx + 1, cur, ban);
    };
    dfs(0, 0, 0);
    return ok;
}

int main() {
    mt19937 rng(999);
    for (int digons : {0, 1}) {
        cout << (digons ? "=== DIGONS ===\n" : "=== ORIENTED ===\n");
        for (int n = 7; n <= 13; n++) {
            int r = n - 1;
            vector<int> col(n);
            uint64_t C[4] = {};
            for (int i = 0; i < r; i++) { col[i] = i % 4; C[col[i]] |= (1ULL << i); }
            col[r] = 4;
            int best = 7;
            Digraph bestD;
            for (int rep = 0; rep < 40; rep++) {
                Digraph D(n);
                int p = 60 + (rng() % 35);
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (col[i] == col[j]) continue;
                        if (digons) {
                            if ((int)(rng() % 100) < p) D.add_arc(i, j);
                            if ((int)(rng() % 100) < p) D.add_arc(j, i);
                        } else {
                            if ((int)(rng() % 100) < p) {
                                if (rng() & 1) D.add_arc(i, j);
                                else D.add_arc(j, i);
                            }
                        }
                    }
                }
                if (!D.source_free()) continue;
                int cur = count_good_splits(D, C, r);
                if (cur < best) { best = cur; bestD = D; if (best == 0) break; }
                double temp = 1.5;
                for (int st = 0; st < 600; st++) {
                    temp *= 0.995;
                    int u = rng() % n, v = rng() % n;
                    if (u == v || col[u] == col[v]) continue;
                    Digraph D2 = D;
                    if (digons) {
                        if (D2.has_arc(u, v)) D2.del_arc(u, v);
                        else D2.add_arc(u, v);
                    } else {
                        int state = D2.has_arc(u, v) ? 1 : (D2.has_arc(v, u) ? 2 : 0);
                        int nstate = (state + 1 + (rng() % 2)) % 3;
                        D2.del_arc(u, v); D2.del_arc(v, u);
                        if (nstate == 1) D2.add_arc(u, v);
                        else if (nstate == 2) D2.add_arc(v, u);
                    }
                    if (!D2.source_free()) continue;
                    int nxt = count_good_splits(D2, C, r);
                    if (nxt <= cur || exp(-(nxt - cur) / max(0.05, temp)) > (double)(rng() % 10000) / 10000.0) {
                        D = D2; cur = nxt;
                        if (cur < best) { best = cur; bestD = D; if (best == 0) break; }
                    }
                }
                if (best == 0) break;
            }
            cout << "n=" << n << ": min_good_splits=" << best << "/6";
            if (best == 0) {
                // Check if all_KU also fails!
                static const int pairs[6][4] = {
                    {0,1, 2,3}, {2,3, 0,1},
                    {0,2, 1,3}, {1,3, 0,2},
                    {0,3, 1,2}, {1,2, 0,3}
                };
                int good_all = 0;
                for (int s = 0; s < 6; s++) {
                    if (split_succeeds_all_KU(bestD, C[pairs[s][0]] | C[pairs[s][1]], C[pairs[s][2]] | C[pairs[s][3]], r))
                        good_all++;
                }
                cout << " (all_KU_good=" << good_all << "/6)";
            }
            cout << "\n";
            if (best == 0 && n <= 10) {
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << " (c" << col[i] << ") -> [";
                    for (int j = 0; j < n; j++) if (bestD.has_arc(i, j)) cout << j << ",";
                    cout << "]\n";
                }
            }
        }
    }
    return 0;
}
