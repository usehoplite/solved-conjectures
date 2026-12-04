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
    bool is_is(uint64_t mask) const {
        uint64_t m = mask;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            if (out[u] & mask) return false;
        }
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
    bool is_qk(uint64_t mask) const {
        if (!is_is(mask)) return false;
        uint64_t full = (1ULL << n) - 1;
        return nplus_closed(nplus_closed(mask)) == full;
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

void enum_qks_dfs(const Digraph& D, int idx, uint64_t cur, uint64_t banned, vector<uint64_t>& qks) {
    if (idx == D.n) {
        if (D.is_qk(cur)) qks.push_back(cur);
        return;
    }
    enum_qks_dfs(D, idx + 1, cur, banned, qks);
    if (!(banned & (1ULL << idx))) {
        enum_qks_dfs(D, idx + 1, cur | (1ULL << idx), banned | D.out[idx] | D.in[idx] | (1ULL << idx), qks);
    }
}

uint64_t out_of_set(const Digraph& D, uint64_t S) {
    uint64_t res = 0, m = S;
    while (m) {
        int u = __builtin_ctzll(m);
        m &= m - 1;
        res |= D.out[u];
    }
    return res;
}

int test_2okp1v_algo(const Digraph& D, uint64_t A1, uint64_t A2, int r) {
    uint64_t rbit = 1ULL << r;
    uint64_t nplusA1 = out_of_set(D, A1);
    uint64_t tA1 = A1 | (A2 & ~nplusA1);
    uint64_t tA2 = A2 & nplusA1;
    if ((D.in[r] & tA1) == 0 || (D.in[r] & tA2) == 0) return 0; // 2-KP!
    uint64_t W = tA2 | rbit;
    uint64_t U = tA1 & ~out_of_set(D, W);
    uint64_t KU = D.find_ok_subset(U);
    if (KU == ~0ULL) return -99;
    if (out_of_set(D, KU) & rbit) return 1; // Case 1: proved!
    uint64_t Wp = W & ~out_of_set(D, KU);
    uint64_t KWp = D.find_ok_subset(Wp);
    if (KWp != ~0ULL) return 2; // Subcase 2a: proved!
    return 3; // Subcase 2b!
}

int main() {
    mt19937 rng(777);

    cout << "=== 1. Test 2-Acyclic + 1v: Subcase 2b frequency & both-orders check ===\n";
    int total_sf = 0, c_2kp = 0, c_case1 = 0, c_2a = 0, c_2b = 0;
    int both_2b = 0, q2_no_partner = 0, q2_no_pc_partner = 0;
    for (int n = 7; n <= 12; n++) {
        int a1 = (n - 1) / 2;
        int r = n - 1;
        uint64_t A1 = (1ULL << a1) - 1;
        uint64_t A2 = ((1ULL << (r - a1)) - 1) << a1;
        for (int t = 0; t < 2000; t++) {
            Digraph D(n);
            int p = 35 + (rng() % 55);
            for (int i = 0; i < a1; i++)
                for (int j = i + 1; j < a1; j++)
                    if ((int)(rng() % 100) < p) D.add_arc(i, j);
            for (int i = a1; i < r; i++)
                for (int j = i + 1; j < r; j++)
                    if ((int)(rng() % 100) < p) D.add_arc(i, j);
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    bool s1 = (i < a1 && j < a1);
                    bool s2 = (i >= a1 && i < r && j >= a1 && j < r);
                    if (s1 || s2) continue;
                    if ((int)(rng() % 100) < p) {
                        if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
                }
            }
            if (!D.source_free()) continue;
            total_sf++;
            int res1 = test_2okp1v_algo(D, A1, A2, r);
            if (res1 == 0) c_2kp++;
            else if (res1 == 1) c_case1++;
            else if (res1 == 2) c_2a++;
            else if (res1 == 3) {
                c_2b++;
                int res2 = test_2okp1v_algo(D, A2, A1, r);
                if (res2 == 3) {
                    both_2b++;
                    uint64_t nplusA1 = out_of_set(D, A1);
                    uint64_t tA1 = A1 | (A2 & ~nplusA1);
                    uint64_t tA2 = A2 & nplusA1;
                    uint64_t W = tA2 | (1ULL << r);
                    uint64_t U = tA1 & ~out_of_set(D, W);
                    uint64_t KU = D.find_ok_subset(U);
                    uint64_t B1 = tA1 & ~KU;
                    uint64_t Y = W & ~out_of_set(D, B1);
                    uint64_t KY = D.find_ok_subset(Y);
                    uint64_t B1p = B1 & ~out_of_set(D, KY);
                    uint64_t KB1p = D.find_ok_subset(B1p);
                    uint64_t Q2 = KY | KB1p;
                    vector<uint64_t> qks;
                    enum_qks_dfs(D, 0, 0, 0, qks);
                    uint64_t full = (1ULL << n) - 1;
                    uint64_t covQ2 = D.nplus_closed(Q2);
                    bool has_p = false, has_pc = false;
                    for (auto q : qks) {
                        if ((q & Q2) == 0) {
                            has_p = true;
                            if ((D.nplus_closed(q) | covQ2) == full) has_pc = true;
                        }
                    }
                    if (!has_p) q2_no_partner++;
                    if (!has_pc) q2_no_pc_partner++;
                }
            }
        }
    }
    cout << "total_sf=" << total_sf << " 2kp=" << c_2kp << " case1=" << c_case1
         << " 2a=" << c_2a << " 2b=" << c_2b << " both_2b=" << both_2b
         << " | on both_2b: q2_no_partner=" << q2_no_partner
         << " q2_no_pc_partner=" << q2_no_pc_partner << "\n";

    cout << "\n=== 2. Check 4-Colorable + 1v: Test all 6 ordered bipartite splits of (C0,C1,C2,C3) ===\n";
    int total_4c = 0, closed_by_6way_2okp1v = 0, all6_in_2b = 0;
    int pairs[6][4] = {
        {0,1, 2,3}, {2,3, 0,1},
        {0,2, 1,3}, {1,3, 0,2},
        {0,3, 1,2}, {1,2, 0,3}
    };
    for (int n : {9, 10, 11, 12}) {
        int tot_n = 0, fail_n = 0;
        for (int t = 0; t < 4000; t++) {
            Digraph D(n);
            vector<int> col(n);
            for (int i = 0; i < n - 1; i++) col[i] = i % 4;
            col[n - 1] = 4;
            int r = n - 1;
            int p = 45 + (rng() % 50);
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    if (col[i] == col[j]) continue;
                    if ((int)(rng() % 100) < p) {
                        if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
                }
            }
            if (!D.source_free()) continue;
            tot_n++; total_4c++;
            uint64_t C[4] = {};
            for (int i = 0; i < r; i++) C[col[i]] |= (1ULL << i);
            bool closed = false;
            for (int s = 0; s < 6; s++) {
                uint64_t A1 = C[pairs[s][0]] | C[pairs[s][1]];
                uint64_t A2 = C[pairs[s][2]] | C[pairs[s][3]];
                int res = test_2okp1v_algo(D, A1, A2, r);
                if (res != 3) { closed = true; break; }
            }
            if (closed) closed_by_6way_2okp1v++;
            else { fail_n++; all6_in_2b++; }
        }
        cout << "n=" << n << ": 4col+1v tested=" << tot_n << " all6_in_2b=" << fail_n << "\n";
    }
    cout << "TOTAL 4col+1v: " << closed_by_6way_2okp1v << "/" << total_4c
         << " closed by 6-way 2-OKP+1v theorem! (all6_in_2b=" << all6_in_2b << ")\n";
    return 0;
}
