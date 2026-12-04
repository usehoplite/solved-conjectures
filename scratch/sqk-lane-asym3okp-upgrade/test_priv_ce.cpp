#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    u64 out[64]{}, in[64]{};
    u64 all_mask() const { return n == 64 ? ~0ULL : ((1ULL << n) - 1ULL); }
    void clear(int n_) { n = n_; memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1ULL << v); in[v] |= (1ULL << u); }
    bool source_free() const { for (int i = 0; i < n; i++) if (!in[i]) return false; return true; }
    u64 Nplus(u64 S) const { u64 r = 0; for (u64 m = S; m; m &= m - 1) r |= out[__builtin_ctzll(m)]; return r; }
    u64 NplusClosed(u64 S) const { return S | Nplus(S); }
    void enum_oks_exact(u64 sub, u64 uncov, u64 avail, u64 cur, vector<u64>& res, int limit = 200) const {
        if ((int)res.size() >= limit) return;
        if (uncov == 0) { res.push_back(cur); return; }
        int best_cnt = 999; u64 best_cands = 0;
        for (u64 m = uncov; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            u64 cands = ((1ULL << v) | in[v]) & avail;
            int cnt = __builtin_popcountll(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
        }
        for (u64 m = best_cands; m; m &= m - 1) {
            int u = __builtin_ctzll(m);
            enum_oks_exact(sub, uncov & ~((1ULL << u) | out[u]), avail & ~((1ULL << u) | out[u] | in[u]), cur | (1ULL << u), res, limit);
            if ((int)res.size() >= limit) return;
        }
    }
    bool has_ok(u64 sub) const {
        vector<u64> res; enum_oks_exact(sub, sub, sub, 0, res, 1);
        return !res.empty();
    }
    vector<u64> all_oks(u64 sub, int limit = 200) const {
        vector<u64> res; enum_oks_exact(sub, sub, sub, 0, res, limit); return res;
    }
    bool find_valid_QWp(u64 Wp, u64 need_from_Wp, u64 avail, u64 cur) const {
        u64 c1_wp = NplusClosed(cur) & Wp;
        if (((c1_wp | Nplus(c1_wp)) & Wp) == Wp) {
            u64 c1_all = NplusClosed(cur);
            if ((need_from_Wp & ~(c1_all | Nplus(c1_all))) == 0) return true;
        }
        u64 max_c1_wp = NplusClosed(cur | avail) & Wp;
        if (((max_c1_wp | Nplus(max_c1_wp)) & Wp) != Wp) return false;
        u64 max_c1_all = NplusClosed(cur | avail);
        if ((need_from_Wp & ~(max_c1_all | Nplus(max_c1_all))) != 0) return false;
        if (avail == 0) return false;
        int v = __builtin_ctzll(avail);
        u64 rem = avail & ~(1ULL << v);
        if (find_valid_QWp(Wp, need_from_Wp, rem & ~(out[v] | in[v]), cur | (1ULL << v))) return true;
        if (find_valid_QWp(Wp, need_from_Wp, rem, cur)) return true;
        return false;
    }
};

bool check_upgAB(const Digraph& D, u64 A1, u64 A2, u64 A3) {
    u64 tA1 = A1 | (A2 & ~D.Nplus(A1));
    u64 tA2 = A2 & D.Nplus(A1);
    u64 tA1p = tA1 | (A3 & ~D.Nplus(tA1));
    u64 A3p = A3 & D.Nplus(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.Nplus(W);
    auto KUs = D.all_oks(U, 200);
    for (u64 KU : KUs) {
        u64 Wp = W & ~D.Nplus(KU);
        if (D.has_ok(Wp)) return true;
        u64 c1 = D.NplusClosed(KU);
        u64 need = tA1p & ~(c1 | D.Nplus(c1));
        if (D.find_valid_QWp(Wp, need, Wp, 0)) return true;
    }
    return false;
}

int main() {
    vector<vector<int>> adj9 = {
        {1,2}, {3,4,6,8}, {1,3}, {0,6,8}, {2,3,5,6,7}, {0,3,6}, {8}, {0,1,6}, {0,2,4,5,7}
    };
    Digraph D18; D18.clear(18);
    u64 C4[4]{}, R = (1ULL << 8);
    for (int i = 0; i < 9; i++) {
        for (int j : adj9[i]) D18.add_arc(i, j);
        int ci = (i < 8) ? (i % 4) : 4;
        if (i < 8) C4[ci] |= (1ULL << i);
        int cp = (ci == 4) ? 0 : ((ci + 1) % 4);
        D18.add_arc(i, 9 + i);
        C4[cp] |= (1ULL << (9 + i));
    }
    cout << "D18 (4-col+1v) source_free=" << D18.source_free() << "\n";
    int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
    int c6 = 0, c18 = 0;
    for (int p = 0; p < 3; p++) {
        u64 B1 = C4[pairs[p][0]] | C4[pairs[p][1]];
        u64 B2 = C4[pairs[p][2]] | C4[pairs[p][3]];
        c6 += check_upgAB(D18, B1, B2, R);
        c6 += check_upgAB(D18, B2, B1, R);
        c18 += check_upgAB(D18, B1, B2, R);
        c18 += check_upgAB(D18, B2, B1, R);
        c18 += check_upgAB(D18, B1, R, B2);
        c18 += check_upgAB(D18, B2, R, B1);
        c18 += check_upgAB(D18, R, B1, B2);
        c18 += check_upgAB(D18, R, B2, B1);
    }
    cout << "D18: upgAB on 6 splits = " << c6 << "/6, on all 18 splits = " << c18 << "/18\n";

    for (int mask = 1; mask < (1 << 9); mask++) {
        if (__builtin_popcount(mask) > 5) continue;
        int n = 9 + __builtin_popcount(mask);
        Digraph Dm; Dm.clear(n);
        u64 Cm[4]{};
        for (int i = 0; i < 9; i++) {
            for (int j : adj9[i]) Dm.add_arc(i, j);
            if (i < 8) Cm[i % 4] |= (1ULL << i);
        }
        int nxt = 9;
        for (int i = 0; i < 9; i++) if ((mask >> i) & 1) {
            int ci = (i < 8) ? (i % 4) : 4;
            int cp = (ci == 4) ? 0 : ((ci + 1) % 4);
            Dm.add_arc(i, nxt);
            Cm[cp] |= (1ULL << nxt);
            nxt++;
        }
        int cnt = 0;
        for (int p = 0; p < 3; p++) {
            u64 B1 = Cm[pairs[p][0]] | Cm[pairs[p][1]];
            u64 B2 = Cm[pairs[p][2]] | Cm[pairs[p][3]];
            if (check_upgAB(Dm, B1, B2, R)) { cnt++; break; }
            if (check_upgAB(Dm, B2, B1, R)) { cnt++; break; }
        }
        if (cnt == 0) {
            cout << "FOUND smaller 0/6 CE for Upgrade A+B at n=" << n << " (priv_mask=" << mask << ")\n";
            break;
        }
    }

    vector<vector<int>> adj10 = {
        {2,4,6}, {0,2,5,7}, {5,9}, {1,2,4}, {1,7,8}, {3,9}, {4,7}, {0,8,9}, {0,6}, {0,1,3,8}
    };
    Digraph D20; D20.clear(20);
    u64 C5[5]{};
    for (int i = 0; i < 10; i++) {
        for (int j : adj10[i]) D20.add_arc(i, j);
        C5[i % 5] |= (1ULL << i);
        D20.add_arc(i, 10 + i);
        C5[(i + 1) % 5] |= (1ULL << (10 + i));
    }
    int c30 = 0;
    for (int r = 0; r < 5; r++) {
        int o[4], k = 0;
        for (int i = 0; i < 5; i++) if (i != r) o[k++] = i;
        for (int p = 0; p < 3; p++) {
            u64 B1 = C5[o[pairs[p][0]]] | C5[o[pairs[p][1]]];
            u64 B2 = C5[o[pairs[p][2]]] | C5[o[pairs[p][3]]];
            c30 += check_upgAB(D20, B1, B2, C5[r]);
            c30 += check_upgAB(D20, B2, B1, C5[r]);
        }
    }
    cout << "D20 (5-col) source_free=" << D20.source_free() << ", upgAB on 30 splits = " << c30 << "/30\n";
    return 0;
}
