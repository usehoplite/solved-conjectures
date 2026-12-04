#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    u64 out[64]{}, in[64]{};
    u64 all_mask() const { return n == 64 ? ~0ULL : ((1ULL << n) - 1ULL); }
    void clear(int n_) { n = n_; memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1ULL << v); in[v] |= (1ULL << u); }
    void rem_arc(int u, int v) { out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool source_free() const { for (int i = 0; i < n; i++) if (!in[i]) return false; return true; }
    u64 Nplus(u64 S) const { u64 r = 0; for (u64 m = S; m; m &= m - 1) r |= out[__builtin_ctzll(m)]; return r; }
    u64 Nminus(u64 S) const { u64 r = 0; for (u64 m = S; m; m &= m - 1) r |= in[__builtin_ctzll(m)]; return r; }
    u64 NplusClosed(u64 S) const { return S | Nplus(S); }
    u64 Nplus2Closed(u64 S) const { return NplusClosed(NplusClosed(S)); }
    bool is_indep(u64 S) const { return (Nplus(S) & S) == 0; }
    bool is_qk(u64 S, u64 sub) const {
        if ((S & ~sub) != 0 || !is_indep(S)) return false;
        u64 c1 = NplusClosed(S) & sub;
        return ((c1 | Nplus(c1)) & sub) == sub;
    }
    void enum_oks_exact(u64 sub, u64 uncov, u64 avail, u64 cur, vector<u64>& res, int limit = 100) const {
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
    bool has_ok(u64 sub, u64* out_k = nullptr) const {
        vector<u64> res; enum_oks_exact(sub, sub, sub, 0, res, 1);
        if (res.empty()) return false;
        if (out_k) *out_k = res[0];
        return true;
    }
    vector<u64> all_oks(u64 sub, int limit = 100) const {
        vector<u64> res; enum_oks_exact(sub, sub, sub, 0, res, limit); return res;
    }
    u64 find_any_qk(u64 sub) const {
        if (sub == 0) return 0;
        int v = __builtin_ctzll(sub);
        u64 Q2 = find_any_qk(sub & ~((1ULL << v) | out[v]));
        if (((in[v] | out[v]) & Q2) == 0) return Q2 | (1ULL << v);
        return Q2;
    }
    // OKP-Prescribed-1-Cover QK Lemma (Lane 78 Thm 1.1):
    // Given H = D[sub] and S <= sub with H[S] OKP, returns Q in Q(H) with S <= N+_H[Q]
    u64 okp_1cover_qk(u64 sub, u64 S) const {
        u64 rem = sub & ~(NplusClosed(S) & sub);
        u64 Qstar = find_any_qk(rem);
        u64 Srem = S & ~Nplus(Qstar);
        u64 Kp = 0;
        has_ok(Srem, &Kp);
        return Qstar | Kp;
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

// Upgrade D: For a split (A1, A2, A3), take KU in OK(U), take QWp = okp_1cover_qk(Wp, Wp & tA2) (or any QK of Wp),
// compute M = tA1' \ N+2[KU U QWp]. If M has no arcs to KU U QWp, add K_M = OK(M) to Q1!
// Then check if Q2 = QY U K_{B1'} (disjoint from Q1, where B1_new = tA1' \ (KU U K_M)) is a valid QK of D!
pair<bool, bool> check_upgD(const Digraph& D, u64 A1, u64 A2, u64 A3) {
    u64 V = D.all_mask();
    u64 tA1 = A1 | (A2 & ~D.Nplus(A1));
    u64 tA2 = A2 & D.Nplus(A1);
    u64 tA1p = tA1 | (A3 & ~D.Nplus(tA1));
    u64 A3p = A3 & D.Nplus(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.Nplus(W);
    u64 KU = 0; D.has_ok(U, &KU);
    u64 Wp = W & ~D.Nplus(KU);
    u64 QWp = 0;
    if (!D.has_ok(Wp, &QWp)) {
        QWp = D.okp_1cover_qk(Wp, Wp & tA2);
    }
    u64 Q1_base = KU | QWp;
    u64 M = tA1p & ~D.Nplus2Closed(Q1_base);
    // Check if M_free = M \ N-(Q1_base) allows K_M
    if ((D.Nplus(M) & Q1_base) != 0) return {false, false};
    u64 KM = 0;
    if (!D.has_ok(M, &KM)) return {false, false};
    u64 Q1 = Q1_base | KM;
    if (!D.is_qk(Q1, V)) return {false, false};

    // Now try building Q2 disjoint from Q1:
    // B1 = tA1p \ (KU | KM)
    // Wait: every vertex in Q1 \ QWp = KU | KM:
    //   - KU has in-neighbor in tA1p \ KU. What if its ONLY in-neighbor in tA1p \ KU is in KM?
    //     Impossible! Because KM <= M, and M has NO arcs to Q1_base >= KU!
    //   - KM has in-neighbor in W! Wait: if KM's in-neighbor is in Wp \ N+[QWp], is it in N+[Q2]?
    // Let's check Q2 = QY U K_{B1'} where Y = W \ N+(B1) (still disjoint from QWp? Wait: B1 is smaller than tA1p\KU, so Y could overlap Wp!)
    // Better: just exclude Q1 from D and check if D - Q1 has a QK that 2-dominates D, OR test standard Q2 = QY U K_{B1'}!
    u64 B1 = tA1p & ~Q1;
    // Wait: to keep Y disjoint from QWp, we can set Y = (W \ QWp) \ N+(B1) and see if QY U K_{B1'} is a QK of D!
    u64 Y = (W & ~QWp) & ~D.Nplus(B1);
    // Exclude N-(QWp) & Y? No, Q2 doesn't need to be independent from Q1, only disjoint!
    u64 QY = D.find_any_qk(Y);
    u64 B1p = B1 & ~D.Nplus(QY);
    u64 KB1p = 0; D.has_ok(B1p, &KB1p);
    u64 Q2 = QY | KB1p;
    if ((Q1 & Q2) == 0 && D.is_qk(Q2, V)) {
        bool pc = ((D.NplusClosed(Q1) | D.NplusClosed(Q2)) == V);
        return {true, pc};
    }
    return {false, false};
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
    int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};

    cout << "=== D18 (4-col+1v) Upgrade D on 6 standard splits ===\n";
    int d_qk = 0, d_pc = 0;
    for (int p = 0; p < 3; p++) {
        u64 B1 = C4[pairs[p][0]] | C4[pairs[p][1]];
        u64 B2 = C4[pairs[p][2]] | C4[pairs[p][3]];
        auto [q1, pc1] = check_upgD(D18, B1, B2, R);
        auto [q2, pc2] = check_upgD(D18, B2, B1, R);
        d_qk += q1 + q2; d_pc += pc1 + pc2;
    }
    cout << "D18 upgD: disj_qk=" << d_qk << "/6, disj_pc=" << d_pc << "/6\n";

    cout << "\n=== D18 breakdown of 18 splits (which 6 passed upgAB?) ===\n";
    auto check_upgAB = [&](u64 A1, u64 A2, u64 A3) {
        u64 tA1 = A1 | (A2 & ~D18.Nplus(A1));
        u64 tA2 = A2 & D18.Nplus(A1);
        u64 tA1p = tA1 | (A3 & ~D18.Nplus(tA1));
        u64 A3p = A3 & D18.Nplus(tA1);
        u64 W = tA2 | A3p;
        u64 U = tA1p & ~D18.Nplus(W);
        for (u64 KU : D18.all_oks(U, 100)) {
            u64 Wp = W & ~D18.Nplus(KU);
            if (D18.has_ok(Wp)) return 2; // Thm 3.2!
            u64 c1 = D18.NplusClosed(KU);
            u64 need = tA1p & ~(c1 | D18.Nplus(c1));
            if (D18.find_valid_QWp(Wp, need, Wp, 0)) return 1; // Upg A!
        }
        return 0;
    };
    int t_r3=0, t_r2=0, t_r1=0;
    for (int p = 0; p < 3; p++) {
        u64 B1 = C4[pairs[p][0]] | C4[pairs[p][1]];
        u64 B2 = C4[pairs[p][2]] | C4[pairs[p][3]];
        t_r3 += (check_upgAB(B1, B2, R) > 0) + (check_upgAB(B2, B1, R) > 0);
        t_r2 += (check_upgAB(B1, R, B2) > 0) + (check_upgAB(B2, R, B1) > 0);
        t_r1 += (check_upgAB(R, B1, B2) > 0) + (check_upgAB(R, B2, B1) > 0);
    }
    cout << "D18 upgAB: r in A3: " << t_r3 << "/6, r in A2: " << t_r2 << "/6, r in A1: " << t_r1 << "/6\n";

    // Check D20 with Upgrade D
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
    int d20_qk = 0, d20_pc = 0;
    for (int r = 0; r < 5; r++) {
        int o[4], k = 0;
        for (int i = 0; i < 5; i++) if (i != r) o[k++] = i;
        for (int p = 0; p < 3; p++) {
            u64 B1 = C5[o[pairs[p][0]]] | C5[o[pairs[p][1]]];
            u64 B2 = C5[o[pairs[p][2]]] | C5[o[pairs[p][3]]];
            auto [q1, pc1] = check_upgD(D20, B1, B2, C5[r]);
            auto [q2, pc2] = check_upgD(D20, B2, B1, C5[r]);
            d20_qk += q1 + q2; d20_pc += pc1 + pc2;
        }
    }
    cout << "D20 upgD: disj_qk=" << d20_qk << "/30, disj_pc=" << d20_pc << "/30\n";
    return 0;
}
