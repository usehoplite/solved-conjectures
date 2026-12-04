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
    bool sink_free() const { for (int i = 0; i < n; i++) if (!out[i]) return false; return true; }
    bool strongly_connected() const {
        for (int s = 0; s < n; s++) {
            u64 vis = (1ULL << s), q = vis;
            while (q) {
                int u = __builtin_ctzll(q); q &= q - 1;
                u64 nxt = out[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != all_mask()) return false;
        }
        return true;
    }
    u64 Nplus(u64 S) const { u64 r = 0; for (u64 m = S; m; m &= m - 1) r |= out[__builtin_ctzll(m)]; return r; }
    u64 NplusClosed(u64 S) const { return S | Nplus(S); }
    bool is_indep(u64 S) const { return (Nplus(S) & S) == 0; }
    bool is_qk(u64 S, u64 sub) const {
        if ((S & ~sub) != 0 || !is_indep(S)) return false;
        u64 c1 = NplusClosed(S) & sub;
        return ((c1 | Nplus(c1)) & sub) == sub;
    }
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
    bool has_ok(u64 sub, u64* out_k = nullptr) const {
        vector<u64> res; enum_oks_exact(sub, sub, sub, 0, res, 1);
        if (res.empty()) return false;
        if (out_k) *out_k = res[0];
        return true;
    }
    vector<u64> all_oks(u64 sub, int limit = 200) const {
        vector<u64> res; enum_oks_exact(sub, sub, sub, 0, res, limit); return res;
    }
    u64 find_any_qk(u64 sub) const {
        if (sub == 0) return 0;
        int v = __builtin_ctzll(sub);
        u64 Q2 = find_any_qk(sub & ~((1ULL << v) | out[v]));
        if (((in[v] | out[v]) & Q2) == 0) return Q2 | (1ULL << v);
        return Q2;
    }
    u64 okp_1cover_qk(u64 sub, u64 S) const {
        u64 rem = sub & ~(NplusClosed(S) & sub);
        u64 Qstar = find_any_qk(rem);
        u64 Srem = S & ~Nplus(Qstar);
        u64 Kp = 0; has_ok(Srem, &Kp);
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

bool check_thm32(const Digraph& D, u64 A1, u64 A2, u64 A3) {
    u64 tA1 = A1 | (A2 & ~D.Nplus(A1));
    u64 tA2 = A2 & D.Nplus(A1);
    u64 tA1p = tA1 | (A3 & ~D.Nplus(tA1));
    u64 A3p = A3 & D.Nplus(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.Nplus(W);
    u64 KU = 0; D.has_ok(U, &KU);
    u64 Wp = W & ~D.Nplus(KU);
    return D.has_ok(Wp);
}

bool check_corA1(const Digraph& D, u64 A1, u64 A2, u64 A3) {
    u64 V = D.all_mask();
    u64 tA1 = A1 | (A2 & ~D.Nplus(A1));
    u64 tA2 = A2 & D.Nplus(A1);
    u64 tA1p = tA1 | (A3 & ~D.Nplus(tA1));
    u64 A3p = A3 & D.Nplus(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.Nplus(W);
    u64 KU = 0; D.has_ok(U, &KU);
    u64 Wp = W & ~D.Nplus(KU);
    if (D.has_ok(Wp)) return true;
    u64 q1 = D.okp_1cover_qk(Wp, Wp & tA2);
    if (D.is_qk(KU | q1, V)) return true;
    u64 q2 = D.okp_1cover_qk(Wp, Wp & A3p);
    if (D.is_qk(KU | q2, V)) return true;
    return false;
}

bool check_upgAB(const Digraph& D, u64 A1, u64 A2, u64 A3) {
    u64 tA1 = A1 | (A2 & ~D.Nplus(A1));
    u64 tA2 = A2 & D.Nplus(A1);
    u64 tA1p = tA1 | (A3 & ~D.Nplus(tA1));
    u64 A3p = A3 & D.Nplus(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.Nplus(W);
    for (u64 KU : D.all_oks(U, 200)) {
        u64 Wp = W & ~D.Nplus(KU);
        if (D.has_ok(Wp)) return true;
        u64 c1 = D.NplusClosed(KU);
        u64 need = tA1p & ~(c1 | D.Nplus(c1));
        if (D.find_valid_QWp(Wp, need, Wp, 0)) return true;
    }
    return false;
}

int main() {
    mt19937_64 rng(2026120401ULL);
    vector<vector<int>> adj9 = {
        {1,2}, {3,4,6,8}, {1,3}, {0,6,8}, {2,3,5,6,7}, {0,3,6}, {8}, {0,1,6}, {0,2,4,5,7}
    };
    int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};

    bool found_sc18 = false;
    for (int trial = 0; trial < 2000 && !found_sc18; trial++) {
        Digraph D; D.clear(18);
        u64 C4[4]{}, R = (1ULL << 8);
        int col[18]{};
        for (int i = 0; i < 9; i++) {
            for (int j : adj9[i]) D.add_arc(i, j);
            col[i] = (i < 8) ? (i % 4) : 4;
            if (i < 8) C4[col[i]] |= (1ULL << i);
            int cp = (col[i] == 4) ? 0 : ((col[i] + 1) % 4);
            col[9 + i] = cp;
            D.add_arc(i, 9 + i);
            C4[cp] |= (1ULL << (9 + i));
        }
        for (int i = 0; i < 9; i++) {
            vector<int> cands;
            for (int j = 0; j < 9; j++) if (j != i && col[j] != col[9 + i]) cands.push_back(j);
            int j = cands[rng() % cands.size()];
            D.add_arc(9 + i, j);
        }
        if (!D.strongly_connected()) continue;
        int c6 = 0;
        for (int p = 0; p < 3; p++) {
            u64 B1 = C4[pairs[p][0]] | C4[pairs[p][1]];
            u64 B2 = C4[pairs[p][2]] | C4[pairs[p][3]];
            if (check_upgAB(D, B1, B2, R)) { c6++; break; }
            if (check_upgAB(D, B2, B1, R)) { c6++; break; }
        }
        if (c6 == 0) {
            found_sc18 = true;
            cout << "FOUND STRONGLY CONNECTED ORIENTED 4-col+1v n=18 with 0/6 Upgrade A+B!\n";
            for (int i = 0; i < 18; i++) {
                cout << "  " << i << " (c" << col[i] << "):";
                for (int j = 0; j < 18; j++) if (D.has_arc(i, j)) cout << " " << j;
                cout << "\n";
            }
        }
    }
    if (!found_sc18) cout << "No SC oriented D18 found in 2000 random trials.\n";

    cout << "\n=== Benchmark: Bipartite + Acyclic + IS (2 splits: (Bip,Acyc,IS) and (Acyc,Bip,IS)) ===\n";
    for (int n : {10, 12, 15}) {
        int tot = 0, pass_thm32 = 0, pass_corA1 = 0, pass_upgA_full = 0;
        for (int rep = 0; rep < 2000; rep++) {
            Digraph D; D.clear(n);
            int b1 = n / 5, b2 = n / 5, ac = (2 * n) / 5;
            u64 Bip = 0, Acyc = 0, IS = 0;
            for (int i = 0; i < b1 + b2; i++) Bip |= (1ULL << i);
            for (int i = b1 + b2; i < b1 + b2 + ac; i++) Acyc |= (1ULL << i);
            for (int i = b1 + b2 + ac; i < n; i++) IS |= (1ULL << i);

            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    bool in_b1_i = (i < b1), in_b1_j = (j < b1);
                    bool in_b2_i = (i >= b1 && i < b1 + b2), in_b2_j = (j >= b1 && j < b1 + b2);
                    bool in_ac_i = (i >= b1 + b2 && i < b1 + b2 + ac);
                    bool in_ac_j = (j >= b1 + b2 && j < b1 + b2 + ac);
                    bool in_is_i = (i >= b1 + b2 + ac), in_is_j = (j >= b1 + b2 + ac);
                    if ((in_b1_i && in_b1_j) || (in_b2_i && in_b2_j) || (in_is_i && in_is_j)) continue;
                    if (in_ac_i && in_ac_j) {
                        if (rng() % 100 < 60) D.add_arc(i, j);
                        continue;
                    }
                    int x = rng() % 100;
                    if (x < 35) D.add_arc(i, j);
                    else if (x < 70) D.add_arc(j, i);
                }
            }
            if (!D.source_free()) continue;
            tot++;
            bool t32 = check_thm32(D, Bip, Acyc, IS) || check_thm32(D, Acyc, Bip, IS);
            bool cA1 = t32 || check_corA1(D, Bip, Acyc, IS) || check_corA1(D, Acyc, Bip, IS);
            bool uA = cA1 || check_upgAB(D, Bip, Acyc, IS) || check_upgAB(D, Acyc, Bip, IS);
            pass_thm32 += t32;
            pass_corA1 += cA1;
            pass_upgA_full += uA;
        }
        cout << "Bip+Acyc+IS n=" << n << " (" << tot << " sf): Thm3.2=" << pass_thm32 << "/" << tot
             << " (" << fixed << setprecision(2) << 100.0 * pass_thm32 / tot << "%)"
             << "  CorA1=" << pass_corA1 << "/" << tot
             << " (" << 100.0 * pass_corA1 / tot << "%)"
             << "  UpgAB=" << pass_upgA_full << "/" << tot
             << " (" << 100.0 * pass_upgA_full / tot << "%)\n";
    }
    return 0;
}
