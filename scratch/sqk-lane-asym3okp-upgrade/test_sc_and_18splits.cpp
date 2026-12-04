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

bool check_upgAB(const Digraph& D, u64 A1, u64 A2, u64 A3, bool any_KU = true) {
    u64 tA1 = A1 | (A2 & ~D.Nplus(A1));
    u64 tA2 = A2 & D.Nplus(A1);
    u64 tA1p = tA1 | (A3 & ~D.Nplus(tA1));
    u64 A3p = A3 & D.Nplus(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.Nplus(W);
    auto KUs = any_KU ? D.all_oks(U, 100) : D.all_oks(U, 1);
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
    int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};

    // 1. D18_digon: D9 + digon i <-> p_i
    {
        Digraph D; D.clear(18);
        u64 C4[4]{}, R = (1ULL << 8);
        for (int i = 0; i < 9; i++) {
            for (int j : adj9[i]) D.add_arc(i, j);
            int ci = (i < 8) ? (i % 4) : 4;
            if (i < 8) C4[ci] |= (1ULL << i);
            int cp = (ci == 4) ? 0 : ((ci + 1) % 4);
            D.add_arc(i, 9 + i);
            D.add_arc(9 + i, i);
            C4[cp] |= (1ULL << (9 + i));
        }
        int c6 = 0, c18 = 0;
        for (int p = 0; p < 3; p++) {
            u64 B1 = C4[pairs[p][0]] | C4[pairs[p][1]];
            u64 B2 = C4[pairs[p][2]] | C4[pairs[p][3]];
            c6 += check_upgAB(D, B1, B2, R) + check_upgAB(D, B2, B1, R);
            c18 += check_upgAB(D, B1, B2, R) + check_upgAB(D, B2, B1, R)
                 + check_upgAB(D, B1, R, B2) + check_upgAB(D, B2, R, B1)
                 + check_upgAB(D, R, B1, B2) + check_upgAB(D, R, B2, B1);
        }
        cout << "D18_digon (SC=" << D.strongly_connected() << "): upgAB 6-splits=" << c6 << "/6, 18-splits=" << c18 << "/18\n";
    }

    // 2. D27_ori: D9 + oriented 3-cycle i -> p_i -> q_i -> i
    {
        Digraph D; D.clear(27);
        u64 C4[4]{}, R = (1ULL << 8);
        for (int i = 0; i < 9; i++) {
            for (int j : adj9[i]) D.add_arc(i, j);
            int ci = (i < 8) ? (i % 4) : 4;
            if (i < 8) C4[ci] |= (1ULL << i);
            int cp = (ci == 4) ? 0 : ((ci + 1) % 4);
            int cq = (ci == 4) ? 1 : ((ci + 2) % 4);
            D.add_arc(i, 9 + i);
            D.add_arc(9 + i, 18 + i);
            D.add_arc(18 + i, i);
            C4[cp] |= (1ULL << (9 + i));
            C4[cq] |= (1ULL << (18 + i));
        }
        int c6 = 0, c18 = 0;
        for (int p = 0; p < 3; p++) {
            u64 B1 = C4[pairs[p][0]] | C4[pairs[p][1]];
            u64 B2 = C4[pairs[p][2]] | C4[pairs[p][3]];
            c6 += check_upgAB(D, B1, B2, R) + check_upgAB(D, B2, B1, R);
            c18 += check_upgAB(D, B1, B2, R) + check_upgAB(D, B2, B1, R)
                 + check_upgAB(D, B1, R, B2) + check_upgAB(D, B2, R, B1)
                 + check_upgAB(D, R, B1, B2) + check_upgAB(D, R, B2, B1);
        }
        cout << "D27_ori (SC=" << D.strongly_connected() << "): upgAB 6-splits=" << c6 << "/6, 18-splits=" << c18 << "/18\n";
    }

    // 3. SA attacking ALL 18 SPLITS of Thm 3.2 (and Upgrade A) on 4-col+1v (n=9,10,11,12)
    mt19937_64 rng(555666777ULL);
    for (int n : {9, 10, 11, 12}) {
        u64 C[4]{}, R = (1ULL << (n - 1));
        int col[64]{};
        for (int i = 0; i < n - 1; i++) { col[i] = i % 4; C[i % 4] |= (1ULL << i); }
        col[n - 1] = 4;
        vector<array<u64,3>> sp18;
        for (int p = 0; p < 3; p++) {
            u64 B1 = C[pairs[p][0]] | C[pairs[p][1]];
            u64 B2 = C[pairs[p][2]] | C[pairs[p][3]];
            sp18.push_back({B1, B2, R}); sp18.push_back({B2, B1, R});
            sp18.push_back({B1, R, B2}); sp18.push_back({B2, R, B1});
            sp18.push_back({R, B1, B2}); sp18.push_back({R, B2, B1});
        }
        vector<pair<int,int>> pairs_allowed;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (col[i] != col[j]) pairs_allowed.push_back({i, j});

        auto score = [&](const Digraph& D) -> int {
            if (!D.source_free()) return 1000;
            int cnt = 0;
            for (auto& s : sp18) {
                u64 tA1 = s[0] | (s[1] & ~D.Nplus(s[0]));
                u64 tA2 = s[1] & D.Nplus(s[0]);
                u64 tA1p = tA1 | (s[2] & ~D.Nplus(tA1));
                u64 A3p = s[2] & D.Nplus(tA1);
                u64 W = tA2 | A3p;
                u64 U = tA1p & ~D.Nplus(W);
                u64 KU = 0; D.has_ok(U, &KU);
                u64 Wp = W & ~D.Nplus(KU);
                if (D.has_ok(Wp)) cnt++;
            }
            return cnt;
        };

        int best = 999; Digraph bestD;
        for (int rep = 0; rep < 100; rep++) {
            Digraph D; D.clear(n);
            for (auto [u, v] : pairs_allowed) {
                int x = rng() % 3;
                if (x == 0) D.add_arc(u, v); else if (x == 1) D.add_arc(v, u);
            }
            for (int i = 0; i < n; i++) if (!D.in[i]) {
                int j = (i + 1) % n; while (col[j] == col[i]) j = (j + 1) % n;
                D.add_arc(j, i);
            }
            int cur = score(D);
            if (cur < best) { best = cur; bestD = D; }
            if (best == 0) break;
            double T = 1.5;
            for (int st = 0; st < 3000; st++) {
                auto [u, v] = pairs_allowed[rng() % pairs_allowed.size()];
                bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                int ch = rng() % 3;
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (ch == 0) D.add_arc(u, v); else if (ch == 1) D.add_arc(v, u);
                int ns = score(D);
                if (ns <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp(-(ns - cur) / T)) {
                    cur = ns;
                    if (cur < best) { best = cur; bestD = D; if (best == 0) break; }
                } else {
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                }
                T *= 0.999;
            }
            if (best == 0) break;
        }
        int upgA_cnt = 0;
        for (auto& s : sp18) upgA_cnt += check_upgAB(bestD, s[0], s[1], s[2], false);
        cout << "4col+1v ori n=" << n << ": min Thm3.2 on ALL 18 splits = " << best << "/18 (upgA on it = " << upgA_cnt << "/18)\n";
    }
    return 0;
}
