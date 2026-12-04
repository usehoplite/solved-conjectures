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
    bool find_valid_QWp(u64 Wp, u64 need_from_Wp, u64 avail, u64 cur, u64* out_q = nullptr) const {
        u64 c1_wp = NplusClosed(cur) & Wp;
        if (((c1_wp | Nplus(c1_wp)) & Wp) == Wp) {
            u64 c1_all = NplusClosed(cur);
            if ((need_from_Wp & ~(c1_all | Nplus(c1_all))) == 0) {
                if (out_q) *out_q = cur;
                return true;
            }
        }
        u64 max_c1_wp = NplusClosed(cur | avail) & Wp;
        if (((max_c1_wp | Nplus(max_c1_wp)) & Wp) != Wp) return false;
        u64 max_c1_all = NplusClosed(cur | avail);
        if ((need_from_Wp & ~(max_c1_all | Nplus(max_c1_all))) != 0) return false;
        if (avail == 0) return false;
        int v = __builtin_ctzll(avail);
        u64 rem = avail & ~(1ULL << v);
        if (find_valid_QWp(Wp, need_from_Wp, rem & ~(out[v] | in[v]), cur | (1ULL << v), out_q)) return true;
        if (find_valid_QWp(Wp, need_from_Wp, rem, cur, out_q)) return true;
        return false;
    }
};

struct Res { bool thm32, corA1_qk, corA1_pc, upgA_qk, upgA_pc; };

Res eval_split(const Digraph& D, u64 A1, u64 A2, u64 A3) {
    Res r{false, false, false, false, false};
    u64 V = D.all_mask();
    u64 tA1 = A1 | (A2 & ~D.Nplus(A1));
    u64 tA2 = A2 & D.Nplus(A1);
    u64 tA1p = tA1 | (A3 & ~D.Nplus(tA1));
    u64 A3p = A3 & D.Nplus(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.Nplus(W);
    u64 KU = 0; D.has_ok(U, &KU);
    u64 Wp = W & ~D.Nplus(KU);
    if (D.has_ok(Wp)) {
        return {true, true, true, true, true};
    }
    u64 B1 = tA1p & ~KU;
    u64 Y = W & ~D.Nplus(B1);
    u64 QY = D.find_any_qk(Y);
    u64 B1p = B1 & ~D.Nplus(QY);
    u64 KB1p = 0; D.has_ok(B1p, &KB1p);
    u64 Q2 = QY | KB1p;
    u64 cov2 = D.NplusClosed(Q2);

    u64 q1 = D.okp_1cover_qk(Wp, Wp & tA2);
    if (D.is_qk(KU | q1, V)) {
        r.corA1_qk = r.upgA_qk = true;
        if ((D.NplusClosed(KU | q1) | cov2) == V) r.corA1_pc = r.upgA_pc = true;
    }
    u64 q2 = D.okp_1cover_qk(Wp, Wp & A3p);
    if (D.is_qk(KU | q2, V)) {
        r.corA1_qk = r.upgA_qk = true;
        if ((D.NplusClosed(KU | q2) | cov2) == V) r.corA1_pc = r.upgA_pc = true;
    }
    if (!r.upgA_qk) {
        u64 c1 = D.NplusClosed(KU);
        u64 need = tA1p & ~(c1 | D.Nplus(c1));
        u64 qf = 0;
        if (D.find_valid_QWp(Wp, need, Wp, 0, &qf)) {
            r.upgA_qk = true;
            if ((D.NplusClosed(KU | qf) | cov2) == V) r.upgA_pc = true;
        }
    }
    return r;
}

bool check_upgAB(const Digraph& D, u64 A1, u64 A2, u64 A3) {
    u64 tA1 = A1 | (A2 & ~D.Nplus(A1));
    u64 tA2 = A2 & D.Nplus(A1);
    u64 tA1p = tA1 | (A3 & ~D.Nplus(tA1));
    u64 A3p = A3 & D.Nplus(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.Nplus(W);
    for (u64 KU : D.all_oks(U, 100)) {
        u64 Wp = W & ~D.Nplus(KU);
        if (D.has_ok(Wp)) return true;
        u64 c1 = D.NplusClosed(KU);
        u64 need = tA1p & ~(c1 | D.Nplus(c1));
        if (D.find_valid_QWp(Wp, need, Wp, 0)) return true;
    }
    return false;
}

int main() {
    mt19937_64 rng(2026120499ULL);
    int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};

    vector<vector<int>> adj9 = {
        {1,2}, {3,4,6,8}, {1,3}, {0,6,8}, {2,3,5,6,7}, {0,3,6}, {8}, {0,1,6}, {0,2,4,5,7}
    };
    {
        bool found = false;
        for (int rep = 0; rep < 5000 && !found; rep++) {
            Digraph D; D.clear(18);
            u64 C4[4]{}, R = (1ULL << 8);
            int col[18]{};
            for (int i = 0; i < 9; i++) {
                for (int j : adj9[i]) D.add_arc(i, j);
                col[i] = (i < 8) ? (i % 4) : 4;
                if (i < 8) C4[col[i]] |= (1ULL << i);
                vector<int> cands;
                for (int c = 0; c < 4; c++) if (c != col[i]) cands.push_back(c);
                int cp = cands[rng() % cands.size()];
                col[9 + i] = cp;
                D.add_arc(i, 9 + i);
                D.add_arc(9 + i, i);
                C4[cp] |= (1ULL << (9 + i));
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
                found = true;
                cout << "FOUND SC DIGON D18_digon with 0/6 Upgrade A+B! colors of 9..17:";
                for (int i = 9; i < 18; i++) cout << " " << col[i];
                cout << "\n";
                int c18 = 0;
                for (int p = 0; p < 3; p++) {
                    u64 B1 = C4[pairs[p][0]] | C4[pairs[p][1]];
                    u64 B2 = C4[pairs[p][2]] | C4[pairs[p][3]];
                    c18 += check_upgAB(D, B1, B2, R) + check_upgAB(D, B2, B1, R)
                         + check_upgAB(D, B1, R, B2) + check_upgAB(D, B2, R, B1)
                         + check_upgAB(D, R, B1, B2) + check_upgAB(D, R, B2, B1);
                }
                cout << "  18-splits = " << c18 << "/18\n";
            }
        }
        if (!found) cout << "No 0/6 SC D18_digon found in 5000 colorings.\n";
    }

    {
        int n = 10;
        u64 C[4]{}, R = (1ULL << 9);
        int col[10]{};
        for (int i = 0; i < 9; i++) { col[i] = i % 4; C[i % 4] |= (1ULL << i); }
        col[9] = 4;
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
        for (int rep = 0; rep < 120 && best > 0; rep++) {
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
            double T = 1.5;
            for (int st = 0; st < 3000 && best > 0; st++) {
                auto [u, v] = pairs_allowed[rng() % pairs_allowed.size()];
                bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                int ch = rng() % 3;
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (ch == 0) D.add_arc(u, v); else if (ch == 1) D.add_arc(v, u);
                int ns = score(D);
                if (ns <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp(-(ns - cur) / T)) {
                    cur = ns;
                    if (cur < best) { best = cur; bestD = D; }
                } else {
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u);
                }
                T *= 0.999;
            }
        }
        cout << "\nFound n=10 4-col+1v Thm3.2 best=" << best << "/18\n";
        if (best == 0) {
            int cB = 0, cA_qk = 0, cA_pc = 0;
            for (auto& s : sp18) {
                auto r = eval_split(bestD, s[0], s[1], s[2]);
                cA_qk += r.upgA_qk; cA_pc += r.upgA_pc;
                u64 tA1 = s[0] | (s[1] & ~bestD.Nplus(s[0]));
                u64 tA2 = s[1] & bestD.Nplus(s[0]);
                u64 tA1p = tA1 | (s[2] & ~bestD.Nplus(tA1));
                u64 A3p = s[2] & bestD.Nplus(tA1);
                u64 W = tA2 | A3p;
                u64 U = tA1p & ~bestD.Nplus(W);
                bool okB = false;
                for (u64 KU : bestD.all_oks(U, 100)) if (bestD.has_ok(W & ~bestD.Nplus(KU))) { okB = true; break; }
                cB += okB;
            }
            cout << "  W10_4col1_0of18: upgB=" << cB << "/18, upgA_qk=" << cA_qk << "/18, upgA_pc=" << cA_pc << "/18\n";
            for (int i = 0; i < 10; i++) {
                cout << "  " << i << ":";
                for (int j = 0; j < 10; j++) if (bestD.has_arc(i, j)) cout << " " << j;
                cout << "\n";
            }
        }
    }

    cout << "\n=== Large-scale Bip+Acyc+IS Benchmark (ori & digons, 2 splits) ===\n";
    for (int dig : {0, 1}) {
        for (int n : {10, 12, 15, 18}) {
            int tot = 0, p32 = 0, pCorA1_qk = 0, pCorA1_pc = 0, pUpgA_qk = 0, pUpgA_pc = 0;
            for (int rep = 0; rep < 2000; rep++) {
                Digraph D; D.clear(n);
                int b1 = n / 5, b2 = n / 5, ac = (2 * n) / 5;
                u64 Bip = 0, Acyc = 0, IS = 0;
                for (int i = 0; i < b1 + b2; i++) Bip |= (1ULL << i);
                for (int i = b1 + b2; i < b1 + b2 + ac; i++) Acyc |= (1ULL << i);
                for (int i = b1 + b2 + ac; i < n; i++) IS |= (1ULL << i);
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        bool b1i = (i < b1), b1j = (j < b1);
                        bool b2i = (i >= b1 && i < b1 + b2), b2j = (j >= b1 && j < b1 + b2);
                        bool aci = (i >= b1 + b2 && i < b1 + b2 + ac), acj = (j >= b1 + b2 && j < b1 + b2 + ac);
                        bool isi = (i >= b1 + b2 + ac), isj = (j >= b1 + b2 + ac);
                        if ((b1i && b1j) || (b2i && b2j) || (isi && isj)) continue;
                        if (aci && acj) { if (rng() % 100 < 60) D.add_arc(i, j); continue; }
                        int x = rng() % 100;
                        if (!dig) {
                            if (x < 35) D.add_arc(i, j);
                            else if (x < 70) D.add_arc(j, i);
                        } else {
                            if (x < 30) D.add_arc(i, j);
                            else if (x < 60) D.add_arc(j, i);
                            else if (x < 75) { D.add_arc(i, j); D.add_arc(j, i); }
                        }
                    }
                }
                if (!D.source_free()) continue;
                tot++;
                Res r1 = eval_split(D, Bip, Acyc, IS);
                Res r2 = eval_split(D, Acyc, Bip, IS);
                p32 += (r1.thm32 || r2.thm32);
                pCorA1_qk += (r1.corA1_qk || r2.corA1_qk);
                pCorA1_pc += (r1.corA1_pc || r2.corA1_pc);
                pUpgA_qk += (r1.upgA_qk || r2.upgA_qk);
                pUpgA_pc += (r1.upgA_pc || r2.upgA_pc);
            }
            cout << "Bip+Acyc+IS n=" << n << (dig?" dig":" ori") << " (" << tot << " sf): "
                 << "Thm3.2=" << p32 << "/" << tot
                 << " CorA1_qk=" << pCorA1_qk << "/" << tot
                 << " CorA1_pc=" << pCorA1_pc << "/" << tot
                 << " UpgA_qk=" << pUpgA_qk << "/" << tot
                 << " UpgA_pc=" << pUpgA_pc << "/" << tot << "\n";
        }
    }
    return 0;
}
