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

string mask_str(u64 m, int n) {
    string s = "{";
    bool first = true;
    for (int i = 0; i < n; i++) if ((m >> i) & 1ULL) {
        if (!first) s += ",";
        s += to_string(i);
        first = false;
    }
    return s + "}";
}

bool check_upgA_qk(const Digraph& D, u64 A1, u64 A2, u64 A3, bool any_KU = false) {
    u64 tA1 = A1 | (A2 & ~D.Nplus(A1));
    u64 tA2 = A2 & D.Nplus(A1);
    u64 tA1p = tA1 | (A3 & ~D.Nplus(tA1));
    u64 A3p = A3 & D.Nplus(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.Nplus(W);
    vector<u64> KUs = any_KU ? D.all_oks(U, 100) : D.all_oks(U, 1);
    for (u64 KU : KUs) {
        u64 Wp = W & ~D.Nplus(KU);
        if (D.has_ok(Wp)) return true;
        u64 c1 = D.NplusClosed(KU);
        u64 need = tA1p & ~(c1 | D.Nplus(c1));
        if (D.find_valid_QWp(Wp, need, Wp, 0)) return true;
    }
    return false;
}

vector<array<u64,3>> splits_4col1(const u64 C[4], u64 R) {
    vector<array<u64,3>> res;
    int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
    for (int p = 0; p < 3; p++) {
        u64 B1 = C[pairs[p][0]] | C[pairs[p][1]];
        u64 B2 = C[pairs[p][2]] | C[pairs[p][3]];
        res.push_back({B1, B2, R});
        res.push_back({B2, B1, R});
    }
    return res;
}

int main() {
    mt19937_64 rng(424242);

    vector<vector<int>> shapes = {
        {2,2,2,2},   // n=9
        {3,2,2,2},   // n=10
        {3,3,2,2},   // n=11
        {3,3,3,2},   // n=12
        {3,3,3,3},   // n=13
        {4,3,3,3},   // n=14
        {3,3,2,1},   // n=10 unbalanced
        {4,2,2,1},   // n=10 unbalanced
        {4,3,2,1},   // n=11 unbalanced
    };

    for (auto& sh : shapes) {
        int n = sh[0] + sh[1] + sh[2] + sh[3] + 1;
        u64 C[4]{};
        int col[64]{};
        int idx = 0;
        for (int c = 0; c < 4; c++)
            for (int k = 0; k < sh[c]; k++) { col[idx] = c; C[c] |= (1ULL << idx); idx++; }
        col[n - 1] = 4; u64 R = 1ULL << (n - 1);
        auto sp = splits_4col1(C, R);

        vector<pair<int,int>> pairs_allowed;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (col[i] != col[j]) pairs_allowed.push_back({i, j});

        auto score = [&](const Digraph& D) -> int {
            if (!D.source_free()) return 1000;
            int cnt = 0;
            for (auto& s : sp) if (check_upgA_qk(D, s[0], s[1], s[2], false)) cnt++;
            return cnt;
        };

        int best = 999; Digraph bestD;
        int restarts = (n <= 11) ? 150 : 60;
        int steps = (n <= 11) ? 4000 : 2500;
        for (int r = 0; r < restarts; r++) {
            Digraph D; D.clear(n);
            for (auto [u, v] : pairs_allowed) {
                int x = rng() % 3;
                if (x == 0) D.add_arc(u, v);
                else if (x == 1) D.add_arc(v, u);
            }
            for (int i = 0; i < n; i++) if (!D.in[i]) {
                int j = (i + 1) % n; while (col[j] == col[i]) j = (j + 1) % n;
                D.add_arc(j, i);
            }
            int cur = score(D);
            if (cur < best) { best = cur; bestD = D; }
            if (best == 0) break;
            double T = 1.5;
            for (int st = 0; st < steps; st++) {
                auto [u, v] = pairs_allowed[rng() % pairs_allowed.size()];
                bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                int ch = rng() % 3;
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (ch == 0) D.add_arc(u, v);
                else if (ch == 1) D.add_arc(v, u);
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
        cout << "Shape (" << sh[0] << "," << sh[1] << "," << sh[2] << "," << sh[3] << ")+1 n=" << n
             << ": min upgA_qk=" << best << "/6\n";
        if (best <= 2 && n == 9) {
            cout << "--- Dissecting n=9 best=" << best << "/6 ---\n";
            for (int i = 0; i < n; i++) {
                cout << "  " << i << " (c" << col[i] << "):";
                for (int j = 0; j < n; j++) if (bestD.has_arc(i, j)) cout << " " << j;
                cout << "\n";
            }
            for (int si = 0; si < 6; si++) {
                auto& s = sp[si];
                u64 A1 = s[0], A2 = s[1], A3 = s[2];
                u64 tA1 = A1 | (A2 & ~bestD.Nplus(A1));
                u64 tA2 = A2 & bestD.Nplus(A1);
                u64 tA1p = tA1 | (A3 & ~bestD.Nplus(tA1));
                u64 A3p = A3 & bestD.Nplus(tA1);
                u64 W = tA2 | A3p;
                u64 U = tA1p & ~bestD.Nplus(W);
                auto KUs = bestD.all_oks(U, 10);
                u64 KU = KUs[0];
                u64 Wp = W & ~bestD.Nplus(KU);
                bool has_ok = bestD.has_ok(Wp);
                u64 c1 = bestD.NplusClosed(KU);
                u64 need = tA1p & ~(c1 | bestD.Nplus(c1));
                bool okA = has_ok || bestD.find_valid_QWp(Wp, need, Wp, 0);
                cout << "  Split " << si << " A1=" << mask_str(A1, n) << " A2=" << mask_str(A2, n)
                     << " | tA1'=" << mask_str(tA1p, n) << " W=" << mask_str(W, n)
                     << " U=" << mask_str(U, n) << " KU=" << mask_str(KU, n)
                     << " Wp=" << mask_str(Wp, n) << " need=" << mask_str(need, n)
                     << " | has_ok=" << has_ok << " okA=" << okA << "\n";
            }
        }
        if (best == 0) {
            cout << "!!! FOUND 0/6 CE FOR UPGRADE A at n=" << n << " !!!\n";
            for (int i = 0; i < n; i++) {
                cout << "  " << i << " (c" << col[i] << "):";
                for (int j = 0; j < n; j++) if (bestD.has_arc(i, j)) cout << " " << j;
                cout << "\n";
            }
            int cAB = 0;
            for (auto& s : sp) cAB += check_upgA_qk(bestD, s[0], s[1], s[2], true);
            cout << "  upgAB_qk=" << cAB << "/6\n";
        }
    }
    return 0;
}
