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
    bool has_ok(u64 sub) const {
        vector<u64> res; enum_oks_exact(sub, sub, sub, 0, res, 1);
        return !res.empty();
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
    mt19937_64 rng(1234567);
    for (int k : {2, 3, 4}) { // k vertices per color class, n = 4k+1
        int n = 4 * k + 1;
        int r = n - 1;
        u64 C[4]{};
        int col[64]{};
        for (int c = 0; c < 4; c++)
            for (int j = 0; j < k; j++) {
                int v = c * k + j;
                col[v] = c;
                C[c] |= (1ULL << v);
            }
        col[r] = 4;
        u64 R = 1ULL << r;
        auto sp = splits_4col1(C, R);
        vector<pair<int,int>> pairs_allowed;
        for (int i = 0; i < n - 1; i++)
            for (int j = i + 1; j < n - 1; j++)
                if (col[i] != col[j]) pairs_allowed.push_back({i, j});

        auto score = [&](const Digraph& D) -> int {
            if (!D.source_free()) return 1000;
            int cnt = 0;
            for (auto& s : sp) if (check_upgA_qk(D, s[0], s[1], s[2], false)) cnt++;
            return cnt;
        };

        int best = 999; Digraph bestD;
        int restarts = (k == 2) ? 300 : (k == 3 ? 150 : 60);
        int steps = (k == 2) ? 5000 : (k == 3 ? 4000 : 2500);
        for (int rep = 0; rep < restarts; rep++) {
            Digraph D; D.clear(n);
            // Force r to have 1 in-neighbor (c*k+0) and 1 out-neighbor (c*k+1) in each color class!
            for (int c = 0; c < 4; c++) {
                D.add_arc(c * k + 0, r);
                D.add_arc(r, c * k + 1);
                for (int j = 2; j < k; j++) {
                    int x = rng() % 3;
                    if (x == 0) D.add_arc(c * k + j, r);
                    else if (x == 1) D.add_arc(r, c * k + j);
                }
            }
            for (auto [u, v] : pairs_allowed) {
                int x = rng() % 3;
                if (x == 0) D.add_arc(u, v);
                else if (x == 1) D.add_arc(v, u);
            }
            for (int i = 0; i < n; i++) if (!D.in[i]) {
                int j = (i + 1) % (n - 1); while (col[j] == col[i]) j = (j + 1) % (n - 1);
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
                T *= 0.9992;
            }
            if (best == 0) break;
        }
        cout << "Forced r-all-4-colors k=" << k << " (n=" << n << "): min upgA_qk=" << best << "/6\n";
        if (best == 0) {
            int cAB = 0;
            for (auto& s : sp) cAB += check_upgA_qk(bestD, s[0], s[1], s[2], true);
            cout << "  -> upgAB_qk=" << cAB << "/6\n";
            for (int i = 0; i < n; i++) {
                cout << "  " << i << " (c" << col[i] << "):";
                for (int j = 0; j < n; j++) if (bestD.has_arc(i, j)) cout << " " << j;
                cout << "\n";
            }
        }
    }
    return 0;
}
