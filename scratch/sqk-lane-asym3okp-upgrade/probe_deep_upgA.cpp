#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    u64 out[64]{}, in[64]{};
    u64 all_mask() const { return n == 64 ? ~0ULL : ((1ULL << n) - 1ULL); }
    void clear(int n_) {
        n = n_;
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    u64 Nplus(u64 S) const {
        u64 r = 0;
        for (u64 m = S; m; m &= m - 1) r |= out[__builtin_ctzll(m)];
        return r;
    }
    u64 NplusClosed(u64 S) const { return S | Nplus(S); }
    bool is_indep(u64 S) const { return (Nplus(S) & S) == 0; }
    bool is_qk(u64 S, u64 sub) const {
        if ((S & ~sub) != 0 || !is_indep(S)) return false;
        u64 c1 = NplusClosed(S) & sub;
        u64 c2 = (c1 | Nplus(c1)) & sub;
        return c2 == sub;
    }
    void enum_oks_exact(u64 sub, u64 uncov, u64 avail, u64 cur, vector<u64>& res, int limit = 1000) const {
        if ((int)res.size() >= limit) return;
        if (uncov == 0) { res.push_back(cur); return; }
        int best_cnt = 999;
        u64 best_cands = 0;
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
        vector<u64> res;
        enum_oks_exact(sub, sub, sub, 0, res, 1);
        if (res.empty()) return false;
        if (out_k) *out_k = res[0];
        return true;
    }
    vector<u64> all_oks(u64 sub, int limit = 200) const {
        vector<u64> res;
        enum_oks_exact(sub, sub, sub, 0, res, limit);
        return res;
    }
    // Check if there exists Q_{Wp} in Q(D[Wp]) such that KU | Q_{Wp} is a QK of D!
    // Fast backtracking directly searching for Q_{Wp} <= Wp that is independent, 2-doms Wp, AND 2-doms need_cov!
    bool find_valid_QWp(u64 Wp, u64 need_from_Wp, u64 avail, u64 cur, u64* out_q = nullptr) const {
        // Check if cur already works
        u64 c1_wp = NplusClosed(cur) & Wp;
        u64 c2_wp = (c1_wp | Nplus(c1_wp)) & Wp;
        if (c2_wp == Wp) {
            // Check need_from_Wp: every v in need_from_Wp must be in N+(cur) or N+(c1_wp)
            // Wait: v is in tA1' \ N+2[KU], and cur <= Wp, so v is 2-dominated by cur iff
            // v in N+(cur) [1-dom] or v in N+(N+(cur)) [2-dom, via Wp or via tA1'!]
            // WAIT A SECOND! Could a 2-step path from cur to v go through tA1' (not just Wp)?!
            // YES!! cur -> x -> v where x in tA1' ALSO 2-dominates v!!
            u64 c1_all = NplusClosed(cur);
            u64 c2_all = c1_all | Nplus(c1_all);
            if ((need_from_Wp & ~c2_all) == 0) {
                if (out_q) *out_q = cur;
                return true;
            }
        }
        // Pruning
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
    u64 find_any_qk(u64 sub) const {
        if (sub == 0) return 0;
        int v = __builtin_ctzll(sub);
        u64 Q2 = find_any_qk(sub & ~((1ULL << v) | out[v]));
        if (((in[v] | out[v]) & Q2) == 0) return Q2 | (1ULL << v);
        return Q2;
    }
};

// Fast check for Upgrade A (disj QK) on a single split (first K_U)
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
        u64 c2 = c1 | D.Nplus(c1);
        u64 need = tA1p & ~c2;
        if (D.find_valid_QWp(Wp, need, Wp, 0)) return true;
    }
    return false;
}

bool check_thm32(const Digraph& D, u64 A1, u64 A2, u64 A3, bool any_KU = false) {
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

vector<array<u64,3>> splits_5col(const u64 C[5]) {
    vector<array<u64,3>> res;
    for (int r = 0; r < 5; r++) {
        int o[4], k = 0;
        for (int i = 0; i < 5; i++) if (i != r) o[k++] = i;
        int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
        for (int p = 0; p < 3; p++) {
            u64 B1 = C[o[pairs[p][0]]] | C[o[pairs[p][1]]];
            u64 B2 = C[o[pairs[p][2]]] | C[o[pairs[p][3]]];
            res.push_back({B1, B2, C[r]});
            res.push_back({B2, B1, C[r]});
        }
    }
    return res;
}

int main() {
    mt19937_64 rng(998244353);

    auto run_sa = [&](int mode, int n, int target, bool allow_digons, int restarts, int steps) {
        // target: 0=thm32(fixed), 1=upgA_qk(fixed), 2=upgA_qk(anyKU)
        u64 C[5]{};
        int col[64]{};
        if (mode == 0) {
            for (int i = 0; i < n - 1; i++) { col[i] = i % 4; C[i % 4] |= (1ULL << i); }
            col[n - 1] = 4; C[4] = (1ULL << (n - 1));
        } else {
            for (int i = 0; i < n; i++) { col[i] = i % 5; C[i % 5] |= (1ULL << i); }
        }
        auto sp = (mode == 0) ? splits_4col1(C, C[4]) : splits_5col(C);
        vector<pair<int,int>> pairs_allowed;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (col[i] != col[j]) pairs_allowed.push_back({i, j});

        auto score = [&](const Digraph& D) -> int {
            if (!D.source_free()) return 1000;
            int cnt = 0;
            for (auto& s : sp) {
                bool ok = false;
                if (target == 0) ok = check_thm32(D, s[0], s[1], s[2], false);
                else if (target == 1) ok = check_upgA_qk(D, s[0], s[1], s[2], false);
                else if (target == 2) ok = check_upgA_qk(D, s[0], s[1], s[2], true);
                if (ok) cnt++;
            }
            return cnt;
        };

        int best = 9999;
        Digraph bestD;
        for (int r = 0; r < restarts; r++) {
            Digraph D; D.clear(n);
            for (auto [u, v] : pairs_allowed) {
                int x = rng() % (allow_digons ? 4 : 3);
                if (x == 0) D.add_arc(u, v);
                else if (x == 1) D.add_arc(v, u);
                else if (allow_digons && x == 2) { D.add_arc(u, v); D.add_arc(v, u); }
            }
            for (int i = 0; i < n; i++) if (D.in[i] == 0) {
                int j = (i + 1) % n;
                while (col[j] == col[i]) j = (j + 1) % n;
                D.add_arc(j, i);
            }
            int cur = score(D);
            if (cur < best) { best = cur; bestD = D; }
            if (best == 0) break;
            double T = 1.5;
            for (int st = 0; st < steps; st++) {
                auto [u, v] = pairs_allowed[rng() % pairs_allowed.size()];
                bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                int ch = rng() % (allow_digons ? 4 : 3);
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (ch == 0) D.add_arc(u, v);
                else if (ch == 1) D.add_arc(v, u);
                else if (allow_digons && ch == 2) { D.add_arc(u, v); D.add_arc(v, u); }
                int ns = score(D);
                if (ns <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp(-(ns - cur) / T)) {
                    cur = ns;
                    if (cur < best) { best = cur; bestD = D; if (best == 0) break; }
                } else {
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (uv) D.add_arc(u, v);
                    if (vu) D.add_arc(v, u);
                }
                T *= 0.9992;
            }
            if (best == 0) break;
        }
        return make_pair(best, bestD);
    };

    cout << "=== Finding n=9 4-col+1v Thm 3.2 (0/6) witness ===\n";
    for (int dig : {0, 1}) {
        auto [b, D] = run_sa(0, 9, 0, dig, 300, 4000);
        cout << "n=9 " << (dig?"dig":"ori") << ": best thm32=" << b << "/6\n";
        if (b == 0) {
            u64 C[4]{}, R = 1ULL << 8;
            for (int i = 0; i < 8; i++) C[i % 4] |= (1ULL << i);
            auto sp = splits_4col1(C, R);
            int cB = 0, cA = 0;
            for (auto& s : sp) {
                cB += check_thm32(D, s[0], s[1], s[2], true);
                cA += check_upgA_qk(D, s[0], s[1], s[2], false);
            }
            cout << "  -> upgB_anyKU=" << cB << "/6, upgA_qk=" << cA << "/6\n";
            for (int i = 0; i < 9; i++) {
                cout << "  " << i << ":";
                for (int j = 0; j < 9; j++) if (D.has_arc(i, j)) cout << " " << j;
                cout << "\n";
            }
        }
    }

    cout << "\n=== Deep SA attacking Upgrade A (disj QK) on 4-col+1v (n=9..15) ===\n";
    for (int n : {9, 10, 11, 12, 13, 14, 15}) {
        auto [b, D] = run_sa(0, n, 1, false, 120, 4000);
        cout << "4col+1v ori n=" << n << ": min upgA_qk=" << b << "/6\n";
        if (b <= 3) {
            u64 C[4]{}, R = 1ULL << (n - 1);
            for (int i = 0; i < n - 1; i++) C[i % 4] |= (1ULL << i);
            auto sp = splits_4col1(C, R);
            int cAB = 0;
            for (auto& s : sp) cAB += check_upgA_qk(D, s[0], s[1], s[2], true);
            cout << "  -> upgAB_qk=" << cAB << "/6\n";
            if (b == 0) {
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << ":";
                    for (int j = 0; j < n; j++) if (D.has_arc(i, j)) cout << " " << j;
                    cout << "\n";
                }
            }
        }
    }

    cout << "\n=== Deep SA attacking Upgrade A (disj QK) on 5-col (n=10..15) ===\n";
    for (int n : {10, 11, 12, 13, 14, 15}) {
        auto [b, D] = run_sa(1, n, 1, false, 80, 3000);
        cout << "5col ori n=" << n << ": min upgA_qk=" << b << "/30\n";
        if (b == 0) {
            for (int i = 0; i < n; i++) {
                cout << "  " << i << ":";
                for (int j = 0; j < n; j++) if (D.has_arc(i, j)) cout << " " << j;
                cout << "\n";
            }
        }
    }
    return 0;
}
