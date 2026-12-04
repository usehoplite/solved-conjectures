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
    u64 Nplus2Closed(u64 S) const { return NplusClosed(NplusClosed(S)); }
    bool is_indep(u64 S) const {
        return (Nplus(S) & S) == 0;
    }
    bool is_ok(u64 S, u64 sub) const {
        return (S & ~sub) == 0 && is_indep(S) && ((NplusClosed(S) & sub) == sub);
    }
    bool is_qk(u64 S, u64 sub) const {
        if ((S & ~sub) != 0 || !is_indep(S)) return false;
        u64 c1 = NplusClosed(S) & sub;
        u64 c2 = (c1 | Nplus(c1)) & sub;
        return c2 == sub;
    }
    // Enumerate all out-kernels of D[sub]
    void enum_oks_rec(u64 sub, u64 rem, u64 cur, vector<u64>& res, int limit = 100000) const {
        if ((int)res.size() >= limit) return;
        if (rem == 0) {
            res.push_back(cur);
            return;
        }
        // Pick a vertex v in rem with minimum in-degree in rem (or just first)
        int best = -1, best_deg = 999;
        for (u64 m = rem; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            int d = __builtin_popcountll(in[v] & rem);
            if (d < best_deg) { best_deg = d; best = v; }
        }
        // Either best is in K, or some in-neighbor u of best in rem is in K
        u64 cands = (1ULL << best) | (in[best] & rem);
        for (u64 m = cands; m; m &= m - 1) {
            int u = __builtin_ctzll(m);
            if (in[u] & cur) continue; // would violate independence with cur
            if (out[u] & cur) continue;
            u64 nrem = rem & ~((1ULL << u) | out[u] | in[u]); // wait: in[u] cannot be in K, but in[u] still needs to be covered!
            // Careful! A vertex in in[u] cannot be chosen in K, so we can't remove it from rem!
            // Let's do standard branching on covered vs forbidden.
            (void)nrem;
            break;
        }
    }
    void enum_oks_exact(u64 sub, u64 uncov, u64 avail, u64 cur, vector<u64>& res, int limit = 10000) const {
        if ((int)res.size() >= limit) return;
        if (uncov == 0) {
            res.push_back(cur);
            return;
        }
        // Pick u in uncov with fewest available coverers (u itself or in[u] & avail)
        int best = -1, best_cnt = 999;
        u64 best_cands = 0;
        for (u64 m = uncov; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            u64 cands = ((1ULL << v) | in[v]) & avail;
            int cnt = __builtin_popcountll(cands);
            if (cnt == 0) return; // dead
            if (cnt < best_cnt) { best_cnt = cnt; best = v; best_cands = cands; if (cnt == 1) break; }
        }
        for (u64 m = best_cands; m; m &= m - 1) {
            int u = __builtin_ctzll(m);
            u64 nu = uncov & ~((1ULL << u) | out[u]);
            u64 na = avail & ~((1ULL << u) | out[u] | in[u]);
            enum_oks_exact(sub, nu, na, cur | (1ULL << u), res, limit);
            if ((int)res.size() >= limit) return;
        }
    }
    vector<u64> all_oks(u64 sub, int limit = 10000) const {
        vector<u64> res;
        enum_oks_exact(sub, sub, sub, 0, res, limit);
        return res;
    }
    bool has_ok(u64 sub, u64* out_k = nullptr) const {
        vector<u64> res;
        enum_oks_exact(sub, sub, sub, 0, res, 1);
        if (res.empty()) return false;
        if (out_k) *out_k = res[0];
        return true;
    }
    // Enumerate all QKs of D[sub]
    void enum_qks_rec(u64 sub, u64 avail, u64 cur, vector<u64>& res, int limit = 100000) const {
        if ((int)res.size() >= limit) return;
        if (is_qk(cur, sub)) {
            res.push_back(cur);
            // Can still add vertices? No, if cur is already a QK, adding more vertices might still be a QK!
            // Actually yes, non-minimal QKs exist. Continue branching.
        }
        // Pruning: even if we took ALL of avail, could we 2-dominate sub?
        u64 max_c1 = NplusClosed(cur | avail) & sub;
        u64 max_c2 = (max_c1 | Nplus(max_c1)) & sub;
        if (max_c2 != sub) return;
        if (avail == 0) return;
        int v = __builtin_ctzll(avail);
        u64 rem = avail & ~(1ULL << v);
        // Branch 1: include v
        enum_qks_rec(sub, rem & ~(out[v] | in[v]), cur | (1ULL << v), res, limit);
        // Branch 2: exclude v
        enum_qks_rec(sub, rem, cur, res, limit);
    }
    vector<u64> all_qks(u64 sub, int limit = 100000) const {
        vector<u64> res;
        enum_qks_rec(sub, sub, 0, res, limit);
        return res;
    }
    // Find ANY QK of D[sub] via Chvatal-Lovasz greedy
    u64 find_any_qk(u64 sub) const {
        if (sub == 0) return 0;
        u64 Q = 0, rem = sub;
        // Standard CL: find a vertex or recurse
        // Actually simple recursive CL:
        int v = __builtin_ctzll(sub);
        u64 sub2 = sub & ~((1ULL << v) | out[v]);
        u64 Q2 = find_any_qk(sub2);
        if ((in[v] & Q2) == 0 && (out[v] & Q2) == 0) {
            return Q2 | (1ULL << v);
        }
        return Q2;
    }
};

struct SplitResult {
    bool thm32_fixed = false;      // Lane 78: first K_U -> D[W'] has OK
    bool upgB_any_KU = false;      // Upgrade B: some K_U -> D[W'] has OK
    bool upgA_disj_qk = false;     // Upgrade A (first K_U): some Q_{W'} in Q(D[W']) makes Q1=K_U U Q_{W'} a QK of D (hence disj from Q2)
    bool upgA_disj_pc = false;     // Upgrade A (first K_U): Q1=K_U U Q_{W'} and Q2=Q_Y U K_{B1'} give Disjoint PC
    bool upgAB_disj_qk = false;    // Upgrade A+B (any K_U): Q1=K_U U Q_{W'} is QK of D
    bool upgAB_disj_pc = false;    // Upgrade A+B (any K_U): Disjoint PC
    bool upgA_okp1cov_qk = false;  // Upgrade A specifically with Q_{W'} 1-covering W' \ A3' (for 4col+1v, W' \ {r})
    bool upgA_okp1cov_pc = false;  // Same, checking Disjoint PC
};

SplitResult eval_split(const Digraph& D, u64 A1, u64 A2, u64 A3) {
    SplitResult sr;
    u64 V = D.all_mask();
    // Shift 1: A2 \ N^+(A1) into A1
    u64 tA1 = A1 | (A2 & ~D.Nplus(A1));
    u64 tA2 = A2 & D.Nplus(A1);
    // Shift 2: A3 \ N^+(tA1) into tA1
    u64 tA1p = tA1 | (A3 & ~D.Nplus(tA1));
    u64 A3p = A3 & D.Nplus(tA1);
    u64 W = tA2 | A3p;
    u64 U = tA1p & ~D.Nplus(W);

    vector<u64> KUs = D.all_oks(U, 500);
    for (size_t idx = 0; idx < KUs.size(); idx++) {
        u64 KU = KUs[idx];
        u64 Wp = W & ~D.Nplus(KU);
        u64 KWp = 0;
        bool has_ok_wp = D.has_ok(Wp, &KWp);
        if (has_ok_wp) {
            if (idx == 0) sr.thm32_fixed = true;
            sr.upgB_any_KU = true;
            sr.upgAB_disj_qk = true;
            sr.upgAB_disj_pc = true;
            if (idx == 0) {
                sr.upgA_disj_qk = true;
                sr.upgA_disj_pc = true;
                sr.upgA_okp1cov_qk = true;
                sr.upgA_okp1cov_pc = true;
            }
            continue;
        }
        // D[Wp] has NO out-kernel! Check Upgrade A!
        u64 B1 = tA1p & ~KU;
        u64 Y = W & ~D.Nplus(B1); // disjoint from Wp
        u64 QY = D.find_any_qk(Y);
        u64 B1p = B1 & ~D.Nplus(QY);
        vector<u64> KB1ps = D.all_oks(B1p, 50);

        vector<u64> QWps = D.all_qks(Wp, 2000);
        // Also check the specific OKP-1-cover QK (1-covering Wp & tA2)
        u64 S_okp = Wp & tA2;

        for (u64 QWp : QWps) {
            u64 Q1 = KU | QWp;
            if (!D.is_qk(Q1, V)) continue;
            // Q1 is a valid QK of D! And Q2 = QY | KB1p is ALWAYS a valid QK disjoint from Q1!
            sr.upgAB_disj_qk = true;
            if (idx == 0) sr.upgA_disj_qk = true;
            bool is_okp1cov = ((D.NplusClosed(QWp) & S_okp) == S_okp);
            if (idx == 0 && is_okp1cov) sr.upgA_okp1cov_qk = true;

            // Check if some KB1p gives Disjoint PC
            u64 cov1 = D.NplusClosed(Q1);
            for (u64 KB1p : KB1ps) {
                u64 Q2 = QY | KB1p;
                if ((cov1 | D.NplusClosed(Q2)) == V) {
                    sr.upgAB_disj_pc = true;
                    if (idx == 0) sr.upgA_disj_pc = true;
                    if (idx == 0 && is_okp1cov) sr.upgA_okp1cov_pc = true;
                    break;
                }
            }
        }
    }
    return sr;
}

// Generate all 6 splits for 4-col+1v (A3={r}) and also all 15 splits (allowing {r} in A1, A2, A3)
vector<array<u64,3>> splits_4col1(const u64 C[4], u64 R, bool all15) {
    vector<array<u64,3>> res;
    int pairs[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
    for (int p = 0; p < 3; p++) {
        u64 B1 = C[pairs[p][0]] | C[pairs[p][1]];
        u64 B2 = C[pairs[p][2]] | C[pairs[p][3]];
        res.push_back({B1, B2, R});
        res.push_back({B2, B1, R});
        if (all15) {
            res.push_back({B1, R, B2});
            res.push_back({B2, R, B1});
            res.push_back({R, B1, B2});
            res.push_back({R, B2, B1}); // 18 total (6 + 6 + 6)
        }
    }
    return res;
}

// All 30 splits for 5-col: pick C_i as A3 (5), pair remaining 4 into (A1, A2) ordered (6) => 30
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

void print_digraph(const Digraph& D, const string& label) {
    cout << "=== " << label << " (n=" << D.n << ") ===\n";
    for (int i = 0; i < D.n; i++) {
        cout << i << ":";
        for (int j = 0; j < D.n; j++) if (D.has_arc(i, j)) cout << " " << j;
        cout << "\n";
    }
}

int main() {
    mt19937_64 rng(20261204);

    // Part 1: Find n=9 4-col+1v where Lane 78 Thm 3.2 fails on ALL 6 splits (0/6),
    // and test Upgrades A, B, A+B, and all15 splits on it!
    auto run_sa = [&](int mode, int n, int target_metric, bool allow_digons, int restarts, int steps) {
        // mode 0: 4-col+1v (4 classes of ~equal size + 1 singleton r = n-1)
        // mode 1: 5-col (5 classes of ~equal size)
        // target_metric:
        //   0 = minimize # of 6/30 splits passing thm32_fixed
        //   1 = minimize # of splits passing upgA_disj_qk
        //   2 = minimize # of splits passing upgA_disj_pc
        //   3 = minimize # of splits passing upgAB_disj_pc
        //   4 = minimize # of splits passing upgAB_disj_qk
        u64 C[5]{};
        int col[64]{};
        if (mode == 0) {
            for (int i = 0; i < n - 1; i++) { col[i] = i % 4; C[i % 4] |= (1ULL << i); }
            col[n - 1] = 4; C[4] = (1ULL << (n - 1));
        } else {
            for (int i = 0; i < n; i++) { col[i] = i % 5; C[i % 5] |= (1ULL << i); }
        }
        auto sp = (mode == 0) ? splits_4col1(C, C[4], false) : splits_5col(C);
        vector<pair<int,int>> pairs_allowed;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (col[i] != col[j]) pairs_allowed.push_back({i, j});

        auto score = [&](const Digraph& D) -> int {
            if (!D.source_free()) return 1000;
            int cnt = 0;
            for (auto& s : sp) {
                SplitResult sr = eval_split(D, s[0], s[1], s[2]);
                bool ok = false;
                if (target_metric == 0) ok = sr.thm32_fixed;
                else if (target_metric == 1) ok = sr.upgA_disj_qk;
                else if (target_metric == 2) ok = sr.upgA_disj_pc;
                else if (target_metric == 3) ok = sr.upgAB_disj_pc;
                else if (target_metric == 4) ok = sr.upgAB_disj_qk;
                if (ok) cnt++;
            }
            return cnt;
        };

        int global_best = 9999;
        Digraph bestD;
        for (int r = 0; r < restarts; r++) {
            Digraph D;
            D.clear(n);
            for (auto [u, v] : pairs_allowed) {
                int x = rng() % (allow_digons ? 4 : 3);
                if (x == 0) D.add_arc(u, v);
                else if (x == 1) D.add_arc(v, u);
                else if (allow_digons && x == 2) { D.add_arc(u, v); D.add_arc(v, u); }
            }
            // Ensure source-free
            for (int i = 0; i < n; i++) if (D.in[i] == 0) {
                int j = (i + 1) % n;
                while (col[j] == col[i]) j = (j + 1) % n;
                D.add_arc(j, i);
            }
            int cur = score(D);
            if (cur < global_best) { global_best = cur; bestD = D; }
            if (global_best == 0) break;

            double T = 1.5;
            for (int st = 0; st < steps; st++) {
                auto [u, v] = pairs_allowed[rng() % pairs_allowed.size()];
                bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                int choice = rng() % (allow_digons ? 4 : 3);
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (choice == 0) D.add_arc(u, v);
                else if (choice == 1) D.add_arc(v, u);
                else if (allow_digons && choice == 2) { D.add_arc(u, v); D.add_arc(v, u); }

                int ns = score(D);
                int diff = ns - cur;
                if (diff <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-diff / T)) {
                    cur = ns;
                    if (cur < global_best) {
                        global_best = cur;
                        bestD = D;
                        if (global_best == 0) break;
                    }
                } else {
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (uv) D.add_arc(u, v);
                    if (vu) D.add_arc(v, u);
                }
                T *= 0.999;
            }
            if (global_best == 0) break;
        }
        return make_pair(global_best, bestD);
    };

    auto report_witness = [&](int mode, const Digraph& D, const string& name) {
        u64 C[5]{};
        int n = D.n;
        if (mode == 0) {
            for (int i = 0; i < n - 1; i++) C[i % 4] |= (1ULL << i);
            C[4] = (1ULL << (n - 1));
        } else {
            for (int i = 0; i < n; i++) C[i % 5] |= (1ULL << i);
        }
        auto sp = (mode == 0) ? splits_4col1(C, C[4], false) : splits_5col(C);
        int c_thm32=0, c_upgB=0, c_upgA_qk=0, c_upgA_pc=0, c_upgAB_qk=0, c_upgAB_pc=0, c_okp_qk=0, c_okp_pc=0;
        for (auto& s : sp) {
            auto sr = eval_split(D, s[0], s[1], s[2]);
            c_thm32 += sr.thm32_fixed;
            c_upgB += sr.upgB_any_KU;
            c_upgA_qk += sr.upgA_disj_qk;
            c_upgA_pc += sr.upgA_disj_pc;
            c_upgAB_qk += sr.upgAB_disj_qk;
            c_upgAB_pc += sr.upgAB_disj_pc;
            c_okp_qk += sr.upgA_okp1cov_qk;
            c_okp_pc += sr.upgA_okp1cov_pc;
        }
        int tot = sp.size();
        cout << name << " (n=" << n << ", splits=" << tot << "):\n";
        cout << "  thm32_fixed=" << c_thm32 << "/" << tot
             << "  upgB_anyKU=" << c_upgB << "/" << tot
             << "  upgA_qk=" << c_upgA_qk << "/" << tot
             << "  upgA_pc=" << c_upgA_pc << "/" << tot
             << "  upgAB_qk=" << c_upgAB_qk << "/" << tot
             << "  upgAB_pc=" << c_upgAB_pc << "/" << tot
             << "  okp1cov_qk=" << c_okp_qk << "/" << tot
             << "  okp1cov_pc=" << c_okp_pc << "/" << tot << "\n";
        if (mode == 0) {
            auto sp18 = splits_4col1(C, C[4], true);
            int a_thm32=0, a_upgB=0, a_upgA_qk=0, a_upgA_pc=0;
            for (auto& s : sp18) {
                auto sr = eval_split(D, s[0], s[1], s[2]);
                a_thm32 += sr.thm32_fixed;
                a_upgB += sr.upgB_any_KU;
                a_upgA_qk += sr.upgA_disj_qk;
                a_upgA_pc += sr.upgA_disj_pc;
            }
            cout << "  [all 18 splits incl r in A1/A2]: thm32=" << a_thm32 << "/18 upgB=" << a_upgB
                 << "/18 upgA_qk=" << a_upgA_qk << "/18 upgA_pc=" << a_upgA_pc << "/18\n";
        }
    };

    cout << "=== 1. Finding n=9 4-col+1v Thm 3.2 (0/6) witness ===\n";
    auto [b9, D9] = run_sa(0, 9, 0, false, 100, 2000);
    cout << "Best thm32 score at n=9: " << b9 << "/6\n";
    if (b9 == 0) {
        report_witness(0, D9, "W9_4col1_ori");
        print_digraph(D9, "W9_4col1_ori");
    }

    cout << "\n=== 2. Finding n=10 5-col Thm 3.2 (0/30) witness ===\n";
    auto [b10, D10] = run_sa(1, 10, 0, false, 100, 3000);
    cout << "Best thm32 score at n=10: " << b10 << "/30\n";
    if (b10 == 0) {
        report_witness(1, D10, "W10_5col_ori");
        print_digraph(D10, "W10_5col_ori");
    }

    cout << "\n=== 3. Adversarial SA attacking Upgrade A & A+B on 4-col+1v (n=9,10,11,12) ===\n";
    for (int n : {9, 10, 11, 12}) {
        for (int allow_dig : {0, 1}) {
            auto [ba_qk, Da_qk] = run_sa(0, n, 1, allow_dig, 40, 2000);
            auto [ba_pc, Da_pc] = run_sa(0, n, 2, allow_dig, 40, 2000);
            auto [bab_pc, Dab_pc] = run_sa(0, n, 3, allow_dig, 40, 2000);
            cout << "4col+1v n=" << n << (allow_dig?" dig":" ori")
                 << ": min upgA_qk=" << ba_qk << "/6, min upgA_pc=" << ba_pc
                 << "/6, min upgAB_pc=" << bab_pc << "/6\n";
            if (ba_qk == 0) report_witness(0, Da_qk, "CE_upgA_qk_n" + to_string(n));
            if (ba_pc == 0 && ba_qk > 0) report_witness(0, Da_pc, "CE_upgA_pc_n" + to_string(n));
            if (bab_pc == 0) report_witness(0, Dab_pc, "CE_upgAB_pc_n" + to_string(n));
        }
    }

    cout << "\n=== 4. Adversarial SA attacking Upgrade A & A+B on 5-col (n=10,11,12) ===\n";
    for (int n : {10, 11, 12}) {
        for (int allow_dig : {0, 1}) {
            auto [ba_qk, Da_qk] = run_sa(1, n, 1, allow_dig, 30, 2000);
            auto [ba_pc, Da_pc] = run_sa(1, n, 2, allow_dig, 30, 2000);
            cout << "5col n=" << n << (allow_dig?" dig":" ori")
                 << ": min upgA_qk=" << ba_qk << "/30, min upgA_pc=" << ba_pc << "/30\n";
            if (ba_qk == 0) report_witness(1, Da_qk, "CE5_upgA_qk_n" + to_string(n));
            if (ba_pc == 0 && ba_qk > 0) report_witness(1, Da_pc, "CE5_upgA_pc_n" + to_string(n));
        }
    }
    return 0;
}
