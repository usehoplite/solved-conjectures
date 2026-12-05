#include <bits/stdc++.h>
using namespace std;

using Mask = uint32_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_dag(Mask S) const {
        Mask rem = S;
        while (rem) {
            Mask srcs = 0;
            Mask tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    Mask dag_kernel(Mask S) const {
        Mask rem = S, K = 0;
        while (rem) {
            Mask srcs = 0;
            Mask tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return 0;
            K |= srcs;
            Mask kill = srcs;
            tmp = srcs;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                kill |= (out[v] & rem);
            }
            rem &= ~kill;
        }
        return K;
    }
    Mask nplus_closed(Mask S) const {
        Mask res = S, tmp = S;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            res |= out[v];
        }
        return res;
    }
    Mask nplus_open(Mask S) const {
        Mask res = 0, tmp = S;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            res |= out[v];
        }
        return res;
    }
    Mask nminus_open(Mask S) const {
        Mask res = 0, tmp = S;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            res |= in[v];
        }
        return res;
    }
    Mask nplus2_closed(Mask S) const {
        return nplus_closed(nplus_closed(S));
    }
    bool is_indep(Mask S) const {
        Mask tmp = S;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if (out[v] & S) return false;
        }
        return true;
    }
    bool is_qk(Mask Q) const {
        Mask all = (1u << n) - 1;
        return is_indep(Q) && (nplus2_closed(Q) == all);
    }
    bool is_cross_in_covered(Mask V1) const {
        Mask all = (1u << n) - 1;
        Mask V2 = all ^ V1;
        if (!is_dag(V1) || !is_dag(V2)) return false;
        return (V1 & ~nplus_open(V2)) == 0;
    }
    Mask thm33_U(Mask V1, Mask* K1star_out = nullptr, Mask* K2_out = nullptr) const {
        Mask all = (1u << n) - 1;
        Mask V2 = all ^ V1;
        Mask K1 = dag_kernel(V1);
        Mask K2 = dag_kernel(V2);
        Mask W = V2 & ~(K2 | nplus_closed(K1) | nminus_open(K1));
        Mask KW = dag_kernel(W);
        Mask K1s = K1 | KW;
        if (K1star_out) *K1star_out = K1s;
        if (K2_out) *K2_out = K2;
        return all & ~nplus2_closed(K1s);
    }
    bool has_strong_p(pair<Mask,Mask>* witness = nullptr) const {
        vector<Mask> qks;
        Mask all = (1u << n) - 1;
        function<void(int, Mask, Mask)> gen = [&](int idx, Mask cur, Mask avail) {
            if (nplus2_closed(cur) == all) {
                qks.push_back(cur);
            }
            while (avail) {
                int v = __builtin_ctz(avail);
                avail &= avail - 1;
                if (v < idx) continue;
                Mask next_avail = avail & ~(out[v] | in[v]);
                gen(v + 1, cur | (1u << v), next_avail);
            }
        };
        gen(0, 0, all);
        int m = qks.size();
        for (int i = 0; i < m; i++) {
            for (int j = i + 1; j < m; j++) {
                if ((qks[i] & qks[j]) == 0) {
                    if (witness) *witness = {qks[i], qks[j]};
                    return true;
                }
            }
        }
        return false;
    }
    int count_passing_thm33(Mask* first_V1 = nullptr) const {
        int cnt = 0;
        Mask all = (1u << n) - 1;
        for (Mask V1 = 0; V1 <= all; V1++) {
            if (!is_cross_in_covered(V1)) continue;
            if (thm33_U(V1) == 0) {
                if (cnt == 0 && first_V1) *first_V1 = V1;
                cnt++;
            }
        }
        return cnt;
    }
    Mask make_cross_in_covered(Mask V1) const {
        Mask all = (1u << n) - 1;
        while (true) {
            Mask V2 = all ^ V1;
            Mask uncov = V1 & ~nplus_open(V2);
            if (!uncov) break;
            V1 &= ~uncov;
        }
        return V1;
    }
    Mask greedy_grow(Mask V1) const {
        Mask all = (1u << n) - 1;
        bool changed = true;
        while (changed) {
            changed = false;
            Mask V2 = all ^ V1;
            Mask tmp = V2;
            while (tmp) {
                int x = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                Mask nV1 = V1 | (1u << x);
                if (is_cross_in_covered(nV1)) {
                    V1 = nV1;
                    changed = true;
                    break;
                }
            }
        }
        return V1;
    }
    int run_block_swap(Mask V1, int mode, int max_steps = 200, int* steps_out = nullptr, vector<Mask>* cycle_out = nullptr) const {
        Mask all = (1u << n) - 1;
        V1 = make_cross_in_covered(V1);
        unordered_map<Mask, int> seen;
        vector<Mask> hist;
        for (int step = 0; step < max_steps; step++) {
            if (mode == 1 || mode == 3) V1 = greedy_grow(V1);
            Mask U = thm33_U(V1);
            if (U == 0) {
                if (steps_out) *steps_out = step;
                return 1;
            }
            if (seen.count(V1)) {
                if (steps_out) *steps_out = step;
                if (cycle_out) {
                    cycle_out->assign(hist.begin() + seen[V1], hist.end());
                }
                return 0;
            }
            seen[V1] = step;
            hist.push_back(V1);
            Mask V2 = all ^ V1;
            int s = -1;
            if (mode == 2 || mode == 3) {
                Mask tmp = U;
                while (tmp) {
                    int x = __builtin_ctz(tmp);
                    tmp &= tmp - 1;
                    if ((in[x] & U) == 0) { s = x; break; }
                }
            } else {
                s = __builtin_ctz(U);
            }
            Mask Sv = 0;
            Mask tmp = V1;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                if ((in[v] & V2) == (1u << s)) Sv |= (1u << v);
            }
            Mask nV1 = (V1 & ~Sv) | (1u << s);
            if (!is_cross_in_covered(nV1)) {
                cerr << "BUG: Block-Swap Validity Lemma violated!" << endl;
                exit(2);
            }
            V1 = nV1;
        }
        return -1;
    }
    void print(ostream& os) const {
        os << "n=" << n << " arcs:";
        for (int u = 0; u < n; u++) {
            for (int v = 0; v < n; v++) {
                if (out[u] & (1u << v)) os << " " << u << "->" << v;
            }
        }
        os << "\n";
    }
};

Digraph gen_random_2dicol(int n, mt19937_64& rng, double p_dag, double p_cross, Mask& init_V1,
                          vector<int>* p1_out = nullptr, vector<int>* p2_out = nullptr) {
    while (true) {
        int k = uniform_int_distribution<int>(1, n - 1)(rng);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        Mask V1 = 0;
        for (int i = 0; i < k; i++) V1 |= (1u << perm[i]);
        Digraph D(n);
        bernoulli_distribution bd(p_dag), bc(p_cross);
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++)
                if (bd(rng)) D.add_arc(perm[i], perm[j]);
        for (int i = k; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (bd(rng)) D.add_arc(perm[i], perm[j]);
        for (int i = 0; i < k; i++)
            for (int j = k; j < n; j++) {
                if (bc(rng)) D.add_arc(perm[i], perm[j]);
                if (bc(rng)) D.add_arc(perm[j], perm[i]);
            }
        for (int idx = 0; idx < n; idx++) {
            int v = perm[idx];
            if (D.in[v] == 0) {
                if (idx < k) {
                    int u = perm[uniform_int_distribution<int>(k, n - 1)(rng)];
                    D.add_arc(u, v);
                } else {
                    int u = perm[uniform_int_distribution<int>(0, k - 1)(rng)];
                    D.add_arc(u, v);
                }
            }
        }
        if (D.is_source_free()) {
            init_V1 = V1;
            if (p1_out) p1_out->assign(perm.begin(), perm.begin() + k);
            if (p2_out) p2_out->assign(perm.begin() + k, perm.end());
            return D;
        }
    }
}

Digraph gen_random_2dicol_oriented(int n, mt19937_64& rng, double p_dag, double p_cross, Mask& init_V1,
                                   vector<int>* p1_out = nullptr, vector<int>* p2_out = nullptr) {
    while (true) {
        int k = uniform_int_distribution<int>(1, n - 1)(rng);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        Mask V1 = 0;
        for (int i = 0; i < k; i++) V1 |= (1u << perm[i]);
        Digraph D(n);
        bernoulli_distribution bd(p_dag), bc(p_cross), coin(0.5);
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++)
                if (bd(rng)) D.add_arc(perm[i], perm[j]);
        for (int i = k; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (bd(rng)) D.add_arc(perm[i], perm[j]);
        for (int i = 0; i < k; i++)
            for (int j = k; j < n; j++) {
                if (bc(rng)) {
                    if (coin(rng)) D.add_arc(perm[i], perm[j]);
                    else D.add_arc(perm[j], perm[i]);
                }
            }
        bool ok = true;
        for (int idx = 0; idx < n; idx++) {
            int v = perm[idx];
            if (D.in[v] == 0) {
                vector<int> cands;
                if (idx < k) {
                    for (int j = k; j < n; j++) if (!(D.out[v] & (1u << perm[j]))) cands.push_back(perm[j]);
                } else {
                    for (int i = 0; i < k; i++) if (!(D.out[v] & (1u << perm[i]))) cands.push_back(perm[i]);
                }
                if (cands.empty()) { ok = false; break; }
                int u = cands[uniform_int_distribution<int>(0, (int)cands.size() - 1)(rng)];
                D.add_arc(u, v);
            }
        }
        if (ok && D.is_source_free()) {
            init_V1 = V1;
            if (p1_out) p1_out->assign(perm.begin(), perm.begin() + k);
            if (p2_out) p2_out->assign(perm.begin() + k, perm.end());
            return D;
        }
    }
}

int main() {
    mt19937_64 rng(2322026);

    cout << "=== TEST 1: Arbitrary-degree 2-dicolorable SF digraphs (digons + oriented, sparse to dense, n=6..14) ===\n";
    int total_tested = 0;
    int strong_p_fails = 0;
    int thm33_all_fails = 0;
    int bs_mode_pass[4] = {0, 0, 0, 0};
    int bs_mode_cycle[4] = {0, 0, 0, 0};
    int bs_mode_limit[4] = {0, 0, 0, 0};
    int max_steps_seen[4] = {0, 0, 0, 0};
    bool printed_cycle = false;
    Digraph first_cycle_D;
    Mask first_cycle_V1 = 0;
    vector<Mask> first_cycle_seq;
    int first_cycle_mode = -1;

    vector<pair<double,double>> densities = {
        {0.15, 0.15}, {0.3, 0.2}, {0.5, 0.3}, {0.7, 0.5}, {0.9, 0.8}, {0.2, 0.6}, {0.8, 0.15}
    };

    for (int n : {6, 7, 8, 9, 10, 12, 14}) {
        int per_n = (n <= 10) ? 1500 : 600;
        for (int t = 0; t < per_n; t++) {
            auto [pd, pc] = densities[t % densities.size()];
            Mask V1 = 0;
            Digraph D = (t % 2 == 0) ? gen_random_2dicol(n, rng, pd, pc, V1)
                                     : gen_random_2dicol_oriented(n, rng, pd, pc, V1);
            total_tested++;

            for (int m = 0; m < 4; m++) {
                int st = 0;
                vector<Mask> cyc;
                int res = D.run_block_swap(V1, m, 200, &st, &cyc);
                if (res == 1) {
                    bs_mode_pass[m]++;
                    max_steps_seen[m] = max(max_steps_seen[m], st);
                } else if (res == 0) {
                    bs_mode_cycle[m]++;
                    if (!printed_cycle || D.n < first_cycle_D.n) {
                        printed_cycle = true;
                        first_cycle_D = D;
                        first_cycle_V1 = V1;
                        first_cycle_seq = cyc;
                        first_cycle_mode = m;
                    }
                } else {
                    bs_mode_limit[m]++;
                }
            }
            if (D.run_block_swap(V1, 3, 200) != 1) {
                if (n <= 10) {
                    if (D.count_passing_thm33() == 0) {
                        thm33_all_fails++;
                        cout << "THM33 ALL-2DICOL FAIL FOUND! "; D.print(cout);
                    }
                }
                if (n <= 12) {
                    if (!D.has_strong_p()) {
                        strong_p_fails++;
                        cout << "STRONG-P COUNTEREXAMPLE FOUND! "; D.print(cout);
                    }
                }
            }
        }
    }

    cout << "Total random 2-dicolorable SF tested: " << total_tested << "\n";
    cout << "Strong-P failures: " << strong_p_fails << "\n";
    cout << "Thm 3.3+ all-2-dicoloring failures: " << thm33_all_fails << "\n";
    for (int m = 0; m < 4; m++) {
        cout << "  Block-Swap mode " << m << ": pass=" << bs_mode_pass[m]
             << " cycle=" << bs_mode_cycle[m] << " limit=" << bs_mode_limit[m]
             << " max_steps=" << max_steps_seen[m] << "\n";
    }
    if (printed_cycle) {
        cout << "Smallest Block-Swap cycle witness (mode " << first_cycle_mode << ", len=" << first_cycle_seq.size() << "):\n  ";
        first_cycle_D.print(cout);
        cout << "  Cycle V1 masks:";
        for (Mask m : first_cycle_seq) cout << " " << m;
        cout << "\n";
        if (first_cycle_D.n <= 10) {
            cout << "  count_passing_thm33=" << first_cycle_D.count_passing_thm33()
                 << " has_strong_p=" << first_cycle_D.has_strong_p() << "\n";
        }
    }

    cout << "\n=== TEST 2: Adversarial SA minimizing count_passing_thm33 on n=6,7,8,9 (STRICTLY 2-dicolorable SF) ===\n";
    for (int oriented_only : {0, 1}) {
      cout << (oriented_only ? "--- Oriented (digon-free) ---\n" : "--- General (digons allowed) ---\n");
      for (int n : {6, 7, 8, 9}) {
        int best_cnt = 1e9;
        Digraph best_D(n);
        Mask best_V1 = 0;
        int zero_thm33 = 0, zero_sp = 0;
        int max_bs_steps = 0, bs_cycles = 0;
        Digraph cyc_D(n); Mask cyc_V1 = 0; vector<Mask> cyc_seq;
        for (int restart = 0; restart < 60; restart++) {
            Mask V1 = 0;
            vector<int> p1, p2;
            Digraph D = oriented_only ? gen_random_2dicol_oriented(n, rng, 0.35, 0.25, V1, &p1, &p2)
                                      : gen_random_2dicol(n, rng, 0.35, 0.25, V1, &p1, &p2);
            int cur_cnt = D.count_passing_thm33();
            if (cur_cnt < best_cnt) { best_cnt = cur_cnt; best_D = D; best_V1 = V1; }
            for (int iter = 0; iter < 150; iter++) {
                Digraph cand = D;
                int typ = uniform_int_distribution<int>(0, 2)(rng);
                int u = -1, v = -1;
                if (typ == 0 && p1.size() >= 2) {
                    int a = uniform_int_distribution<int>(0, (int)p1.size() - 1)(rng);
                    int b = uniform_int_distribution<int>(0, (int)p1.size() - 1)(rng);
                    if (a == b) continue;
                    if (a > b) swap(a, b);
                    u = p1[a]; v = p1[b];
                } else if (typ == 1 && p2.size() >= 2) {
                    int a = uniform_int_distribution<int>(0, (int)p2.size() - 1)(rng);
                    int b = uniform_int_distribution<int>(0, (int)p2.size() - 1)(rng);
                    if (a == b) continue;
                    if (a > b) swap(a, b);
                    u = p2[a]; v = p2[b];
                } else {
                    int a = uniform_int_distribution<int>(0, (int)p1.size() - 1)(rng);
                    int b = uniform_int_distribution<int>(0, (int)p2.size() - 1)(rng);
                    if (rng() & 1) { u = p1[a]; v = p2[b]; }
                    else { u = p2[b]; v = p1[a]; }
                }
                if (cand.out[u] & (1u << v)) {
                    cand.out[u] &= ~(1u << v);
                    cand.in[v] &= ~(1u << u);
                } else {
                    if (oriented_only && (cand.out[v] & (1u << u))) continue;
                    cand.add_arc(u, v);
                }
                if (!cand.is_source_free()) continue;
                Mask all = (1u << n) - 1;
                if (!cand.is_dag(V1) || !cand.is_dag(all ^ V1)) {
                    cerr << "BUG: SA broke 2-dicolorability!\n";
                    exit(3);
                }
                int st = 0;
                vector<Mask> cyc;
                int bs = cand.run_block_swap(V1, 3, 200, &st, &cyc);
                if (bs == 1) max_bs_steps = max(max_bs_steps, st);
                else if (bs == 0 && bs_cycles == 0) {
                    bs_cycles++;
                    cyc_D = cand; cyc_V1 = V1; cyc_seq = cyc;
                } else if (bs == 0) {
                    bs_cycles++;
                }
                int c = cand.count_passing_thm33();
                if (c == 0) {
                    zero_thm33++;
                    bool sp = cand.has_strong_p();
                    if (!sp) zero_sp++;
                    if (best_cnt > 0) { best_cnt = 0; best_D = cand; best_V1 = V1; }
                    break;
                }
                if (c <= cur_cnt || (uniform_real_distribution<double>(0, 1)(rng) < 0.05)) {
                    D = cand;
                    cur_cnt = c;
                    if (c < best_cnt) { best_cnt = c; best_D = cand; best_V1 = V1; }
                }
            }
            if (zero_thm33 > 0) break;
        }
        cout << "  n=" << n << ": min_passing_thm33=" << best_cnt
             << " zero_thm33=" << zero_thm33 << " zero_sp=" << zero_sp
             << " bs_mode3_cycles=" << bs_cycles << " max_bs_steps=" << max_bs_steps << "\n";
        if (best_cnt <= 1) {
            cout << "    witness (V1=" << best_V1 << "): "; best_D.print(cout);
            cout << "    has_strong_p=" << best_D.has_strong_p() << "\n";
        }
        if (bs_cycles > 0) {
            cout << "    BS_CYCLE witness (V1=" << cyc_V1 << ", len=" << cyc_seq.size() << "): "; cyc_D.print(cout);
            cout << "    cycle masks:"; for (Mask m : cyc_seq) cout << " " << m; cout << "\n";
            cout << "    count_passing_thm33=" << cyc_D.count_passing_thm33() << " has_strong_p=" << cyc_D.has_strong_p() << "\n";
        }
      }
    }
    return 0;
}
