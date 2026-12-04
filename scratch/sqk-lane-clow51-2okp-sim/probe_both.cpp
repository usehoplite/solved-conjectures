#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
};

struct ClowStats {
    int delta;     // |S(v)| - d+(v)
    int margin;    // margin_t1(v)
    int s_size;
    int s_w;
    int s_z;
    int t_size;
    int d_plus;
    int a_v;
    int b_v;
    bool v_in_nplus_s;
};

ClowStats eval_clow(const Digraph& D, int v, uint64_t Wmask, uint64_t Zmask) {
    uint64_t Np = D.out[v];
    uint64_t Np_closed = Np | (1ULL << v);
    uint64_t R = ((1ULL << D.n) - 1ULL) & ~Np_closed;
    uint64_t S = 0;
    uint64_t rem = R;
    while (rem) {
        int u = __builtin_ctzll(rem);
        rem &= rem - 1;
        if ((D.in[u] & ~Np_closed) == 0) {
            S |= (1ULL << u);
        }
    }
    uint64_t NpS = 0;
    uint64_t s_it = S;
    while (s_it) {
        int s = __builtin_ctzll(s_it);
        s_it &= s_it - 1;
        NpS |= D.out[s];
    }
    uint64_t T = NpS & ~Np_closed;
    bool v_in = (NpS >> v) & 1ULL;
    int dp = __builtin_popcountll(Np);
    int sz = __builtin_popcountll(S);
    int tsz = __builtin_popcountll(T);
    int delta = sz - dp;
    int margin = (dp + tsz) - sz - (v_in ? 0 : 1);
    return {
        delta, margin, sz,
        __builtin_popcountll(S & Wmask),
        __builtin_popcountll(S & Zmask),
        tsz, dp,
        __builtin_popcountll(Np & Wmask),
        __builtin_popcountll(Np & Zmask),
        v_in
    };
}

void probe_target1() {
    cout << "=== TARGET 1: b_max=1, a(v)>=2, Delta*=0 ===\n";
    mt19937_64 rng(42);

    for (int digons = 0; digons <= 1; ++digons) {
        long long total_valid = 0;
        long long total_delta0 = 0;
        long long any_argmin_fail = 0;
        long long all_argmin_fail = 0;
        long long all_W_fail = 0;
        long long fail_tie_sz = 0;
        long long fail_b1_argmin = 0;
        long long fail_sw_nonempty = 0;
        long long fail_core_argmin = 0;
        long long fail_delta_plus_b = 0;
        long long fail_delta_minus_b = 0;
        long long fail_all_nplus_of_vstar = 0;
        long long vstar_sw_nonempty_fail = 0;

        bool printed_example = false;

        for (int nw : {4, 5, 6, 7, 8, 9, 10}) {
            for (int nz = 1; nz <= nw; ++nz) {
                int n = nw + nz;
                if (n > 20) continue;
                int trials = (nw <= 8) ? 6000 : 3000;
                for (int tr = 0; tr < trials; ++tr) {
                    Digraph D(n);
                    uint64_t Wmask = ((1ULL << nw) - 1ULL);
                    uint64_t Zmask = ((1ULL << n) - 1ULL) & ~Wmask;

                    vector<int> b(nw, 0);
                    vector<int> wperm(nw);
                    iota(wperm.begin(), wperm.end(), 0);
                    shuffle(wperm.begin(), wperm.end(), rng);
                    int ptr = 0;
                    bool ok = true;
                    for (int z = nw; z < n; ++z) {
                        int k = (rng() % 3 == 0) ? 2 : 1;
                        if (ptr + k > nw) k = nw - ptr;
                        if (k <= 0) { ok = false; break; }
                        for (int j = 0; j < k; ++j) {
                            int u = wperm[ptr++];
                            D.add_arc(u, z);
                            b[u]++;
                        }
                    }
                    if (!ok) continue;

                    for (int u = 0; u < nw; ++u) {
                        int max_a = 3 - b[u];
                        int target_a = (max_a == 2) ? 2 : (2 + (rng() % 2));
                        vector<int> cand;
                        for (int v = 0; v < nw; ++v) {
                            if (v == u) continue;
                            if (!digons && ((D.out[v] >> u) & 1ULL)) continue;
                            cand.push_back(v);
                        }
                        if ((int)cand.size() < target_a) { ok = false; break; }
                        shuffle(cand.begin(), cand.end(), rng);
                        for (int j = 0; j < target_a; ++j) D.add_arc(u, cand[j]);
                    }
                    if (!ok) continue;

                    for (int u = 0; u < n; ++u) {
                        if (D.in[u] == 0) { ok = false; break; }
                    }
                    if (!ok) continue;
                    total_valid++;

                    vector<ClowStats> st(nw);
                    int min_delta = 1e9;
                    int max_margin = -1e9;
                    for (int u = 0; u < nw; ++u) {
                        st[u] = eval_clow(D, u, Wmask, Zmask);
                        min_delta = min(min_delta, st[u].delta);
                        max_margin = max(max_margin, st[u].margin);
                    }
                    if (min_delta != 0) continue;
                    total_delta0++;

                    if (max_margin < 0) all_W_fail++;

                    bool some_min_fail = false;
                    bool all_min_fail = true;
                    pair<int,int> best_tie_sz = {1e9, 1e9};
                    int best_b1_delta = 1e9;
                    int best_sw_delta = 1e9;
                    int best_dpb = 1e9;
                    int best_dmb = 1e9;

                    for (int u = 0; u < nw; ++u) {
                        if (st[u].delta == 0) {
                            if (st[u].margin < 0) {
                                some_min_fail = true;
                                if (st[u].s_w > 0) vstar_sw_nonempty_fail++;
                            } else {
                                all_min_fail = false;
                            }
                        }
                        best_tie_sz = min(best_tie_sz, {st[u].delta, st[u].s_z});
                        if (st[u].b_v == 1) best_b1_delta = min(best_b1_delta, st[u].delta);
                        if (st[u].s_w > 0) best_sw_delta = min(best_sw_delta, st[u].delta);
                        best_dpb = min(best_dpb, st[u].delta + st[u].b_v);
                        best_dmb = min(best_dmb, st[u].delta - st[u].b_v);
                    }
                    if (some_min_fail) any_argmin_fail++;
                    if (all_min_fail) all_argmin_fail++;

                    bool f_tie = false, f_b1 = false, f_sw = false, f_dpb = false, f_dmb = false;
                    for (int u = 0; u < nw; ++u) {
                        if (make_pair(st[u].delta, st[u].s_z) == best_tie_sz && st[u].margin < 0) f_tie = true;
                        if (st[u].b_v == 1 && st[u].delta == best_b1_delta && st[u].margin < 0) f_b1 = true;
                        if (st[u].s_w > 0 && st[u].delta == best_sw_delta && st[u].margin < 0) f_sw = true;
                        if (st[u].delta + st[u].b_v == best_dpb && st[u].margin < 0) f_dpb = true;
                        if (st[u].delta - st[u].b_v == best_dmb && st[u].margin < 0) f_dmb = true;
                    }
                    if (f_tie) fail_tie_sz++;
                    if (f_b1) fail_b1_argmin++;
                    if (f_sw) fail_sw_nonempty++;
                    if (f_dpb) fail_delta_plus_b++;
                    if (f_dmb) fail_delta_minus_b++;

                    Digraph Dp(nw);
                    for (int u = 0; u < nw; ++u) {
                        Dp.out[u] = D.out[u] & Wmask;
                        Dp.in[u] = D.in[u] & Wmask;
                    }
                    int min_core_delta = 1e9;
                    vector<int> core_delta(nw);
                    for (int u = 0; u < nw; ++u) {
                        auto cs = eval_clow(Dp, u, Wmask, 0);
                        core_delta[u] = cs.delta;
                        min_core_delta = min(min_core_delta, cs.delta);
                    }
                    bool f_core = false;
                    for (int u = 0; u < nw; ++u) {
                        if (core_delta[u] == min_core_delta && st[u].margin < 0) f_core = true;
                    }
                    if (f_core) fail_core_argmin++;

                    for (int u = 0; u < nw; ++u) {
                        if (st[u].delta == 0 && st[u].margin < 0 && st[u].s_w == 0) {
                            bool any_x_pass = false;
                            uint64_t np = D.out[u] & Wmask;
                            while (np) {
                                int x = __builtin_ctzll(np);
                                np &= np - 1;
                                if (st[x].margin >= 0) any_x_pass = true;
                            }
                            if (!any_x_pass) {
                                fail_all_nplus_of_vstar++;
                                if (!printed_example) {
                                    printed_example = true;
                                    cout << "  [Example where v* fails with S<=Z AND all x in N+(v*) fail, digons=" << digons << ", nw=" << nw << ", nz=" << nz << ", v*=" << u << "]\n";
                                    for (int i = 0; i < nw; ++i) {
                                        cout << "    v=" << i << " out={";
                                        for (int j = 0; j < n; ++j) if ((D.out[i]>>j)&1) cout << j << ",";
                                        cout << "} delta=" << st[i].delta << " margin=" << st[i].margin << " sw=" << st[i].s_w << " sz=" << st[i].s_z << " b=" << st[i].b_v << "\n";
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        cout << "digons=" << digons << ": valid=" << total_valid << " delta0=" << total_delta0
             << " all_W_fail=" << all_W_fail
             << " any_argmin_fail=" << any_argmin_fail
             << " all_argmin_fail=" << all_argmin_fail
             << " vstar_sw>0_fail=" << vstar_sw_nonempty_fail << "\n";
        cout << "  selectors failing (ANY min fails): tie_sz=" << fail_tie_sz
             << " b1_argmin=" << fail_b1_argmin
             << " sw>0_argmin=" << fail_sw_nonempty
             << " core_argmin=" << fail_core_argmin
             << " delta+b=" << fail_delta_plus_b
             << " delta-b=" << fail_delta_minus_b
             << " all_N+(v*)_fail=" << fail_all_nplus_of_vstar << "\n";
    }
}

uint64_t out_kernel_acyclic(const Digraph& D, uint64_t mask, const vector<int>& topo) {
    uint64_t K = 0, dom = 0;
    for (int u : topo) {
        if (!((mask >> u) & 1ULL)) continue;
        if (!((dom >> u) & 1ULL)) {
            K |= (1ULL << u);
            dom |= (1ULL << u) | (D.out[u] & mask);
        }
    }
    return K;
}

bool is_qk(const Digraph& D, uint64_t Q) {
    uint64_t n1 = 0;
    uint64_t q = Q;
    while (q) {
        int u = __builtin_ctzll(q);
        q &= q - 1;
        if (D.out[u] & Q) return false;
        n1 |= D.out[u];
    }
    uint64_t n2 = 0;
    uint64_t it = n1;
    while (it) {
        int u = __builtin_ctzll(it);
        it &= it - 1;
        n2 |= D.out[u];
    }
    uint64_t all = (1ULL << D.n) - 1ULL;
    return ((Q | n1 | n2) & all) == all;
}

uint64_t nplus_closed(const Digraph& D, uint64_t Q) {
    uint64_t res = Q;
    while (Q) {
        int u = __builtin_ctzll(Q);
        Q &= Q - 1;
        res |= D.out[u];
    }
    return res;
}

uint64_t build_2okp_qk(const Digraph& D, uint64_t M, uint64_t A1, uint64_t A2,
                       const vector<int>& t1, const vector<int>& t2) {
    uint64_t K1 = out_kernel_acyclic(D, M & A1, t1);
    uint64_t npK1 = 0;
    for (uint64_t x = K1; x; x &= x - 1) npK1 |= D.out[__builtin_ctzll(x)];
    uint64_t K2 = out_kernel_acyclic(D, (M & A2) & ~npK1, t2);
    uint64_t npK2 = 0;
    for (uint64_t x = K2; x; x &= x - 1) npK2 |= D.out[__builtin_ctzll(x)];
    return (K1 & ~npK2) | K2;
}

void probe_target2() {
    cout << "\n=== TARGET 2: 2-OKP (2-Acyclic) 2-Disjoint-QK N+-Cover Constructions ===\n";
    mt19937_64 rng(12345);
    for (int digons = 0; digons <= 1; ++digons) {
        long long total = 0;
        long long ok_same_order = 0;
        long long ok_rev_order = 0;
        long long ok_either_order = 0;
        long long ok_both_starts = 0;
        long long ok_target_X = 0;

        for (int n : {6, 7, 8, 9, 10}) {
            int trials = (n <= 9) ? 4000 : 2000;
            for (int tr = 0; tr < trials; ++tr) {
                int n1 = 1 + (rng() % (n - 1));
                uint64_t A1 = ((1ULL << n1) - 1ULL);
                uint64_t A2 = ((1ULL << n) - 1ULL) & ~A1;
                vector<int> t1(n1), t2(n - n1);
                iota(t1.begin(), t1.end(), 0);
                iota(t2.begin(), t2.end(), n1);

                Digraph D(n);
                int p_in = 30 + (rng() % 50);
                int p_cross = 25 + (rng() % 50);
                for (int i = 0; i < n1; ++i)
                    for (int j = i + 1; j < n1; ++j)
                        if ((int)(rng() % 100) < p_in) D.add_arc(i, j);
                for (int i = n1; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if ((int)(rng() % 100) < p_in) D.add_arc(i, j);
                for (int i = 0; i < n1; ++i) {
                    for (int j = n1; j < n; ++j) {
                        if (digons) {
                            if ((int)(rng() % 100) < p_cross) D.add_arc(i, j);
                            if ((int)(rng() % 100) < p_cross) D.add_arc(j, i);
                        } else {
                            int r = rng() % 100;
                            if (r < p_cross / 2) D.add_arc(i, j);
                            else if (r < p_cross) D.add_arc(j, i);
                        }
                    }
                }
                bool sf = true;
                for (int u = 0; u < n; ++u) if (D.in[u] == 0) { sf = false; break; }
                if (!sf) continue;
                total++;
                uint64_t all = (1ULL << n) - 1ULL;

                uint64_t Q1a = build_2okp_qk(D, all, A1, A2, t1, t2);
                uint64_t Q2_same = build_2okp_qk(D, all & ~Q1a, A1, A2, t1, t2);
                uint64_t Q2_rev  = build_2okp_qk(D, all & ~Q1a, A2, A1, t2, t1);

                bool s_ok = is_qk(D, Q2_same) && ((nplus_closed(D, Q1a) | nplus_closed(D, Q2_same)) == all);
                bool r_ok = is_qk(D, Q2_rev)  && ((nplus_closed(D, Q1a) | nplus_closed(D, Q2_rev)) == all);
                if (s_ok) ok_same_order++;
                if (r_ok) ok_rev_order++;
                if (s_ok || r_ok) ok_either_order++;

                uint64_t Q1b = build_2okp_qk(D, all, A2, A1, t2, t1);
                uint64_t Q2b_same = build_2okp_qk(D, all & ~Q1b, A2, A1, t2, t1);
                uint64_t Q2b_rev  = build_2okp_qk(D, all & ~Q1b, A1, A2, t1, t2);
                bool b_ok = s_ok || r_ok
                    || (is_qk(D, Q2b_same) && ((nplus_closed(D, Q1b) | nplus_closed(D, Q2b_same)) == all))
                    || (is_qk(D, Q2b_rev)  && ((nplus_closed(D, Q1b) | nplus_closed(D, Q2b_rev)) == all));
                if (b_ok) ok_both_starts++;

                uint64_t K1 = out_kernel_acyclic(D, A1, t1);
                uint64_t npK1 = 0;
                for (uint64_t x = K1; x; x &= x - 1) npK1 |= D.out[__builtin_ctzll(x)];
                uint64_t K2 = out_kernel_acyclic(D, A2 & ~npK1, t2);
                uint64_t K1_drop = K1 & ~Q1a;
                uint64_t npK1d = 0, nmK1d = 0;
                for (uint64_t x = K1_drop; x; x &= x - 1) { npK1d |= D.out[__builtin_ctzll(x)]; nmK1d |= D.in[__builtin_ctzll(x)]; }
                uint64_t rem1 = (A1 & ~Q1a) & ~(K1_drop | npK1d | nmK1d);
                uint64_t M1 = K1_drop | out_kernel_acyclic(D, rem1, t1);
                uint64_t npM1 = 0, nmM1 = 0;
                for (uint64_t x = M1; x; x &= x - 1) { npM1 |= D.out[__builtin_ctzll(x)]; nmM1 |= D.in[__builtin_ctzll(x)]; }
                uint64_t rem2 = (A2 & ~Q1a) & ~(npM1 | nmM1);
                uint64_t M2 = out_kernel_acyclic(D, rem2, t2);
                uint64_t Q2_t = M1 | M2;
                if (is_qk(D, Q2_t) && ((nplus_closed(D, Q1a) | nplus_closed(D, Q2_t)) == all)) ok_target_X++;
            }
        }
        cout << "digons=" << digons << ": total=" << total
             << " same=" << ok_same_order
             << " rev=" << ok_rev_order
             << " either=" << ok_either_order
             << " both_starts=" << ok_both_starts
             << " keep_K1drop=" << ok_target_X << "\n";
    }
}

int main() {
    probe_target1();
    probe_target2();
    return 0;
}
