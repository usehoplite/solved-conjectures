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
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
};

struct ClowStats {
    int delta, margin, s_size, s_w, s_z, t_size, d_plus, a_v, b_v;
    bool v_in_nplus_s;
};

ClowStats eval_clow(const Digraph& D, int v, uint64_t Wmask, uint64_t Zmask) {
    uint64_t Np = D.out[v];
    uint64_t Np_closed = Np | (1ULL << v);
    uint64_t R = ((1ULL << D.n) - 1ULL) & ~Np_closed;
    uint64_t S = 0;
    for (uint64_t rem = R; rem; rem &= rem - 1) {
        int u = __builtin_ctzll(rem);
        if ((D.in[u] & ~Np_closed) == 0) S |= (1ULL << u);
    }
    uint64_t NpS = 0;
    for (uint64_t it = S; it; it &= it - 1) NpS |= D.out[__builtin_ctzll(it)];
    uint64_t T = NpS & ~Np_closed;
    bool v_in = (NpS >> v) & 1ULL;
    int dp = __builtin_popcountll(Np);
    int sz = __builtin_popcountll(S);
    int tsz = __builtin_popcountll(T);
    int delta = sz - dp;
    int margin = (dp + tsz) - sz - (v_in ? 0 : 1);
    return {delta, margin, sz, __builtin_popcountll(S & Wmask), __builtin_popcountll(S & Zmask),
            tsz, dp, __builtin_popcountll(Np & Wmask), __builtin_popcountll(Np & Zmask), v_in};
}

bool is_valid_bmax1(const Digraph& D, int nw, int nz, bool digons) {
    int n = nw + nz;
    uint64_t Wmask = (1ULL << nw) - 1ULL;
    uint64_t Zmask = ((1ULL << n) - 1ULL) & ~Wmask;
    int bmax = 0;
    for (int u = 0; u < n; ++u) if (D.in[u] == 0) return false;
    for (int z = nw; z < n; ++z) if (D.out[z] != 0) return false;
    for (int u = 0; u < nw; ++u) {
        int a = __builtin_popcountll(D.out[u] & Wmask);
        int b = __builtin_popcountll(D.out[u] & Zmask);
        if (a < 2 || b > 1 || a + b > 3) return false;
        bmax = max(bmax, b);
        if (!digons && (D.out[u] & D.in[u])) return false;
    }
    return bmax == 1;
}

void run_sa_t1(int mode, int digons, int steps_per_cfg) {
    mt19937_64 rng(1000 + mode * 37 + digons * 997);
    const char* names[] = {"ALL_W_FAIL", "VSTAR_SW>0_FAIL", "ARGMIN(Delta-b)_FAIL", "ARGMIN(Delta,Sz)_FAIL", "ARGMIN_B1_FAIL"};
    int found = 0;
    long long evals = 0;
    long long delta0_evals = 0;

    vector<pair<int,int>> cfgs = {{5,2},{6,2},{6,3},{7,3},{7,4},{8,3},{8,4},{9,4},{10,4},{10,5},{12,6}};
    for (auto [nw, nz] : cfgs) {
        if (found) break;
        int n = nw + nz;
        uint64_t Wmask = (1ULL << nw) - 1ULL;
        uint64_t Zmask = ((1ULL << n) - 1ULL) & ~Wmask;

        for (int restart = 0; restart < 12 && !found; ++restart) {
            Digraph D(n);
            bool init_ok = false;
            for (int tries = 0; tries < 500 && !init_ok; ++tries) {
                D = Digraph(n);
                vector<int> b(nw, 0), wp(nw);
                iota(wp.begin(), wp.end(), 0);
                shuffle(wp.begin(), wp.end(), rng);
                int ptr = 0;
                bool ok = true;
                for (int z = nw; z < n; ++z) {
                    int k = (ptr + 1 < nw && rng() % 4 == 0) ? 2 : 1;
                    if (ptr + k > nw) k = nw - ptr;
                    if (k <= 0) { ok = false; break; }
                    for (int j = 0; j < k; ++j) { D.add_arc(wp[ptr], z); b[wp[ptr]]++; ptr++; }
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
                if (ok && is_valid_bmax1(D, nw, nz, digons)) init_ok = true;
            }
            if (!init_ok) continue;

            auto score_fn = [&](const Digraph& G, bool& hit) -> double {
                evals++;
                hit = false;
                vector<ClowStats> st(nw);
                int min_delta = 1e9, max_m = -1e9;
                int best_f = 1e9, best_b1 = 1e9;
                pair<int,int> best_tie = {1e9, 1e9};
                for (int u = 0; u < nw; ++u) {
                    st[u] = eval_clow(G, u, Wmask, Zmask);
                    min_delta = min(min_delta, st[u].delta);
                    max_m = max(max_m, st[u].margin);
                    best_f = min(best_f, st[u].delta - st[u].b_v);
                    best_tie = min(best_tie, {st[u].delta, st[u].s_z});
                    if (st[u].b_v == 1) best_b1 = min(best_b1, st[u].delta);
                }
                if (min_delta == 0) delta0_evals++;
                double pen = (min_delta != 0) ? (50.0 * abs(min_delta)) : 0.0;
                if (mode == 0) {
                    if (min_delta == 0 && max_m < 0) hit = true;
                    int sum_pos = 0;
                    for (int u = 0; u < nw; ++u) if (st[u].margin >= 0) sum_pos += (st[u].margin + 1);
                    return pen + max_m * 5.0 + sum_pos * 0.2;
                } else if (mode == 1) {
                    int best_sw_m = 1e9;
                    for (int u = 0; u < nw; ++u) {
                        if (st[u].delta == min_delta && st[u].s_w > 0) {
                            best_sw_m = min(best_sw_m, st[u].margin);
                            if (min_delta == 0 && st[u].margin < 0) hit = true;
                        }
                    }
                    if (best_sw_m > 100) return pen + 20.0;
                    return pen + best_sw_m * 5.0;
                } else if (mode == 2) {
                    int best_fm = 1e9;
                    for (int u = 0; u < nw; ++u) {
                        if (st[u].delta - st[u].b_v == best_f) {
                            best_fm = min(best_fm, st[u].margin);
                            if (min_delta == 0 && st[u].margin < 0) hit = true;
                        }
                    }
                    return pen + best_fm * 5.0;
                } else if (mode == 3) {
                    int best_tm = 1e9;
                    for (int u = 0; u < nw; ++u) {
                        if (make_pair(st[u].delta, st[u].s_z) == best_tie) {
                            best_tm = min(best_tm, st[u].margin);
                            if (min_delta == 0 && st[u].margin < 0) hit = true;
                        }
                    }
                    return pen + best_tm * 5.0;
                } else {
                    int best_bm = 1e9;
                    for (int u = 0; u < nw; ++u) {
                        if (st[u].b_v == 1 && st[u].delta == best_b1) {
                            best_bm = min(best_bm, st[u].margin);
                            if (min_delta == 0 && st[u].margin < 0) hit = true;
                        }
                    }
                    return pen + best_bm * 5.0;
                }
            };

            bool hit = false;
            double cur_sc = score_fn(D, hit);
            if (hit) { found = 1; }
            for (int step = 0; step < steps_per_cfg && !found; ++step) {
                Digraph N = D;
                int move = rng() % 3;
                if (move == 0) {
                    int u = rng() % nw;
                    uint64_t ow = N.out[u] & Wmask;
                    vector<int> outs, nonouts;
                    for (int v = 0; v < nw; ++v) if (v != u) {
                        if ((ow >> v) & 1ULL) outs.push_back(v);
                        else if (digons || !((N.out[v] >> u) & 1ULL)) nonouts.push_back(v);
                    }
                    if (outs.empty() || nonouts.empty()) continue;
                    int v1 = outs[rng() % outs.size()];
                    int v2 = nonouts[rng() % nonouts.size()];
                    N.del_arc(u, v1);
                    N.add_arc(u, v2);
                } else if (move == 1) {
                    int u = rng() % nw;
                    int b_u = __builtin_popcountll(N.out[u] & Zmask);
                    int a_u = __builtin_popcountll(N.out[u] & Wmask);
                    if (b_u == 1) continue;
                    if (a_u == 2) {
                        vector<int> nonouts;
                        for (int v = 0; v < nw; ++v) if (v != u && !((N.out[u] >> v) & 1ULL))
                            if (digons || !((N.out[v] >> u) & 1ULL)) nonouts.push_back(v);
                        if (nonouts.empty()) continue;
                        N.add_arc(u, nonouts[rng() % nonouts.size()]);
                    } else {
                        vector<int> outs;
                        for (int v = 0; v < nw; ++v) if ((N.out[u] >> v) & 1ULL) outs.push_back(v);
                        N.del_arc(u, outs[rng() % outs.size()]);
                    }
                } else {
                    int u = rng() % nw, v = rng() % nw;
                    if (u == v) continue;
                    uint64_t zu = N.out[u] & Zmask, zv = N.out[v] & Zmask;
                    if (zu == zv) continue;
                    if (zu) { int z = __builtin_ctzll(zu); N.del_arc(u, z); }
                    if (zv) { int z = __builtin_ctzll(zv); N.del_arc(v, z); }
                    if (zu) { int z = __builtin_ctzll(zu); N.add_arc(v, z); }
                    if (zv) { int z = __builtin_ctzll(zv); N.add_arc(u, z); }
                    for (int w : {u, v}) {
                        int bw = __builtin_popcountll(N.out[w] & Zmask);
                        int aw = __builtin_popcountll(N.out[w] & Wmask);
                        if (aw + bw > 3) {
                            vector<int> outs;
                            for (int q = 0; q < nw; ++q) if ((N.out[w] >> q) & 1ULL) outs.push_back(q);
                            N.del_arc(w, outs[rng() % outs.size()]);
                        }
                    }
                }
                if (!is_valid_bmax1(N, nw, nz, digons)) continue;
                bool nhit = false;
                double nsc = score_fn(N, nhit);
                double T = 2.0 * pow(0.05, (double)step / steps_per_cfg);
                if (nhit || nsc <= cur_sc || exp((cur_sc - nsc) / T) > (double)(rng() % 1000000) / 1000000.0) {
                    D = N;
                    cur_sc = nsc;
                    if (nhit) {
                        found = 1;
                        cout << "  [FOUND HIT for " << names[mode] << " digons=" << digons << " nw=" << nw << " nz=" << nz << "]\n";
                        for (int i = 0; i < nw; ++i) {
                            auto s = eval_clow(D, i, Wmask, Zmask);
                            cout << "    v=" << i << " out={";
                            for (int j = 0; j < n; ++j) if ((D.out[i]>>j)&1) cout << j << ",";
                            cout << "} delta=" << s.delta << " m=" << s.margin << " sw=" << s.s_w << " sz=" << s.s_z << " b=" << s.b_v << "\n";
                        }
                    }
                }
            }
        }
    }
    cout << "SA " << names[mode] << " (digons=" << digons << "): evals=" << evals
         << " delta0_evals=" << delta0_evals << " found=" << found << "\n";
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
    for (uint64_t q = Q; q; q &= q - 1) {
        int u = __builtin_ctzll(q);
        if (D.out[u] & Q) return false;
        n1 |= D.out[u];
    }
    uint64_t n2 = 0;
    for (uint64_t it = n1; it; it &= it - 1) n2 |= D.out[__builtin_ctzll(it)];
    uint64_t all = (1ULL << D.n) - 1ULL;
    return ((Q | n1 | n2) & all) == all;
}
uint64_t nplus_closed(const Digraph& D, uint64_t Q) {
    uint64_t res = Q;
    for (uint64_t q = Q; q; q &= q - 1) res |= D.out[__builtin_ctzll(q)];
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

void inspect_target2_hard() {
    cout << "\n=== TARGET 2: Inspecting 2-Acyclic hard cases ===\n";
    mt19937_64 rng(12345);
    int printed = 0;
    long long total = 0, fail_4 = 0, fail_all_disj = 0;
    for (int n : {6, 7, 8, 9}) {
        for (int tr = 0; tr < 4000; ++tr) {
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
            for (int i = 0; i < n1; ++i)
                for (int j = n1; j < n; ++j) {
                    int r = rng() % 100;
                    if (r < p_cross / 2) D.add_arc(i, j);
                    else if (r < p_cross) D.add_arc(j, i);
                }
            bool sf = true;
            for (int u = 0; u < n; ++u) if (D.in[u] == 0) { sf = false; break; }
            if (!sf) continue;
            total++;
            uint64_t all = (1ULL << n) - 1ULL;
            uint64_t Q1a = build_2okp_qk(D, all, A1, A2, t1, t2);
            uint64_t Q2a_s = build_2okp_qk(D, all & ~Q1a, A1, A2, t1, t2);
            uint64_t Q2a_r = build_2okp_qk(D, all & ~Q1a, A2, A1, t2, t1);
            uint64_t Q1b = build_2okp_qk(D, all, A2, A1, t2, t1);
            uint64_t Q2b_s = build_2okp_qk(D, all & ~Q1b, A2, A1, t2, t1);
            uint64_t Q2b_r = build_2okp_qk(D, all & ~Q1b, A1, A2, t1, t2);
            bool ok4 = (is_qk(D, Q2a_s) && (nplus_closed(D, Q1a) | nplus_closed(D, Q2a_s)) == all)
                    || (is_qk(D, Q2a_r) && (nplus_closed(D, Q1a) | nplus_closed(D, Q2a_r)) == all)
                    || (is_qk(D, Q2b_s) && (nplus_closed(D, Q1b) | nplus_closed(D, Q2b_s)) == all)
                    || (is_qk(D, Q2b_r) && (nplus_closed(D, Q1b) | nplus_closed(D, Q2b_r)) == all);
            if (!ok4) {
                fail_4++;
                vector<uint64_t> qks;
                for (uint64_t m = 1; m <= all; ++m) if (is_qk(D, m)) qks.push_back(m);
                bool has_pair = false;
                bool Q1a_has_partner = false, Q1b_has_partner = false;
                for (auto q : qks) {
                    if ((q & Q1a) == 0 && (nplus_closed(D, Q1a) | nplus_closed(D, q)) == all) Q1a_has_partner = true;
                    if ((q & Q1b) == 0 && (nplus_closed(D, Q1b) | nplus_closed(D, q)) == all) Q1b_has_partner = true;
                }
                for (size_t i = 0; i < qks.size() && !has_pair; ++i)
                    for (size_t j = i + 1; j < qks.size() && !has_pair; ++j)
                        if ((qks[i] & qks[j]) == 0 && (nplus_closed(D, qks[i]) | nplus_closed(D, qks[j])) == all)
                            has_pair = true;
                if (!has_pair) fail_all_disj++;
                if (printed < 4) {
                    printed++;
                    cout << "  Hard case n=" << n << " n1=" << n1 << " #QKs=" << qks.size()
                         << " has_pair=" << has_pair
                         << " Q1a_partner=" << Q1a_has_partner
                         << " Q1b_partner=" << Q1b_has_partner << "\n";
                    cout << "    Q1a=" << bitset<10>(Q1a) << " Q1b=" << bitset<10>(Q1b) << "\n";
                }
            }
        }
    }
    cout << "total=" << total << " fail_4=" << fail_4 << " fail_all_disj=" << fail_all_disj << "\n";
}

int main() {
    for (int mode = 0; mode <= 4; ++mode) {
        run_sa_t1(mode, 0, 4000);
        run_sa_t1(mode, 1, 4000);
    }
    inspect_target2_hard();
    return 0;
}
