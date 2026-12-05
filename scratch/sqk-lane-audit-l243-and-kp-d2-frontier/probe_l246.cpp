#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sf(u32 mask) const {
        for (u32 m = mask; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((in[v] & mask) == 0) return false;
        }
        return true;
    }
    bool is_sf() const { return is_sf((1u << n) - 1); }
};

bool find_out_kernel(const Digraph& D, u32 mask, u32& ker, mt19937* rng = nullptr) {
    function<bool(u32, u32, u32)> dfs = [&](u32 K, u32 dom, u32 avail) -> bool {
        u32 undom = mask & ~dom;
        if (undom == 0) { ker = K; return true; }
        int best_v = -1, best_cnt = 1e9;
        for (u32 m = undom; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            u32 cands = (D.in[v] & avail) | ((avail >> v & 1u) ? (1u << v) : 0u);
            if (cands == 0) return false;
            int cnt = __builtin_popcount(cands);
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_v = v;
                if (cnt == 1) break;
            }
        }
        u32 cands = (D.in[best_v] & avail) | ((avail >> best_v & 1u) ? (1u << best_v) : 0u);
        vector<int> clist;
        for (u32 m = cands; m; m &= m - 1) clist.push_back(__builtin_ctz(m));
        if (rng && clist.size() > 1) shuffle(clist.begin(), clist.end(), *rng);
        for (int u : clist) {
            u32 nK = K | (1u << u);
            u32 ndom = dom | (1u << u) | (D.out[u] & mask);
            u32 navail = avail & ~((1u << u) | D.out[u] | D.in[u]);
            if (dfs(nK, ndom, navail)) return true;
        }
        return false;
    };
    return dfs(0, 0, mask);
}

bool find_two_kp(const Digraph& D, u32& U_out, u32& T_out) {
    int n = D.n;
    u32 all = (1u << n) - 1;
    vector<uint8_t> has_ker(1u << n, 0);
    has_ker[0] = 1;
    for (u32 m = 1; m <= all; ++m) {
        u32 k = 0;
        has_ker[m] = find_out_kernel(D, m, k, nullptr) ? 1 : 0;
    }
    vector<uint8_t> okp(1u << n, 1);
    for (u32 m = 1; m <= all; ++m) {
        if (!has_ker[m]) { okp[m] = 0; continue; }
        for (int i = 0; i < n; ++i) {
            if ((m >> i) & 1u) {
                if (!okp[m ^ (1u << i)]) { okp[m] = 0; break; }
            }
        }
    }
    for (u32 u = 0; u <= all; ++u) {
        u32 t = all ^ u;
        if (u > t) continue;
        if (okp[u] && okp[t]) {
            U_out = u; T_out = t;
            return true;
        }
    }
    return false;
}

bool is_indep(const Digraph& D, u32 S) {
    for (u32 m = S; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        if (D.out[v] & S) return false;
    }
    return true;
}

u32 closed_out(const Digraph& D, u32 S, u32 mask) {
    u32 res = S;
    for (u32 m = S; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        res |= (D.out[v] & mask);
    }
    return res;
}

bool is_qk(const Digraph& D, u32 Q, u32 mask) {
    if (!is_indep(D, Q)) return false;
    u32 d1 = closed_out(D, Q, mask);
    u32 d2 = closed_out(D, d1, mask);
    return d2 == mask;
}

bool has_d2(const Digraph& D, u32& Q1_out, u32& Q2_out) {
    int n = D.n;
    u32 all = (1u << n) - 1;
    vector<u32> qks;
    function<void(int, u32)> gen = [&](int idx, u32 cur) {
        if (idx == n) {
            if (cur && is_qk(D, cur, all)) qks.push_back(cur);
            return;
        }
        gen(idx + 1, cur);
        if (((D.out[idx] | D.in[idx]) & cur) == 0) {
            gen(idx + 1, cur | (1u << idx));
        }
    };
    gen(0, 0);
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0) {
                Q1_out = qks[i]; Q2_out = qks[j];
                return true;
            }
        }
    }
    return false;
}

struct Thm22Res {
    bool ok;
    bool violated_no_utu;
    int steps;
    int T0_size;
    u32 U_final, T_final, Q1, Q2;
};

Thm22Res run_thm22(const Digraph& D, u32 H_mask, u32 U, u32 T, mt19937* rng = nullptr, bool random_P = false, bool seq_S = false) {
    Thm22Res res{true, false, 0, 0, 0, 0, 0, 0};
    bool changed = true;
    while (changed) {
        changed = false;
        for (u32 m = U; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            if ((D.in[u] & T) == 0) {
                U ^= (1u << u);
                T |= (1u << u);
                changed = true;
                break;
            }
        }
    }
    res.T0_size = __builtin_popcount(T);
    u32 moved_U_to_T = 0;

    while (true) {
        u32 K2 = 0;
        if (!find_out_kernel(D, T, K2, rng)) {
            res.ok = false;
            return res;
        }
        u32 outU = 0;
        for (u32 m = U; m; m &= m - 1) outU |= D.out[__builtin_ctz(m)];
        u32 X = T & ~outU;
        u32 srcX = 0;
        for (u32 m = X; m; m &= m - 1) {
            int x = __builtin_ctz(m);
            if ((D.in[x] & X) == 0) srcX |= (1u << x);
        }
        u32 P_full = K2 & srcX;
        if (P_full == 0) {
            u32 W = U | (X & ~K2);
            u32 Q2 = 0;
            if (!find_out_kernel(D, W, Q2, rng)) {
                res.ok = false;
                return res;
            }
            res.U_final = U; res.T_final = T;
            res.Q1 = K2; res.Q2 = Q2;
            bool sp = ((K2 & Q2) == 0) && is_indep(D, K2) && is_indep(D, Q2)
                      && ((closed_out(D, K2, H_mask) | closed_out(D, Q2, H_mask)) == H_mask)
                      && is_qk(D, K2, H_mask) && is_qk(D, Q2, H_mask);
            if (!sp) res.ok = false;
            return res;
        }
        u32 P = P_full;
        if (random_P && rng) {
            vector<int> pv;
            for (u32 m = P_full; m; m &= m - 1) pv.push_back(__builtin_ctz(m));
            int pick = (*rng)() % pv.size();
            P = (1u << pv[pick]);
            for (int x : pv) if ((*rng)() & 1) P |= (1u << x);
        }
        if (P & moved_U_to_T) {
            res.violated_no_utu = true;
            res.ok = false;
            return res;
        }
        u32 T_minus_P = T & ~P;
        u32 S = 0;
        if (!seq_S) {
            for (u32 m = U; m; m &= m - 1) {
                int u = __builtin_ctz(m);
                if ((D.in[u] & T_minus_P) == 0) S |= (1u << u);
            }
        } else {
            u32 curT = T_minus_P;
            u32 curU = U;
            bool ch = true;
            while (ch) {
                ch = false;
                for (u32 m = curU; m; m &= m - 1) {
                    int u = __builtin_ctz(m);
                    if ((D.in[u] & curT) == 0) {
                        S |= (1u << u);
                        curU ^= (1u << u);
                        curT |= (1u << u);
                        ch = true;
                        break;
                    }
                }
            }
        }
        moved_U_to_T |= S;
        U = (U & ~S) | P;
        T = T_minus_P | S;
        res.steps++;
        if (res.steps > D.n + 5) {
            res.ok = false;
            return res;
        }
    }
}

bool run_thm2A(const Digraph& D, u32 I_mask, u32 U0, u32 T0, int& absorptions, mt19937* rng = nullptr) {
    u32 H = U0 | T0;
    u32 R = I_mask;
    u32 U = U0, T = T0;
    absorptions = 0;
    while (true) {
        auto r = run_thm22(D, H, U, T, rng, false, false);
        if (!r.ok) return false;
        u32 A = 0, B = 0;
        for (u32 m = R; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & r.U_final) == 0) A |= (1u << v);
            if ((D.in[v] & r.T_final) == 0) B |= (1u << v);
        }
        if (A & B) return false;
        if ((A | B) == 0) {
            u32 all = (1u << D.n) - 1;
            return ((r.Q1 & r.Q2) == 0) && is_qk(D, r.Q1, all) && is_qk(D, r.Q2, all);
        }
        U = r.U_final | A;
        T = r.T_final | B;
        H = U | T;
        R &= ~(A | B);
        absorptions++;
    }
}

Digraph gen_random_sf(int n, double p, mt19937& rng) {
    uniform_real_distribution<double> dist(0.0, 1.0);
    Digraph D(n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if (i != j && dist(rng) < p) D.add_arc(i, j);
    for (int i = 0; i < n; ++i) {
        if (D.in[i] == 0) {
            int u = rng() % (n - 1);
            if (u >= i) u++;
            D.add_arc(u, i);
        }
    }
    return D;
}

void add_okp_edges(Digraph& D, u32 mask, int mode, double p, mt19937& rng) {
    vector<int> vs;
    for (u32 m = mask; m; m &= m - 1) vs.push_back(__builtin_ctz(m));
    uniform_real_distribution<double> dist(0.0, 1.0);
    if (mode == 0) {
        vector<int> side(vs.size());
        for (size_t i = 0; i < vs.size(); ++i) side[i] = rng() & 1;
        for (size_t i = 0; i < vs.size(); ++i)
            for (size_t j = 0; j < vs.size(); ++j)
                if (side[i] != side[j] && dist(rng) < p) D.add_arc(vs[i], vs[j]);
    } else if (mode == 1) {
        for (size_t i = 0; i < vs.size(); ++i)
            for (size_t j = i + 1; j < vs.size(); ++j)
                if (dist(rng) < p) { D.add_arc(vs[i], vs[j]); D.add_arc(vs[j], vs[i]); }
    } else {
        shuffle(vs.begin(), vs.end(), rng);
        for (size_t i = 0; i < vs.size(); ++i)
            for (size_t j = i + 1; j < vs.size(); ++j)
                if (dist(rng) < p) D.add_arc(vs[i], vs[j]);
    }
}

int main() {
    mt19937 rng(20261205);

    int thm21_runs = 0, thm21_viol = 0, eq_T0 = 0, max_steps = 0;
    for (int trial = 0; trial < 2000; ++trial) {
        int n = 5 + (rng() % 8);
        Digraph D = gen_random_sf(n, 0.25 + 0.4 * (rng() % 100) / 100.0, rng);
        u32 all = (1u << n) - 1;
        u32 U = rng() & all;
        u32 T = all ^ U;
        if (T == 0) { T = 1; U = all ^ 1; }
        auto r = run_thm22(D, all, U, T, &rng, (trial & 1), (trial & 2));
        if (r.violated_no_utu) thm21_viol++;
        if (r.ok) {
            thm21_runs++;
            max_steps = max(max_steps, r.steps);
            if (r.steps >= r.T0_size) eq_T0++;
        }
    }
    cout << "[Test 1: Thm 2.1] completed=" << thm21_runs << " violations=" << thm21_viol
         << " max_steps=" << max_steps << " steps>=T0_size=" << eq_T0 << "\n";

    int t2a_ind_pass = 0, t2a_ind_fail = 0, max_abs_ind = 0;
    int t2a_okp_pass = 0, t2a_okp_fail = 0, max_abs_okp = 0;
    for (int trial = 0; trial < 1000; ++trial) {
        int nH = 5 + (rng() % 8);
        int nI = 2 + (rng() % 5);
        int n = nH + nI;
        Digraph D(n);
        u32 H_mask = (1u << nH) - 1;
        u32 I_mask = ((1u << n) - 1) ^ H_mask;
        u32 U0 = 0, T0 = 0;
        for (int i = 0; i < nH; ++i) {
            if (rng() & 1) U0 |= (1u << i); else T0 |= (1u << i);
        }
        if (U0 == 0) { U0 = 1; T0 ^= 1; }
        if (T0 == 0) { T0 = 1; U0 ^= 1; }
        add_okp_edges(D, U0, rng() % 3, 0.45, rng);
        add_okp_edges(D, T0, rng() % 3, 0.45, rng);
        uniform_real_distribution<double> dist(0.0, 1.0);
        for (int i = 0; i < nH; ++i)
            for (int j = 0; j < nH; ++j)
                if ((((U0 >> i) & 1) != ((U0 >> j) & 1)) && dist(rng) < 0.35)
                    D.add_arc(i, j);
        for (int i = 0; i < nH; ++i) {
            if ((D.in[i] & H_mask) == 0) {
                u32 other = ((U0 >> i) & 1) ? T0 : U0;
                vector<int> ov;
                for (u32 m = other; m; m &= m - 1) ov.push_back(__builtin_ctz(m));
                D.add_arc(ov[rng() % ov.size()], i);
            }
        }
        for (int i = nH; i < n; ++i) {
            for (int j = 0; j < nH; ++j) {
                if (dist(rng) < 0.3) D.add_arc(j, i);
                if (dist(rng) < 0.3) D.add_arc(i, j);
            }
            if ((D.in[i] & H_mask) == 0) D.add_arc(rng() % nH, i);
        }
        int abs_cnt = 0;
        bool ok = run_thm2A(D, I_mask, U0, T0, abs_cnt, &rng);
        if (ok) { t2a_ind_pass++; max_abs_ind = max(max_abs_ind, abs_cnt); }
        else t2a_ind_fail++;

        add_okp_edges(D, I_mask, rng() % 3, 0.5, rng);
        int abs_cnt2 = 0;
        bool ok2 = run_thm2A(D, I_mask, U0, T0, abs_cnt2, &rng);
        if (ok2) { t2a_okp_pass++; max_abs_okp = max(max_abs_okp, abs_cnt2); }
        else t2a_okp_fail++;
    }
    cout << "[Test 2: Thm 2.A] ind_pass=" << t2a_ind_pass << "/" << (t2a_ind_pass+t2a_ind_fail)
         << " (max_abs=" << max_abs_ind << "), okp_pass=" << t2a_okp_pass << "/" << (t2a_okp_pass+t2a_okp_fail)
         << " (max_abs=" << max_abs_okp << ")\n";

    int nonsf_H_tested = 0, nonsf_H_d2_fail = 0;
    for (int trial = 0; trial < 3000; ++trial) {
        int nH = 5 + (rng() % 5);
        int nI = 1 + (rng() % 4);
        int n = nH + nI;
        Digraph D(n);
        u32 H_mask = (1u << nH) - 1;
        u32 U0 = 0, T0 = 0;
        for (int i = 0; i < nH; ++i) { if (rng() & 1) U0 |= (1u << i); else T0 |= (1u << i); }
        add_okp_edges(D, U0, rng() % 3, 0.4, rng);
        add_okp_edges(D, T0, rng() % 3, 0.4, rng);
        uniform_real_distribution<double> dist(0.0, 1.0);
        for (int i = 0; i < nH; ++i)
            for (int j = 0; j < nH; ++j)
                if ((((U0 >> i) & 1) != ((U0 >> j) & 1)) && dist(rng) < 0.25)
                    D.add_arc(i, j);
        for (int i = nH; i < n; ++i) {
            for (int j = 0; j < nH; ++j) {
                if (dist(rng) < 0.3) D.add_arc(j, i);
                if (dist(rng) < 0.3) D.add_arc(i, j);
            }
            if ((D.in[i] & H_mask) == 0) D.add_arc(rng() % nH, i);
        }
        int src_cnt = 0;
        for (int i = 0; i < nH; ++i) {
            if ((D.in[i] & H_mask) == 0) {
                src_cnt++;
                if (D.in[i] == 0) D.add_arc(nH + (rng() % nI), i);
            }
        }
        if (src_cnt == 0) continue;
        nonsf_H_tested++;
        u32 q1 = 0, q2 = 0;
        if (!has_d2(D, q1, q2)) nonsf_H_d2_fail++;
    }
    cout << "[Test 3: I indep + non-SF Two-KP H] tested=" << nonsf_H_tested << " D2_fails=" << nonsf_H_d2_fail << "\n";

    int n5_non2kp = 0, n6_non2kp = 0;
    for (int t = 0; t < 1024; ++t) {
        Digraph D(5);
        int bit = 0;
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j) {
                if ((t >> bit++) & 1) D.add_arc(i, j); else D.add_arc(j, i);
            }
        if (!D.is_sf()) continue;
        u32 u, v;
        if (!find_two_kp(D, u, v)) n5_non2kp++;
    }
    for (int trial = 0; trial < 20000; ++trial) {
        Digraph D = gen_random_sf(5, 0.2 + 0.6 * (rng() % 100) / 100.0, rng);
        u32 u, v;
        if (!find_two_kp(D, u, v)) n5_non2kp++;
    }
    int n6_tourn_sf = 0, n6_tourn_non2kp = 0;
    for (int t = 0; t < 32768; ++t) {
        Digraph D(6);
        int bit = 0;
        for (int i = 0; i < 6; ++i)
            for (int j = i + 1; j < 6; ++j) {
                if ((t >> bit++) & 1) D.add_arc(i, j); else D.add_arc(j, i);
            }
        if (!D.is_sf()) continue;
        n6_tourn_sf++;
        u32 u, v;
        if (!find_two_kp(D, u, v)) n6_tourn_non2kp++;
    }
    for (int trial = 0; trial < 20000; ++trial) {
        Digraph D = gen_random_sf(6, 0.2 + 0.6 * (rng() % 100) / 100.0, rng);
        u32 u, v;
        if (!find_two_kp(D, u, v)) n6_non2kp++;
    }
    cout << "[Test 4: Two-KP n<=6] n5_non2kp=" << n5_non2kp
         << " n6_tourn_sf=" << n6_tourn_sf << " n6_tourn_non2kp=" << n6_tourn_non2kp
         << " n6_rand_non2kp=" << n6_non2kp << "\n";

    int d3_tested = 0, d3_non2kp = 0, d3_non2kp_d2fail = 0, d3_non2kp_has_I_2kp = 0, d3_non2kp_has_I_sf2kp = 0;
    for (int trial = 0; trial < 12000; ++trial) {
        int n = 7 + (rng() % 4);
        Digraph D(n);
        bool in_mode = (trial & 1);
        for (int i = 0; i < n; ++i) {
            int deg = 1 + (rng() % 3);
            vector<int> cand;
            for (int j = 0; j < n; ++j) if (j != i) cand.push_back(j);
            shuffle(cand.begin(), cand.end(), rng);
            for (int k = 0; k < deg; ++k) {
                if (!in_mode) D.add_arc(i, cand[k]);
                else D.add_arc(cand[k], i);
            }
        }
        if (!D.is_sf()) continue;
        d3_tested++;
        u32 u, t;
        if (!find_two_kp(D, u, t)) {
            d3_non2kp++;
            u32 q1, q2;
            if (!has_d2(D, q1, q2)) d3_non2kp_d2fail++;
            bool found_2kp = false, found_sf2kp = false;
            for (int v = 0; v < n && !found_sf2kp; ++v) {
                Digraph DH(n - 1);
                vector<int> idx(n, -1);
                int c = 0;
                for (int i = 0; i < n; ++i) if (i != v) idx[i] = c++;
                for (int i = 0; i < n; ++i) if (i != v)
                    for (int j = 0; j < n; ++j) if (j != v && ((D.out[i] >> j) & 1))
                        DH.add_arc(idx[i], idx[j]);
                u32 hu, ht;
                if (find_two_kp(DH, hu, ht)) {
                    found_2kp = true;
                    if (DH.is_sf()) found_sf2kp = true;
                }
            }
            if (found_2kp) d3_non2kp_has_I_2kp++;
            if (found_sf2kp) d3_non2kp_has_I_sf2kp++;
        }
    }
    cout << "[Test 5: Delta^+/- <= 3] tested=" << d3_tested << " non2kp=" << d3_non2kp
         << " d2_fail=" << d3_non2kp_d2fail
         << " single_v_2kp=" << d3_non2kp_has_I_2kp
         << " single_v_sf2kp=" << d3_non2kp_has_I_sf2kp << "\n";
    return 0;
}
