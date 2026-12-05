#include <bits/stdc++.h>
using namespace std;

using Mask = uint32_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sf(Mask sub) const {
        for (int v = 0; v < n; ++v) {
            if ((sub >> v) & 1u) {
                if ((in[v] & sub) == 0) return false;
            }
        }
        return true;
    }
    bool is_sc() const {
        Mask all = (1u << n) - 1u;
        Mask vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            Mask nxt = out[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            Mask nxt = in[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == all;
    }
};

Digraph gen_rand_ori_sc_d3(int n, bool cap_in, mt19937_64 &rng) {
    while (true) {
        Digraph D(n);
        vector<int> deg(n, 0);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < n; ++i) {
            int u = perm[i], v = perm[(i + 1) % n];
            D.add_arc(u, v);
            if (cap_in) deg[v]++; else deg[u]++;
        }
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (!((D.out[u] >> v) & 1u) && !((D.out[v] >> u) & 1u))
                    pairs.push_back({u, v});
        shuffle(pairs.begin(), pairs.end(), rng);
        uniform_real_distribution<double> ud(0.15, 0.85);
        double p = ud(rng);
        uniform_real_distribution<double> u01(0.0, 1.0);
        for (auto [u, v] : pairs) {
            if (u01(rng) > p) continue;
            if (rng() & 1) swap(u, v);
            int key = cap_in ? v : u;
            if (deg[key] < 3) {
                D.add_arc(u, v);
                deg[key]++;
            } else {
                int key2 = cap_in ? u : v;
                if (deg[key2] < 3) {
                    D.add_arc(v, u);
                    deg[key2]++;
                }
            }
        }
        if (D.is_sc()) return D;
    }
}

bool has_proper_module(const Digraph &D) {
    int n = D.n;
    Mask all = (1u << n) - 1u;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            Mask M = (1u << u) | (1u << v);
            bool changed = true;
            while (changed) {
                changed = false;
                Mask outM = all & ~M;
                for (int x = 0; x < n; ++x) {
                    if (!((outM >> x) & 1u)) continue;
                    Mask x_to_M = D.out[x] & M;
                    Mask M_to_x = D.in[x] & M;
                    if ((x_to_M != 0 && x_to_M != M) || (M_to_x != 0 && M_to_x != M)) {
                        M |= (1u << x);
                        changed = true;
                    }
                }
            }
            if (M != all) return true;
        }
    }
    return false;
}

bool has_pair_5050(const Digraph &D) {
    int n = D.n;
    Mask all = (1u << n) - 1u;
    vector<Mask> Nplus(n), N2plus(n), Nclosed(n), Nminus_only(n), H(n);
    vector<bool> Hsf(n);
    for (int u = 0; u < n; ++u) {
        Nplus[u] = D.out[u] | (1u << u);
        Mask r2 = Nplus[u];
        for (int x = 0; x < n; ++x) if ((D.out[u] >> x) & 1u) r2 |= D.out[x];
        N2plus[u] = r2;
        Nclosed[u] = D.out[u] | D.in[u] | (1u << u);
        Nminus_only[u] = D.in[u] & ~Nplus[u];
        H[u] = all & ~Nclosed[u];
        Hsf[u] = D.is_sf(H[u]);
    }
    for (int u = 0; u < n; ++u) {
        if (!Hsf[u]) continue;
        if ((Nminus_only[u] & ~N2plus[u]) != 0) continue;
        for (int v = u + 1; v < n; ++v) {
            if (!((Nclosed[u] >> v) & 1u)) continue;
            if (!Hsf[v]) continue;
            if ((Nminus_only[v] & ~N2plus[v]) != 0) continue;
            if ((Nminus_only[u] & ~Nplus[v]) == 0 && (Nminus_only[v] & ~Nplus[u]) == 0)
                return true;
        }
    }
    return false;
}

bool has_half_blocker(const Digraph &D, Mask sub, Mask A, Mask B) {
    if (B == 0) return true;
    if (__builtin_popcount(B) == 1) return true;
    int n = D.n;
    for (int c = 0; c < n; ++c) {
        if (!((sub >> c) & 1u)) continue;
        Mask U = ((D.in[c] | (1u << c)) & sub) & ~A;
        if (U & B) continue;
        bool ok = true;
        for (int b = 0; b < n; ++b) {
            if (!((B >> b) & 1u)) continue;
            Mask adj_b = (D.out[b] | D.in[b]) & sub;
            if ((U & ~adj_b) != 0) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}

bool relaxed_2reach_b(const Digraph &D, Mask sub, Mask A, int b) {
    if (D.out[b] & A) return true;
    int n = D.n;
    Mask N_b_closed = ((D.out[b] | D.in[b]) & sub) | (1u << b);
    for (int a = 0; a < n; ++a) {
        if (!((A >> a) & 1u)) continue;
        Mask in_a = D.in[a] & sub;
        Mask in_a_closed = in_a | (1u << a);
        Mask in2_a = 0;
        for (int w = 0; w < n; ++w)
            if ((in_a >> w) & 1u) in2_a |= (D.in[w] & sub);
        if ((in2_a >> b) & 1u) continue;
        Mask pure_in2 = in2_a & ~in_a_closed;
        if ((pure_in2 & ~N_b_closed) == 0) return true;
    }
    return false;
}

bool relaxed_2reach_b_strong(const Digraph &D, Mask sub, Mask A, int b) {
    if (D.out[b] & A) return true;
    int n = D.n;
    Mask N_b_closed = ((D.out[b] | D.in[b]) & sub) | (1u << b);
    Mask in_A = 0;
    for (int a = 0; a < n; ++a) if ((A >> a) & 1u) in_A |= (D.in[a] & sub);
    Mask good_reach = in_A | A;
    for (int a = 0; a < n; ++a) {
        if (!((A >> a) & 1u)) continue;
        Mask in_a = D.in[a] & sub;
        Mask in2_a = 0;
        for (int w = 0; w < n; ++w)
            if ((in_a >> w) & 1u) in2_a |= (D.in[w] & sub);
        if ((in2_a >> b) & 1u) continue;
        Mask bad_in2 = in2_a & ~good_reach;
        if ((bad_in2 & ~N_b_closed) == 0) return true;
    }
    return false;
}

struct T31Diag {
    bool hit = false;
    bool strict_31plus = false;
    bool has_sf_del = false;
    bool has_2r_ok_no_hb = false;
    bool has_hb_ok_no_2r = false;
};

T31Diag check_thm31plus(const Digraph &D) {
    T31Diag res;
    int n = D.n;
    Mask all = (1u << n) - 1u;
    for (int k = 0; k < n; ++k) {
        Mask H = all & ~(1u << k);
        if (!D.is_sf(H)) continue;
        res.has_sf_del = true;
        Mask A = D.in[k] & H;
        Mask B = (D.out[k] & H) & ~A;
        bool hb = has_half_blocker(D, H, A, B);
        bool r2_strict = true, r2_rel = true;
        for (int b = 0; b < n; ++b) {
            if (!((B >> b) & 1u)) continue;
            if ((D.out[b] & A) == 0) r2_strict = false;
            if (!relaxed_2reach_b(D, H, A, b)) { r2_rel = false; break; }
        }
        if (hb && r2_rel) {
            res.hit = true;
            if (!r2_strict) res.strict_31plus = true;
        }
        if (r2_rel && !hb) res.has_2r_ok_no_hb = true;
        if (hb && !r2_rel) res.has_hb_ok_no_2r = true;
    }
    return res;
}

bool check_thm33(const Digraph &D) {
    int n = D.n;
    Mask all = (1u << n) - 1u;
    for (int k = 0; k < n; ++k) {
        Mask Dmk = all & ~(1u << k);
        Mask S = 0;
        for (int v = 0; v < n; ++v) {
            if (v == k) continue;
            if ((D.in[v] & Dmk) == 0) S |= (1u << v);
        }
        if (S == 0) continue;
        Mask H = Dmk & ~S;
        if (H == 0) return true;
        if (!D.is_sf(H)) continue;
        Mask A = D.in[k] & H;
        Mask B = (D.out[k] & H) & ~A;
        Mask BS = 0;
        for (int s = 0; s < n; ++s) if ((S >> s) & 1u) BS |= (D.out[s] & H);
        bool digon_S = (D.in[k] & S) != 0;
        if (B != 0) {
            if (!has_half_blocker(D, H, A, B)) continue;
            if (!digon_S) {
                bool r2 = true;
                for (int b = 0; b < n; ++b)
                    if (((B >> b) & 1u) && !relaxed_2reach_b(D, H, A, b)) { r2 = false; break; }
                if (!r2) continue;
            }
            Mask BS_noA = BS & ~A;
            if (BS_noA & B) continue;
            bool adj_ok = true;
            for (int b = 0; b < n; ++b) {
                if (!((B >> b) & 1u)) continue;
                Mask adj_b = (D.out[b] | D.in[b]) & H;
                if ((BS_noA & ~adj_b) != 0) { adj_ok = false; break; }
            }
            if (!adj_ok) continue;
        }
        if (BS == 0) return true;
        if (digon_S && has_half_blocker(D, H, 0, BS)) return true;
        for (int a = 0; a < n; ++a) {
            if (!((A >> a) & 1u)) continue;
            Mask Ua = (D.in[a] | (1u << a)) & H;
            if (Ua & BS) continue;
            bool ok = true;
            for (int b = 0; b < n; ++b) {
                if (!((BS >> b) & 1u)) continue;
                Mask adj_b = (D.out[b] | D.in[b]) & H;
                if ((Ua & ~adj_b) != 0) { ok = false; break; }
            }
            if (ok) return true;
        }
    }
    return false;
}

bool check_partial_drop(const Digraph &D, bool allow_hb) {
    int n = D.n;
    Mask all = (1u << n) - 1u;
    vector<Mask> isets;
    for (int u = 0; u < n; ++u) isets.push_back(1u << u);
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            if (!((D.out[u] >> v) & 1u) && !((D.out[v] >> u) & 1u))
                isets.push_back((1u << u) | (1u << v));
    int m = isets.size();
    vector<Mask> Np(m), Di(m);
    vector<bool> ok_set(m, false);
    for (int i = 0; i < m; ++i) {
        Mask A = isets[i];
        Mask np = A;
        for (int u = 0; u < n; ++u) if ((A >> u) & 1u) np |= D.out[u];
        Np[i] = np;
        Di[i] = all & ~np;
        if (!D.is_sf(Di[i])) continue;
        bool ok = true;
        for (int u = 0; u < n; ++u) {
            if (!((A >> u) & 1u)) continue;
            Mask M = D.in[u] & Di[i];
            if (!allow_hb) {
                if (__builtin_popcount(M) > 1) { ok = false; break; }
            } else {
                if (!has_half_blocker(D, Di[i], 0, M)) { ok = false; break; }
            }
        }
        ok_set[i] = ok;
    }
    for (int i = 0; i < m; ++i) {
        if (!ok_set[i]) continue;
        for (int j = i + 1; j < m; ++j) {
            if (!ok_set[j]) continue;
            if (isets[i] & isets[j]) continue;
            if ((isets[j] & ~Np[i]) == 0 && (isets[i] & ~Np[j]) == 0)
                return true;
        }
    }
    return false;
}

bool check_thm31_strong(const Digraph &D) {
    int n = D.n;
    Mask all = (1u << n) - 1u;
    for (int k = 0; k < n; ++k) {
        Mask H = all & ~(1u << k);
        if (!D.is_sf(H)) continue;
        Mask A = D.in[k] & H;
        Mask B = (D.out[k] & H) & ~A;
        if (!has_half_blocker(D, H, A, B)) continue;
        bool ok = true;
        for (int b = 0; b < n; ++b)
            if (((B >> b) & 1u) && !relaxed_2reach_b_strong(D, H, A, b)) { ok = false; break; }
        if (ok) return true;
    }
    return false;
}

bool check_thm31_k2(const Digraph &D) {
    int n = D.n;
    Mask all = (1u << n) - 1u;
    for (int k1 = 0; k1 < n; ++k1) {
        for (int k2 = k1 + 1; k2 < n; ++k2) {
            if (((D.out[k1] | D.in[k1]) >> k2) & 1u) continue;
            Mask H = all & ~((1u << k1) | (1u << k2));
            if (!D.is_sf(H)) continue;
            bool ok = true;
            for (int k : {k1, k2}) {
                Mask A = D.in[k] & H;
                Mask B = (D.out[k] & H) & ~A;
                if (!has_half_blocker(D, H, A, B)) { ok = false; break; }
                for (int b = 0; b < n; ++b)
                    if (((B >> b) & 1u) && !relaxed_2reach_b_strong(D, H, A, b)) { ok = false; break; }
                if (!ok) break;
            }
            if (ok) return true;
        }
    }
    return false;
}

bool check_c3_partial_drop(const Digraph &D, bool allow_hb) {
    int n = D.n;
    Mask all = (1u << n) - 1u;
    vector<bool> ok_v(n, false);
    for (int u = 0; u < n; ++u) {
        Mask Du = all & ~(D.out[u] | (1u << u));
        if (!D.is_sf(Du)) continue;
        Mask M = D.in[u] & Du;
        ok_v[u] = allow_hb ? has_half_blocker(D, Du, 0, M) : (__builtin_popcount(M) <= 1);
    }
    for (int a = 0; a < n; ++a) {
        if (!ok_v[a]) continue;
        for (int b = a + 1; b < n; ++b) {
            if (!ok_v[b]) continue;
            for (int c = a + 1; c < n; ++c) {
                if (c == b || !ok_v[c]) continue;
                if (((D.out[a] >> b) & 1u) && ((D.out[b] >> c) & 1u) && ((D.out[c] >> a) & 1u))
                    return true;
            }
        }
    }
    return false;
}

bool check_cycle_partial_drop(const Digraph &D, bool allow_hb) {
    int n = D.n;
    Mask all = (1u << n) - 1u;
    Mask good = 0;
    for (int u = 0; u < n; ++u) {
        Mask Du = all & ~(D.out[u] | (1u << u));
        if (!D.is_sf(Du)) continue;
        Mask M = D.in[u] & Du;
        bool ok = allow_hb ? has_half_blocker(D, Du, 0, M) : (__builtin_popcount(M) <= 1);
        if (ok) good |= (1u << u);
    }
    if (good == 0) return false;
    Mask rem = good;
    while (rem) {
        bool removed = false;
        for (int u = 0; u < n; ++u) {
            if (((rem >> u) & 1u) && ((D.in[u] & rem) == 0)) {
                rem &= ~(1u << u);
                removed = true;
            }
        }
        if (!removed) return true;
    }
    return false;
}

void run_bench(int n, bool cap_in, int N, uint64_t seed) {
    mt19937_64 rng(seed);
    int c_mod = 0, c_p50 = 0, c_31p = 0, c_33 = 0, c_pd205 = 0;
    int c_base_any = 0;
    int c_31str = 0, c_k2 = 0, c_hbpd = 0, c_c3pd = 0, c_cycpd_1 = 0, c_cycpd_hb = 0;
    int c_new_any = 0;
    int esc = 0, esc_no_sf = 0, esc_2r_no_hb = 0, esc_hb_no_2r = 0;
    int esc_c3pd = 0, esc_cycpd_hb = 0, esc_hbpd = 0, esc_31str = 0, esc_k2 = 0;
    int esc_min_dout_sum = 0, esc_min_din_sum = 0, esc_c3_sum = 0;

    for (int it = 0; it < N; ++it) {
        Digraph D = gen_rand_ori_sc_d3(n, cap_in, rng);
        bool mod = has_proper_module(D);
        bool p50 = has_pair_5050(D);
        auto d31 = check_thm31plus(D);
        bool t31p = d31.hit;
        bool t33 = check_thm33(D);
        bool pd205 = check_partial_drop(D, false);

        if (mod) c_mod++;
        if (p50) c_p50++;
        if (t31p) c_31p++;
        if (t33) c_33++;
        if (pd205) c_pd205++;
        bool base = mod || p50 || t31p || t33 || pd205;
        if (base) c_base_any++;

        bool t31str = check_thm31_strong(D);
        bool tk2 = check_thm31_k2(D);
        bool hbpd = check_partial_drop(D, true);
        bool c3pd = check_c3_partial_drop(D, true);
        bool cyc1 = check_cycle_partial_drop(D, false);
        bool cychb = check_cycle_partial_drop(D, true);

        if (t31str) c_31str++;
        if (tk2) c_k2++;
        if (hbpd) c_hbpd++;
        if (c3pd) c_c3pd++;
        if (cyc1) c_cycpd_1++;
        if (cychb) c_cycpd_hb++;

        bool new_any = base || t31str || tk2 || hbpd || cychb;
        if (new_any) c_new_any++;

        if (!base) {
            esc++;
            if (!d31.has_sf_del) esc_no_sf++;
            if (d31.has_2r_ok_no_hb) esc_2r_no_hb++;
            if (d31.has_hb_ok_no_2r) esc_hb_no_2r++;
            if (t31str) esc_31str++;
            if (tk2) esc_k2++;
            if (hbpd) esc_hbpd++;
            if (c3pd) esc_c3pd++;
            if (cychb) esc_cycpd_hb++;
            int mdout = n, mdin = n, c3 = 0;
            for (int u = 0; u < n; ++u) {
                mdout = min(mdout, __builtin_popcount(D.out[u]));
                mdin = min(mdin, __builtin_popcount(D.in[u]));
            }
            for (int a = 0; a < n; ++a)
                for (int b = a + 1; b < n; ++b)
                    for (int c = a + 1; c < n; ++c)
                        if (c != b && ((D.out[a] >> b) & 1u) && ((D.out[b] >> c) & 1u) && ((D.out[c] >> a) & 1u))
                            c3++;
            esc_min_dout_sum += mdout;
            esc_min_din_sum += mdin;
            esc_c3_sum += c3;
        }
    }
    cout << fixed << setprecision(1);
    cout << "=== " << (cap_in ? "Delta^-<=3" : "Delta^+<=3") << " ori SC n=" << n << " (N=" << N << ") ===\n";
    cout << "  Base: Mod=" << 100.0*c_mod/N << "% P50=" << 100.0*c_p50/N
         << "% 3.1+=" << 100.0*c_31p/N << "% 3.3=" << 100.0*c_33/N
         << "% PD205=" << 100.0*c_pd205/N << "% | BASE_ANY=" << 100.0*c_base_any/N << "% (esc=" << esc << ")\n";
    cout << "  New:  3.1++=" << 100.0*c_31str/N << "% K2=" << 100.0*c_k2/N
         << "% HB-PD=" << 100.0*c_hbpd/N << "% C3-PD=" << 100.0*c_c3pd/N
         << "% Cyc1-PD=" << 100.0*c_cycpd_1/N << "% CycHB-PD=" << 100.0*c_cycpd_hb/N
         << "% | NEW_ANY=" << 100.0*c_new_any/N << "%\n";
    if (esc > 0) {
        cout << "  Escaper anatomy (" << esc << "): no_sf_del=" << esc_no_sf
             << ", 2r_ok_no_hb=" << esc_2r_no_hb << ", hb_ok_no_2r=" << esc_hb_no_2r
             << ", avg_delta+=" << (double)esc_min_dout_sum/esc
             << ", avg_delta-=" << (double)esc_min_din_sum/esc
             << ", avg_C3=" << (double)esc_c3_sum/esc << "\n";
        cout << "  Escapers killed by: 3.1++=" << esc_31str << ", K2=" << esc_k2
             << ", HB-PD=" << esc_hbpd << ", C3-PD=" << esc_c3pd
             << ", CycHB-PD=" << esc_cycpd_hb << "\n";
    }
}

int main() {
    for (int n : {10, 11, 12}) run_bench(n, false, 2000, 209000 + n);
    for (int n : {10, 11, 12}) run_bench(n, true,  2000, 209100 + n);
    return 0;
}
