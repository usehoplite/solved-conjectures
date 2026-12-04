#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    int d_out(int v) const { return __builtin_popcountll(out[v]); }
    int d_in(int v) const { return __builtin_popcountll(in[v]); }
};

struct DischResult {
    int max_t1 = -1e9;
    int max_lh = -1e9;
    int sum_pos_t1 = 0;
    double max_phi_star_net = -1e9;
    double max_phi_r13 = -1e9;
    double max_phi_r123 = -1e9;
    int max_qv1 = 0, max_qnv1 = 0;
};

DischResult eval_disch(const Digraph& D) {
    int n = D.n;
    uint64_t all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
    DischResult res;
    vector<uint64_t> S_mask(n, 0), U_mask(n, 0), A_mask(n, 0), Tinv_mask(n, 0);
    vector<int> a1(n, 1), lh_pen(n, 0), qv1(n, 0), qnv1(n, 0);

    for (int v = 0; v < n; ++v) {
        uint64_t Npv = D.out[v];
        uint64_t Npv_c = Npv | (1ULL << v);
        uint64_t Rv = all & ~Npv_c;
        uint64_t Sv = 0, r = Rv;
        while (r) {
            int s = __builtin_ctzll(r);
            r &= r - 1;
            if ((D.in[s] & ~Npv) == 0 && D.in[s] != 0) Sv |= (1ULL << s);
        }
        uint64_t NpS = 0, sm = Sv;
        while (sm) {
            int s = __builtin_ctzll(sm);
            sm &= sm - 1;
            NpS |= D.out[s];
        }
        uint64_t Tv = NpS & ~(Npv_c | Sv);
        a1[v] = ((Sv & D.in[v]) == 0) ? 1 : 0;
        S_mask[v] = Sv;
        U_mask[v] = Npv_c | Sv | Tv;
        int m = __builtin_popcountll(Npv) + __builtin_popcountll(Tv) - __builtin_popcountll(Sv) - 1 + 2 * (1 - a1[v]);
        res.max_t1 = max(res.max_t1, m);
        if (m >= 0) res.sum_pos_t1 += (m + 1);
        sm = Sv;
        while (sm) {
            int s = __builtin_ctzll(sm);
            sm &= sm - 1;
            A_mask[s] |= (1ULL << v);
        }
        uint64_t tm = Tv;
        while (tm) {
            int t = __builtin_ctzll(tm);
            tm &= tm - 1;
            Tinv_mask[t] |= (1ULL << v);
        }
    }

    for (int u = 0; u < n; ++u) {
        if (D.d_out(u) != 1) continue;
        int v = __builtin_ctzll(D.out[u]);
        uint64_t base = (1ULL << u) | D.out[u] | (1ULL << v) | D.out[v];
        uint64_t Np_uv = D.out[u] | D.out[v];
        uint64_t R = all & ~base;
        uint64_t S = 0, r = R;
        while (r) {
            int s = __builtin_ctzll(r);
            r &= r - 1;
            if ((D.in[s] & ~Np_uv) == 0 && D.in[s] != 0) S |= (1ULL << s);
        }
        uint64_t NpS = 0, sm = S;
        while (sm) {
            int s = __builtin_ctzll(sm);
            sm &= sm - 1;
            NpS |= D.out[s];
        }
        uint64_t U = base | S | NpS;
        int a_arc = (((S & D.in[u]) != 0) && ((S & D.in[v]) != 0)) ? 0 : 1;
        int m = __builtin_popcountll(U) - 2 * (__builtin_popcountll(S) + a_arc);
        res.max_lh = max(res.max_lh, m);
        if (D.d_in(u) == 1) qv1[v]++;
        else qnv1[v]++;
        if (a1[v] == 1 && !((U_mask[v] >> u) & 1ULL)) lh_pen[v] = 1;
    }
    for (int v = 0; v < n; ++v) {
        res.max_qv1 = max(res.max_qv1, qv1[v]);
        res.max_qnv1 = max(res.max_qnv1, qnv1[v]);
    }

    vector<double> phi(n, 0.0);
    for (int v = 0; v < n; ++v) {
        double s = 0.0;
        uint64_t inv = D.in[v];
        while (inv) {
            int u = __builtin_ctzll(inv);
            inv &= inv - 1;
            s += (double)__builtin_popcountll(A_mask[u]) / (double)D.d_out(u);
        }
        phi[v] = s - D.d_in(v) - __builtin_popcountll(Tinv_mask[v]) - 2.0 * (1 - a1[v]) - lh_pen[v];
    }

    vector<double> pstar = phi;
    for (int u = 0; u < n; ++u) {
        if (D.d_out(u) == 1 && D.d_in(u) == 1) {
            int v = __builtin_ctzll(D.out[u]);
            pstar[u] += 1.0;
            pstar[v] -= 1.0;
        }
    }
    for (int v = 0; v < n; ++v) res.max_phi_star_net = max(res.max_phi_star_net, pstar[v]);

    vector<double> p13 = phi;
    for (int u = 0; u < n; ++u) {
        if (D.d_out(u) == 1 && phi[u] < 0) {
            int v = __builtin_ctzll(D.out[u]);
            p13[v] += phi[u];
            p13[u] -= phi[u];
        } else if (D.d_out(u) >= 2 && D.d_in(u) == 1 && phi[u] < 0) {
            int p = __builtin_ctzll(D.in[u]);
            p13[p] += phi[u];
            p13[u] -= phi[u];
        }
    }
    for (int v = 0; v < n; ++v) res.max_phi_r13 = max(res.max_phi_r13, p13[v]);

    vector<double> p123 = p13;
    for (int p = 0; p < n; ++p) {
        if (p13[p] >= 0) continue;
        vector<int> targets;
        uint64_t np = D.out[p];
        while (np) {
            int u = __builtin_ctzll(np);
            np &= np - 1;
            if (D.d_out(u) == 1) {
                int v = __builtin_ctzll(D.out[u]);
                targets.push_back(v);
            }
        }
        if (!targets.empty()) {
            double share = p13[p] / (double)targets.size();
            p123[p] = 0.0;
            for (int v : targets) p123[v] += share;
        }
    }
    for (int v = 0; v < n; ++v) res.max_phi_r123 = max(res.max_phi_r123, p123[v]);
    return res;
}

Digraph build_layered_q2(int C) {
    int n = 10 * C;
    Digraph D(n);
    auto vid = [&](int i, int r) { return 10 * ((i % C + C) % C) + r; };
    for (int i = 0; i < C; ++i) {
        int v = vid(i, 0), p = vid(i, 1);
        int u1 = vid(i, 2), u2 = vid(i, 3);
        int w1 = vid(i, 4), w2 = vid(i, 5);
        int m1 = vid(i, 6), m2 = vid(i, 7);
        int s1 = vid(i, 8), s2 = vid(i, 9);
        int vp = vid(i - 1, 0), pp = vid(i - 1, 1);
        D.add_arc(p, u1); D.add_arc(p, u2);
        D.add_arc(u1, v); D.add_arc(u2, v);
        D.add_arc(w1, v); D.add_arc(w1, p);
        D.add_arc(w2, v); D.add_arc(w2, p);
        D.add_arc(vp, p); D.add_arc(pp, p);
        for (int x : {vp, pp}) for (int m : {m1, m2}) D.add_arc(x, m);
        for (int m : {m1, m2}) for (int w : {w1, w2}) D.add_arc(m, w);
        D.add_arc(v, s1); D.add_arc(v, s2);
        D.add_arc(s1, vid(i + 1, 6)); D.add_arc(s2, vid(i + 1, 7));
    }
    return D;
}

int main() {
    {
        auto D = build_layered_q2(3);
        auto r = eval_disch(D);
        cout << "Layered q=2 gadget (n=30): phi_star_net=" << r.max_phi_star_net
             << " phi_r13=" << r.max_phi_r13 << " phi_r123=" << r.max_phi_r123 << "\n";
    }
    mt19937_64 rng(20261208);
    double worst_r123_all = -1e9, worst_r123_lfail = -1e9;
    int lfail_cnt = 0;
    for (int rep = 0; rep < 20000; ++rep) {
        int n = 10 + (rng() % 15);
        Digraph D(n);
        for (int v = 0; v < n; ++v) {
            int din = 1 + (rng() % 4);
            int tries = 0;
            while (D.d_in(v) < din && tries < 40) {
                ++tries;
                int u = rng() % n;
                if (u != v && !D.has_arc(u, v) && !D.has_arc(v, u)) D.add_arc(u, v);
            }
        }
        for (int u = 0; u < n; ++u) {
            if (D.d_out(u) == 0) {
                for (int v = 0; v < n; ++v) {
                    if (u != v && D.d_in(v) < 4 && !D.has_arc(v, u)) { D.add_arc(u, v); break; }
                }
            }
        }
        bool ok = true;
        for (int i = 0; i < n; ++i)
            if (D.d_in(i) < 1 || D.d_in(i) > 4 || D.d_out(i) < 1) { ok = false; break; }
        if (!ok) continue;
        auto r = eval_disch(D);
        worst_r123_all = max(worst_r123_all, r.max_phi_r123);
        bool l_indep = true;
        for (int u = 0; u < n; ++u) {
            if (D.d_out(u) == 1) {
                int v = __builtin_ctzll(D.out[u]);
                if (D.d_out(v) == 1) { l_indep = false; break; }
            }
        }
        if (l_indep) {
            ++lfail_cnt;
            worst_r123_lfail = max(worst_r123_lfail, r.max_phi_r123);
        }
    }
    cout << "Random 20k: worst_r123_all=" << worst_r123_all
         << " l_indep_cnt=" << lfail_cnt << " worst_r123_l_indep=" << worst_r123_lfail << "\n";
    return 0;
}
