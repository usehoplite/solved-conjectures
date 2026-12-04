#include <bits/stdc++.h>
using namespace std;

static const int MAXN = 16;

struct Digraph {
    int n;
    uint32_t out[MAXN];
    uint32_t in[MAXN];
    int64_t w[MAXN];
};

bool has_alpha_gt_2(const Digraph& g) {
    uint32_t full = (1u << g.n) - 1;
    for (int i = 0; i < g.n; ++i) {
        uint32_t non_i = full & ~(g.out[i] | g.in[i] | (1u << i));
        uint32_t m1 = non_i >> (i + 1);
        while (m1) {
            int j = i + 1 + __builtin_ctz(m1);
            m1 &= m1 - 1;
            uint32_t non_ij = non_i & ~(g.out[j] | g.in[j] | (1u << j));
            if (non_ij >> (j + 1)) return true;
        }
    }
    return false;
}

bool is_sc(const Digraph& g) {
    uint32_t full = (1u << g.n) - 1;
    for (int start = 0; start < g.n; ++start) {
        uint32_t vis = 1u << start, front = 1u << start;
        while (front) {
            uint32_t nxt = 0;
            while (front) {
                int u = __builtin_ctz(front);
                front &= front - 1;
                nxt |= g.out[u];
            }
            nxt &= ~vis;
            vis |= nxt;
            front = nxt;
        }
        if (vis != full) return false;
    }
    return true;
}

inline int64_t mask_w(const Digraph& g, uint32_t m) {
    int64_t s = 0;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        s += g.w[u];
    }
    return s;
}

inline uint32_t out_mask(const Digraph& g, uint32_t s) {
    uint32_t r = 0;
    while (s) {
        int u = __builtin_ctz(s);
        s &= s - 1;
        r |= g.out[u];
    }
    return r;
}

bool is_qk(const Digraph& g, uint32_t q) {
    uint32_t oq = out_mask(g, q);
    if (oq & q) return false;
    uint32_t r1 = q | oq;
    uint32_t r2 = r1 | out_mask(g, oq);
    return r2 == ((1u << g.n) - 1);
}

struct RedCheck {
    bool pass_R1 = true;
    bool pass_R2 = true;
    bool pass_R3 = true;
};

RedCheck check_reductions(const Digraph& g) {
    RedCheck rc;
    uint32_t full = (1u << g.n) - 1;
    vector<uint32_t> is_list;
    for (int i = 0; i < g.n; ++i) {
        is_list.push_back(1u << i);
        for (int j = i + 1; j < g.n; ++j) {
            if (!((g.out[i] >> j) & 1) && !((g.out[j] >> i) & 1)) {
                is_list.push_back((1u << i) | (1u << j));
            }
        }
    }
    for (uint32_t S : is_list) {
        uint32_t oS = out_mask(g, S);
        uint32_t cS = S | oS;
        int64_t wS = mask_w(g, S);
        int64_t woS = mask_w(g, oS);
        if (woS <= wS) rc.pass_R1 = false;

        uint32_t rem = full & ~cS;
        uint32_t S_lock = 0;
        uint32_t tmp = S;
        while (tmp) {
            int s = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((g.in[s] & rem) == 0) S_lock |= (1u << s);
        }
        uint32_t safe_out = out_mask(g, S_lock);
        if (mask_w(g, oS & ~safe_out) <= wS + mask_w(g, safe_out)) rc.pass_R2 = false;

        for (uint32_t S0 = S; S0; S0 = (S0 - 1) & S) {
            uint32_t in_S0 = 0;
            uint32_t t = S0;
            while (t) {
                int s = __builtin_ctz(t);
                t &= t - 1;
                in_S0 |= g.in[s];
            }
            uint32_t need_C = in_S0 & ~cS;
            uint32_t reach2_S0 = out_mask(g, out_mask(g, S0)) & ~cS;
            if ((need_C & ~reach2_S0) == 0) {
                uint32_t rem2 = full & ~(cS | need_C);
                uint32_t real_lock = 0;
                uint32_t ts = S;
                while (ts) {
                    int s = __builtin_ctz(ts);
                    ts &= ts - 1;
                    if ((g.in[s] & rem2) == 0) real_lock |= (1u << s);
                }
                uint32_t safe_o = out_mask(g, real_lock);
                if (mask_w(g, oS & ~safe_o) + mask_w(g, need_C) <= wS + mask_w(g, safe_o)) rc.pass_R3 = false;
            }
        }
    }
    return rc;
}

struct Analysis {
    int64_t W;
    int64_t max_qk_w;
    int64_t max_phi_qk_2;
    bool sok_empty;
    int vstar;
    int ustar;
    uint32_t Istar;
    uint32_t B_mask;
    bool B_has_2qk;
    bool B_is_semicomplete;
    int64_t max_bqk_w;
};

Analysis analyze(const Digraph& g) {
    Analysis a{};
    uint32_t full = (1u << g.n) - 1;
    a.W = mask_w(g, full);
    a.max_qk_w = -1;
    a.max_phi_qk_2 = -1;
    a.sok_empty = true;

    vector<uint32_t> qks;
    uint32_t in_any_qk = 0;
    uint32_t qk_partner[MAXN] = {};
    for (int i = 0; i < g.n; ++i) {
        uint32_t m = 1u << i;
        if (is_qk(g, m)) {
            qks.push_back(m);
            in_any_qk |= m;
            a.max_qk_w = max(a.max_qk_w, mask_w(g, m | g.out[i]));
        }
        for (int j = i + 1; j < g.n; ++j) {
            if (!((g.out[i] >> j) & 1) && !((g.out[j] >> i) & 1)) {
                uint32_t p = (1u << i) | (1u << j);
                if (is_qk(g, p)) {
                    qks.push_back(p);
                    in_any_qk |= p;
                    qk_partner[i] |= (1u << j);
                    qk_partner[j] |= (1u << i);
                    a.max_qk_w = max(a.max_qk_w, mask_w(g, p | g.out[i] | g.out[j]));
                }
            }
        }
    }

    for (int i = 0; i < g.n; ++i) {
        uint32_t Mv = full & ~(g.out[i] | g.in[i] | (1u << i));
        bool ok = (Mv == 0) ? is_qk(g, 1u << i) : (qk_partner[i] == Mv);
        if (ok) a.sok_empty = false;
        if ((in_any_qk >> i) & 1) {
            int64_t phi_qk_2 = 2 * mask_w(g, (1u << i) | g.out[i]) + mask_w(g, qk_partner[i]);
            a.max_phi_qk_2 = max(a.max_phi_qk_2, phi_qk_2);
        }
    }

    int64_t best_phi2 = -1;
    a.vstar = 0;
    for (int i = 0; i < g.n; ++i) {
        uint32_t Mv = full & ~(g.out[i] | g.in[i] | (1u << i));
        int64_t phi2 = 2 * mask_w(g, (1u << i) | g.out[i]) + mask_w(g, Mv);
        if (phi2 > best_phi2) {
            best_phi2 = phi2;
            a.vstar = i;
        }
    }
    uint32_t Mv = full & ~(g.out[a.vstar] | g.in[a.vstar] | (1u << a.vstar));
    a.ustar = -1;
    if (Mv) {
        int64_t bw = -1;
        int bc = -1;
        uint32_t t = Mv;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            uint32_t nm = ((1u << u) | g.out[u]) & Mv;
            int64_t nw = mask_w(g, nm);
            int nc = __builtin_popcount(nm);
            if (nw > bw || (nw == bw && nc > bc)) {
                bw = nw; bc = nc; a.ustar = u;
            }
        }
        a.Istar = (1u << a.vstar) | (1u << a.ustar);
    } else {
        a.Istar = 1u << a.vstar;
    }
    uint32_t r1 = a.Istar | out_mask(g, a.Istar);
    uint32_t r2 = r1 | out_mask(g, out_mask(g, a.Istar));
    a.B_mask = full & ~r2;

    a.B_has_2qk = false;
    a.B_is_semicomplete = true;
    a.max_bqk_w = -1;
    for (int i = 0; i < g.n; ++i) {
        if (!((a.B_mask >> i) & 1)) continue;
        for (int j = i + 1; j < g.n; ++j) {
            if (!((a.B_mask >> j) & 1)) continue;
            if (!((g.out[i] >> j) & 1) && !((g.out[j] >> i) & 1)) {
                a.B_is_semicomplete = false;
                uint32_t p = (1u << i) | (1u << j);
                uint32_t ob = (g.out[i] | g.out[j]) & a.B_mask;
                uint32_t r2b = p | ob | (out_mask(g, ob) & a.B_mask);
                if (r2b == a.B_mask) a.B_has_2qk = true;
            }
        }
    }
    for (uint32_t q : qks) {
        if (q & a.B_mask) {
            a.max_bqk_w = max(a.max_bqk_w, mask_w(g, q | out_mask(g, q)));
        }
    }
    return a;
}

int main() {
    mt19937_64 rng(20261204167ULL);
    int surv_all3 = 0;
    int surv_all3_sok0 = 0;
    int surv_all3_Bnonempty = 0;
    int surv_all3_Bnonempty_no2qk = 0;
    int surv_all3_Bnonempty_nonsemi = 0;
    double min_phi_qk_ratio = 1e9;
    double min_qk_ratio = 1e9;
    double min_qk_ratio_B1 = 1e9;
    double min_max_phi_b_ratio = 1e9;
    int total_sc_a2 = 0;

    auto t0 = chrono::steady_clock::now();
    for (int iter = 0; iter < 500000; ++iter) {
        if ((iter & 4095) == 0) {
            auto dt = chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count();
            if (dt >= 20) break;
        }
        int n = 7 + (rng() % 7); // 7..13
        Digraph g{};
        g.n = n;
        int a = 2 + (rng() % (n - 3));
        bool allow_digon = (rng() % 3 == 0);
        int non_edge_pct = 20 + (rng() % 55);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                bool can_non_edge = (i < a && j >= a);
                if (can_non_edge && (int)(rng() % 100) < non_edge_pct) continue;
                int r = rng() % (allow_digon ? 10 : 2);
                if (allow_digon && r == 0) {
                    g.out[i] |= (1u << j); g.in[j] |= (1u << i);
                    g.out[j] |= (1u << i); g.in[i] |= (1u << j);
                } else if (r & 1) {
                    g.out[i] |= (1u << j); g.in[j] |= (1u << i);
                } else {
                    g.out[j] |= (1u << i); g.in[i] |= (1u << j);
                }
            }
        }
        if (has_alpha_gt_2(g)) continue;
        if (!is_sc(g)) continue;
        total_sc_a2++;

        for (int wp = 0; wp < 3; ++wp) {
            for (int i = 0; i < n; ++i) {
                if (wp == 0) g.w[i] = 1;
                else if (wp == 1) g.w[i] = 1 + (rng() % 20);
                else g.w[i] = (rng() % 4 == 0) ? (1 + rng() % 100) : (rng() % 5);
            }
            if (mask_w(g, (1u << n) - 1) == 0) g.w[0] = 1;
            RedCheck rc = check_reductions(g);
            if (rc.pass_R1 && rc.pass_R2 && rc.pass_R3) {
                surv_all3++;
                Analysis an = analyze(g);
                if (an.sok_empty) surv_all3_sok0++;
                double phi_r = (double)an.max_phi_qk_2 / (2.0 * an.W);
                double qk_r = (double)an.max_qk_w / (double)an.W;
                double b_r = (an.max_bqk_w >= 0) ? (double)an.max_bqk_w / (double)an.W : 0.0;
                if (phi_r < min_phi_qk_ratio) min_phi_qk_ratio = phi_r;
                if (qk_r < min_qk_ratio) min_qk_ratio = qk_r;
                if (max(phi_r, b_r) < min_max_phi_b_ratio) min_max_phi_b_ratio = max(phi_r, b_r);
                if (an.B_mask) {
                    surv_all3_Bnonempty++;
                    if (!an.B_has_2qk) {
                        surv_all3_Bnonempty_no2qk++;
                        if (qk_r < min_qk_ratio_B1) min_qk_ratio_B1 = qk_r;
                    }
                    if (!an.B_is_semicomplete) surv_all3_Bnonempty_nonsemi++;
                }
            }
        }
    }
    cout << "total_sc_a2=" << total_sc_a2
         << " surv_all3=" << surv_all3
         << " surv_all3_sok0=" << surv_all3_sok0
         << " B_nonempty=" << surv_all3_Bnonempty
         << " B_no2qk=" << surv_all3_Bnonempty_no2qk
         << " B_nonsemi=" << surv_all3_Bnonempty_nonsemi << "\n";
    cout << fixed << setprecision(6)
         << "min_phi_qk_ratio=" << min_phi_qk_ratio
         << " min_qk_ratio=" << min_qk_ratio
         << " min_qk_ratio_B1=" << min_qk_ratio_B1
         << " min_max_phi_b=" << min_max_phi_b_ratio << "\n";
    return 0;
}
