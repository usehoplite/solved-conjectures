#include <bits/stdc++.h>
using namespace std;

static const int MAXN = 15;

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
    while (m) { int u = __builtin_ctz(m); m &= m - 1; s += g.w[u]; }
    return s;
}

inline uint32_t out_mask(const Digraph& g, uint32_t s) {
    uint32_t r = 0;
    while (s) { int u = __builtin_ctz(s); s &= s - 1; r |= g.out[u]; }
    return r;
}

bool is_qk(const Digraph& g, uint32_t q) {
    uint32_t oq = out_mask(g, q);
    if (oq & q) return false;
    uint32_t r1 = q | oq;
    uint32_t r2 = r1 | out_mask(g, oq);
    return r2 == ((1u << g.n) - 1);
}

struct Eval {
    int red_viol;       // number of R1+R2+R3 violations
    double red_pen;     // total normalized violation deficit
    int sok_cnt;
    double phi_qk_ratio;
    double qk_ratio;
    double bqk_ratio;
    int B_size;
    bool B_has_2qk;
    bool B_is_semi;
};

Eval evaluate(const Digraph& g) {
    Eval e{};
    uint32_t full = (1u << g.n) - 1;
    int64_t W = mask_w(g, full);
    if (W <= 0) { e.red_viol = 999; e.red_pen = 999; return e; }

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
        // R1
        if (woS <= wS) {
            e.red_viol++;
            e.red_pen += (double)(wS - woS + 1) / W;
        }
        // R2
        uint32_t rem = full & ~cS;
        uint32_t S_lock = 0;
        uint32_t tmp = S;
        while (tmp) {
            int s = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((g.in[s] & rem) == 0) S_lock |= (1u << s);
        }
        uint32_t safe_out = out_mask(g, S_lock);
        int64_t m2 = mask_w(g, oS & ~safe_out) - (wS + mask_w(g, safe_out));
        if (m2 <= 0) {
            e.red_viol++;
            e.red_pen += (double)(1 - m2) / W;
        }
        // R3
        for (uint32_t S0 = S; S0; S0 = (S0 - 1) & S) {
            uint32_t in_S0 = 0, t = S0;
            while (t) { int s = __builtin_ctz(t); t &= t - 1; in_S0 |= g.in[s]; }
            uint32_t need_C = in_S0 & ~cS;
            uint32_t reach2_S0 = out_mask(g, out_mask(g, S0)) & ~cS;
            if ((need_C & ~reach2_S0) == 0) {
                uint32_t rem2 = full & ~(cS | need_C);
                uint32_t real_lock = 0, ts = S;
                while (ts) {
                    int s = __builtin_ctz(ts); ts &= ts - 1;
                    if ((g.in[s] & rem2) == 0) real_lock |= (1u << s);
                }
                uint32_t safe_o = out_mask(g, real_lock);
                int64_t m3 = mask_w(g, oS & ~safe_o) + mask_w(g, need_C) - (wS + mask_w(g, safe_o));
                if (m3 <= 0) {
                    e.red_viol++;
                    e.red_pen += (double)(1 - m3) / W;
                }
            }
        }
    }

    int64_t max_qk = -1, max_phi2 = -1;
    uint32_t in_any_qk = 0, qk_partner[MAXN] = {};
    vector<uint32_t> qks;
    for (uint32_t S : is_list) {
        if (is_qk(g, S)) {
            qks.push_back(S);
            in_any_qk |= S;
            max_qk = max(max_qk, mask_w(g, S | out_mask(g, S)));
            if (__builtin_popcount(S) == 2) {
                int i = __builtin_ctz(S);
                int j = __builtin_ctz(S ^ (1u << i));
                qk_partner[i] |= (1u << j);
                qk_partner[j] |= (1u << i);
            }
        }
    }
    e.sok_cnt = 0;
    for (int i = 0; i < g.n; ++i) {
        uint32_t Mv = full & ~(g.out[i] | g.in[i] | (1u << i));
        bool ok = (Mv == 0) ? is_qk(g, 1u << i) : (qk_partner[i] == Mv);
        if (ok) e.sok_cnt++;
        if ((in_any_qk >> i) & 1) {
            int64_t p2 = 2 * mask_w(g, (1u << i) | g.out[i]) + mask_w(g, qk_partner[i]);
            max_phi2 = max(max_phi2, p2);
        }
    }
    e.phi_qk_ratio = (double)max_phi2 / (2.0 * W);
    e.qk_ratio = (double)max_qk / (double)W;

    // v*, u*, I*, B(I*)
    int64_t best_phi2 = -1; int vstar = 0;
    for (int i = 0; i < g.n; ++i) {
        uint32_t Mv = full & ~(g.out[i] | g.in[i] | (1u << i));
        int64_t phi2 = 2 * mask_w(g, (1u << i) | g.out[i]) + mask_w(g, Mv);
        if (phi2 > best_phi2) { best_phi2 = phi2; vstar = i; }
    }
    uint32_t Mv = full & ~(g.out[vstar] | g.in[vstar] | (1u << vstar));
    uint32_t Istar = 1u << vstar;
    if (Mv) {
        int64_t bw = -1; int bc = -1; int ustar = -1;
        uint32_t t = Mv;
        while (t) {
            int u = __builtin_ctz(t); t &= t - 1;
            uint32_t nm = ((1u << u) | g.out[u]) & Mv;
            int64_t nw = mask_w(g, nm); int nc = __builtin_popcount(nm);
            if (nw > bw || (nw == bw && nc > bc)) { bw = nw; bc = nc; ustar = u; }
        }
        Istar |= (1u << ustar);
    }
    uint32_t r1 = Istar | out_mask(g, Istar);
    uint32_t r2 = r1 | out_mask(g, out_mask(g, Istar));
    uint32_t B = full & ~r2;
    e.B_size = __builtin_popcount(B);
    e.B_has_2qk = false;
    e.B_is_semi = true;
    for (int i = 0; i < g.n; ++i) if ((B >> i) & 1) {
        for (int j = i + 1; j < g.n; ++j) if ((B >> j) & 1) {
            if (!((g.out[i] >> j) & 1) && !((g.out[j] >> i) & 1)) {
                e.B_is_semi = false;
                uint32_t p = (1u << i) | (1u << j);
                uint32_t ob = (g.out[i] | g.out[j]) & B;
                uint32_t r2b = p | ob | (out_mask(g, ob) & B);
                if (r2b == B) e.B_has_2qk = true;
            }
        }
    }
    int64_t max_bqk = -1;
    for (uint32_t q : qks) if (q & B) max_bqk = max(max_bqk, mask_w(g, q | out_mask(g, q)));
    e.bqk_ratio = (max_bqk >= 0) ? (double)max_bqk / (double)W : 0.0;
    return e;
}

void print_inst(const string& tag, const Digraph& g, const Eval& e) {
    cout << tag << " n=" << g.n << " sok=" << e.sok_cnt
         << " phi_qk=" << fixed << setprecision(6) << e.phi_qk_ratio
         << " qk=" << e.qk_ratio << " bqk=" << e.bqk_ratio
         << " B=" << e.B_size << " B2qk=" << e.B_has_2qk << " Bsemi=" << e.B_is_semi << "\n";
    cout << "  w=[";
    for (int i = 0; i < g.n; ++i) cout << (i ? "," : "") << g.w[i];
    cout << "] arcs=[";
    bool first = true;
    for (int i = 0; i < g.n; ++i)
        for (int j = 0; j < g.n; ++j)
            if ((g.out[i] >> j) & 1) { cout << (first ? "" : ",") << "(" << i << "," << j << ")"; first = false; }
    cout << "]\n";
}

int main() {
    mt19937_64 rng(16720261204ULL);
    auto t0 = chrono::steady_clock::now();

    int surv_cnt = 0, surv_sok0 = 0, surv_B_no2qk = 0, surv_B_nonsemi = 0;
    double best_phi_qk = 1e9, best_qk = 1e9, best_max_phi_b = 1e9;
    Digraph best_phi_g{}, best_sok0_g{};
    Eval best_phi_e{}, best_sok0_e{};
    bool has_sok0 = false, has_best_phi = false;

    int restarts = 0;
    while (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() < 24) {
        restarts++;
        int n = 7 + (restarts % 7); // 7..13
        int mode = restarts % 3; // 0: min sok_cnt + phi_qk, 1: min phi_qk, 2: force B>0 & min qk
        Digraph g{}; g.n = n;
        int a = n / 2;
        bool digon = (restarts % 4 == 0);
        for (int i = 0; i < n; ++i) {
            g.w[i] = 10 + (rng() % 50);
            for (int j = i + 1; j < n; ++j) {
                if (i < a && j >= a && (rng() % 100) < 40) continue;
                int r = rng() % (digon ? 8 : 2);
                if (digon && r == 0) { g.out[i] |= 1u<<j; g.in[j] |= 1u<<i; g.out[j] |= 1u<<i; g.in[i] |= 1u<<j; }
                else if (r & 1) { g.out[i] |= 1u<<j; g.in[j] |= 1u<<i; }
                else { g.out[j] |= 1u<<i; g.in[i] |= 1u<<j; }
            }
        }
        if (has_alpha_gt_2(g) || !is_sc(g)) continue;

        auto obj = [&](const Eval& e) -> double {
            double base = 20.0 * e.red_viol + 10.0 * e.red_pen;
            if (mode == 0) return base + 2.0 * e.sok_cnt + e.phi_qk_ratio;
            if (mode == 1) return base + 3.0 * e.phi_qk_ratio + 0.2 * e.sok_cnt;
            return base + (e.B_size == 0 ? 1.5 : 0.0) + (e.B_has_2qk ? 1.0 : 0.0) + 2.0 * max(e.phi_qk_ratio, e.bqk_ratio) + e.qk_ratio;
        };

        Eval cur_e = evaluate(g);
        double cur_v = obj(cur_e);

        for (int step = 0; step < 3000; ++step) {
            double temp = 0.3 * pow(0.01, (double)step / 3000.0);
            Digraph ng = g;
            int mv = rng() % 10;
            if (mv < 5) {
                // tweak weight
                int u = rng() % n;
                int64_t delta = (int64_t)(rng() % 21) - 10;
                ng.w[u] = max<int64_t>(0, ng.w[u] + delta);
                if (mask_w(ng, (1u << n) - 1) == 0) continue;
            } else {
                // tweak arc between i and j
                int i = rng() % n, j = rng() % (n - 1);
                if (j >= i) j++;
                int state = (((ng.out[i] >> j) & 1) << 1) | ((ng.out[j] >> i) & 1);
                int nstate = (state + 1 + (rng() % (digon ? 3 : 2))) % (digon ? 4 : 3);
                // map 0:none, 1:j->i, 2:i->j, 3:digon
                ng.out[i] &= ~(1u << j); ng.in[j] &= ~(1u << i);
                ng.out[j] &= ~(1u << i); ng.in[i] &= ~(1u << j);
                if (nstate & 2) { ng.out[i] |= (1u << j); ng.in[j] |= (1u << i); }
                if (nstate & 1) { ng.out[j] |= (1u << i); ng.in[i] |= (1u << j); }
                if (has_alpha_gt_2(ng) || !is_sc(ng)) continue;
            }
            Eval ne = evaluate(ng);
            double nv = obj(ne);
            if (nv <= cur_v || exp((cur_v - nv) / temp) > (double)(rng() % 1000000) / 1000000.0) {
                g = ng; cur_e = ne; cur_v = nv;
                if (cur_e.red_viol == 0) {
                    surv_cnt++;
                    if (cur_e.sok_cnt == 0) {
                        surv_sok0++;
                        if (!has_sok0 || cur_e.phi_qk_ratio < best_sok0_e.phi_qk_ratio) {
                            has_sok0 = true; best_sok0_g = g; best_sok0_e = cur_e;
                        }
                    }
                    if (cur_e.phi_qk_ratio < best_phi_qk) {
                        best_phi_qk = cur_e.phi_qk_ratio;
                        best_phi_g = g; best_phi_e = cur_e; has_best_phi = true;
                    }
                    best_qk = min(best_qk, cur_e.qk_ratio);
                    if (cur_e.B_size > 0) {
                        best_max_phi_b = min(best_max_phi_b, max(cur_e.phi_qk_ratio, cur_e.bqk_ratio));
                        if (!cur_e.B_has_2qk) surv_B_no2qk++;
                        if (!cur_e.B_is_semi) surv_B_nonsemi++;
                    }
                }
            }
        }
    }

    cout << "restarts=" << restarts << " surv_all3=" << surv_cnt
         << " surv_sok0=" << surv_sok0
         << " surv_B_no2qk=" << surv_B_no2qk
         << " surv_B_nonsemi=" << surv_B_nonsemi << "\n";
    cout << fixed << setprecision(6)
         << "best_phi_qk=" << best_phi_qk
         << " best_qk=" << best_qk
         << " best_max_phi_b=" << best_max_phi_b << "\n";
    if (has_best_phi) print_inst("BEST_PHI_QK", best_phi_g, best_phi_e);
    if (has_sok0) print_inst("BEST_SOK0", best_sok0_g, best_sok0_e);
    return 0;
}
