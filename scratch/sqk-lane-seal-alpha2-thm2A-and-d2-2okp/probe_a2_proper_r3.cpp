#include <bits/stdc++.h>
using namespace std;

static const int MAXN = 15;
struct Digraph { int n; uint32_t out[MAXN], in[MAXN]; int64_t w[MAXN]; };

bool has_alpha_gt_2(const Digraph& g) {
    uint32_t full = (1u << g.n) - 1;
    for (int i = 0; i < g.n; ++i) {
        uint32_t non_i = full & ~(g.out[i] | g.in[i] | (1u << i));
        uint32_t m1 = non_i >> (i + 1);
        while (m1) {
            int j = i + 1 + __builtin_ctz(m1); m1 &= m1 - 1;
            uint32_t non_ij = non_i & ~(g.out[j] | g.in[j] | (1u << j));
            if (non_ij >> (j + 1)) return true;
        }
    }
    return false;
}
bool is_sc(const Digraph& g) {
    uint32_t full = (1u << g.n) - 1;
    for (int s = 0; s < g.n; ++s) {
        uint32_t vis = 1u<<s, f = 1u<<s;
        while (f) {
            uint32_t nxt = 0;
            while (f) { int u = __builtin_ctz(f); f &= f-1; nxt |= g.out[u]; }
            nxt &= ~vis; vis |= nxt; f = nxt;
        }
        if (vis != full) return false;
    }
    return true;
}
inline int64_t mask_w(const Digraph& g, uint32_t m) {
    int64_t s = 0; while (m) { int u = __builtin_ctz(m); m &= m-1; s += g.w[u]; } return s;
}
inline uint32_t out_mask(const Digraph& g, uint32_t s) {
    uint32_t r = 0; while (s) { int u = __builtin_ctz(s); s &= s-1; r |= g.out[u]; } return r;
}
bool is_qk(const Digraph& g, uint32_t q) {
    uint32_t oq = out_mask(g, q);
    if (oq & q) return false;
    return (q | oq | out_mask(g, oq)) == ((1u << g.n) - 1);
}

struct Eval {
    int red_viol = 0;
    double red_pen = 0;
    int sok_cnt = 0;
    double phi_qk = 0, qk = 0, bqk = 0;
    int B_sz = 0;
    bool B_2qk = false, B_semi = true;
};

Eval eval_inst(const Digraph& g) {
    Eval e;
    uint32_t full = (1u << g.n) - 1;
    int64_t W = mask_w(g, full);
    vector<uint32_t> is_list;
    for (int i = 0; i < g.n; ++i) {
        is_list.push_back(1u << i);
        for (int j = i + 1; j < g.n; ++j)
            if (!((g.out[i] >> j) & 1) && !((g.out[j] >> i) & 1))
                is_list.push_back((1u << i) | (1u << j));
    }
    for (uint32_t S : is_list) {
        uint32_t oS = out_mask(g, S), cS = S | oS;
        int64_t wS = mask_w(g, S), woS = mask_w(g, oS);
        // R1 (Heavy-IS)
        if (woS <= wS) { e.red_viol++; e.red_pen += (double)(wS - woS + 1) / W; }
        // R2 (Safe-Out-Heavy-IS)
        uint32_t rem = full & ~cS, S_lock = 0, tmp = S;
        while (tmp) { int s = __builtin_ctz(tmp); tmp &= tmp-1; if ((g.in[s] & rem) == 0) S_lock |= 1u<<s; }
        uint32_t safe_out = out_mask(g, S_lock);
        int64_t m2 = mask_w(g, oS & ~safe_out) - (wS + mask_w(g, safe_out));
        if (m2 <= 0) { e.red_viol++; e.red_pen += (double)(1 - m2) / W; }
        // R3 (Proper non-QK Locked-2-Reach: exclude S that is itself a QK!)
        if (!is_qk(g, S)) {
            for (uint32_t S0 = S; S0; S0 = (S0 - 1) & S) {
                uint32_t in_S0 = 0, t = S0;
                while (t) { int s = __builtin_ctz(t); t &= t-1; in_S0 |= g.in[s]; }
                uint32_t need_C = in_S0 & ~cS;
                uint32_t reach2_S0 = out_mask(g, out_mask(g, S0)) & ~cS;
                if ((need_C & ~reach2_S0) == 0) {
                    uint32_t rem2 = full & ~(cS | need_C);
                    if (rem2 == 0) continue; // proper only
                    uint32_t real_lock = 0, ts = S;
                    while (ts) { int s = __builtin_ctz(ts); ts &= ts-1; if ((g.in[s] & rem2) == 0) real_lock |= 1u<<s; }
                    uint32_t safe_o = out_mask(g, real_lock);
                    int64_t m3 = mask_w(g, oS & ~safe_o) + mask_w(g, need_C) - (wS + mask_w(g, safe_o));
                    if (m3 <= 0) { e.red_viol++; e.red_pen += (double)(1 - m3) / W; }
                }
            }
        }
    }

    uint32_t in_qk = 0, qkp[MAXN] = {};
    int64_t mqk = -1, mphi2 = -1;
    vector<uint32_t> qks;
    for (uint32_t S : is_list) {
        if (is_qk(g, S)) {
            qks.push_back(S); in_qk |= S;
            mqk = max(mqk, mask_w(g, S | out_mask(g, S)));
            if (__builtin_popcount(S) == 2) {
                int i = __builtin_ctz(S), j = __builtin_ctz(S ^ (1u<<i));
                qkp[i] |= 1u<<j; qkp[j] |= 1u<<i;
            }
        }
    }
    for (int i = 0; i < g.n; ++i) {
        uint32_t Mv = full & ~(g.out[i]|g.in[i]|(1u<<i));
        if (Mv == 0 ? is_qk(g, 1u<<i) : (qkp[i] == Mv)) e.sok_cnt++;
        if ((in_qk>>i)&1) mphi2 = max(mphi2, 2*mask_w(g, (1u<<i)|g.out[i]) + mask_w(g, qkp[i]));
    }
    e.phi_qk = (double)mphi2 / (2.0 * W);
    e.qk = (double)mqk / (double)W;

    int64_t bp2 = -1; int vs = 0;
    for (int i = 0; i < g.n; ++i) {
        uint32_t Mv = full & ~(g.out[i]|g.in[i]|(1u<<i));
        int64_t p2 = 2*mask_w(g, (1u<<i)|g.out[i]) + mask_w(g, Mv);
        if (p2 > bp2) { bp2 = p2; vs = i; }
    }
    uint32_t Mv = full & ~(g.out[vs]|g.in[vs]|(1u<<vs));
    uint32_t Is = 1u<<vs;
    if (Mv) {
        int64_t bw=-1; int bc=-1, us=-1;
        for (uint32_t t=Mv; t; t&=t-1) {
            int u = __builtin_ctz(t);
            uint32_t nm = ((1u<<u)|g.out[u]) & Mv;
            int64_t nw = mask_w(g, nm); int nc = __builtin_popcount(nm);
            if (nw > bw || (nw == bw && nc > bc)) { bw=nw; bc=nc; us=u; }
        }
        Is |= 1u<<us;
    }
    uint32_t r1 = Is | out_mask(g, Is);
    uint32_t B = full & ~(r1 | out_mask(g, out_mask(g, Is)));
    e.B_sz = __builtin_popcount(B);
    e.B_2qk = false; e.B_semi = true;
    for (int i = 0; i < g.n; ++i) if ((B>>i)&1)
        for (int j = i+1; j < g.n; ++j) if ((B>>j)&1)
            if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1)) {
                e.B_semi = false;
                uint32_t p = (1u<<i)|(1u<<j), ob = (g.out[i]|g.out[j]) & B;
                if ((p | ob | (out_mask(g, ob) & B)) == B) e.B_2qk = true;
            }
    int64_t mb = -1;
    for (uint32_t q : qks) if (q & B) mb = max(mb, mask_w(g, q|out_mask(g,q)));
    e.bqk = (mb >= 0) ? (double)mb / W : 0.0;
    return e;
}

void print_inst(const string& tag, const Digraph& g, const Eval& e) {
    cout << tag << " n=" << g.n << " sok=" << e.sok_cnt
         << " phi_qk=" << fixed << setprecision(6) << e.phi_qk
         << " qk=" << e.qk << " bqk=" << e.bqk
         << " B=" << e.B_sz << " B2qk=" << e.B_2qk << " Bsemi=" << e.B_semi << "\n";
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
    mt19937_64 rng(777167ULL);
    auto t0 = chrono::steady_clock::now();
    int surv = 0, surv_sok0 = 0, surv_Bpos = 0, surv_Bno2 = 0, surv_Bnonsemi = 0;
    double min_phi = 1e9, min_qk = 1e9, min_max_pb = 1e9, min_qk_Bno2 = 1e9;
    Digraph best_sok0_g{}, best_phi_g{}, best_Bno2_g{};
    Eval best_sok0_e{}, best_phi_e{}, best_Bno2_e{};
    bool has_sok0 = false, has_phi = false, has_Bno2 = false;

    int restarts = 0;
    while (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() < 22) {
        restarts++;
        int n = 7 + (restarts % 7); // 7..13
        int mode = restarts % 3;
        Digraph g{}; g.n = n;
        int a = n / 2;
        bool digon = (restarts % 5 == 0);
        for (int i = 0; i < n; ++i) {
            g.w[i] = 50 + (rng() % 50);
            for (int j = i + 1; j < n; ++j) {
                if (i < a && j >= a && (rng() % 100) < 45) continue;
                int r = rng() % (digon ? 8 : 2);
                if (digon && r == 0) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; g.out[j]|=1u<<i; g.in[i]|=1u<<j; }
                else if (r & 1) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; }
                else { g.out[j]|=1u<<i; g.in[i]|=1u<<j; }
            }
        }
        if (has_alpha_gt_2(g) || !is_sc(g)) continue;

        auto obj = [&](const Eval& e) -> double {
            double p = 3.0 * e.red_pen + 0.3 * e.red_viol;
            if (mode == 0) return p + 0.5 * e.sok_cnt + e.phi_qk;
            if (mode == 1) return p + 2.0 * e.phi_qk + 0.1 * e.sok_cnt;
            return p + (e.B_sz == 0 ? 0.8 : 0.0) + (e.B_2qk ? 0.5 : 0.0) + 1.5 * max(e.phi_qk, e.bqk) + e.qk;
        };

        Eval cur = eval_inst(g);
        double cur_v = obj(cur);
        for (int step = 0; step < 2000; ++step) {
            Digraph ng = g;
            if (rng() % 2 == 0) {
                int u = rng() % n;
                int64_t d = (int64_t)(rng() % 31) - 15;
                ng.w[u] = max<int64_t>(0, ng.w[u] + d);
                if (mask_w(ng, (1u<<n)-1) == 0) continue;
            } else {
                int i = rng() % n, j = rng() % (n - 1); if (j >= i) j++;
                int st = (((ng.out[i]>>j)&1)<<1) | ((ng.out[j]>>i)&1);
                int nst = (st + 1 + (rng() % (digon ? 3 : 2))) % (digon ? 4 : 3);
                ng.out[i] &= ~(1u<<j); ng.in[j] &= ~(1u<<i);
                ng.out[j] &= ~(1u<<i); ng.in[i] &= ~(1u<<j);
                if (nst & 2) { ng.out[i]|=1u<<j; ng.in[j]|=1u<<i; }
                if (nst & 1) { ng.out[j]|=1u<<i; ng.in[i]|=1u<<j; }
                if (has_alpha_gt_2(ng) || !is_sc(ng)) continue;
            }
            Eval ne = eval_inst(ng);
            double nv = obj(ne);
            double temp = 0.25 * pow(0.01, (double)step / 2000.0);
            if (nv <= cur_v || exp((cur_v - nv) / temp) > (double)(rng() % 1000000) / 1000000.0) {
                g = ng; cur = ne; cur_v = nv;
                if (cur.red_viol == 0) {
                    surv++;
                    if (cur.sok_cnt == 0) {
                        surv_sok0++;
                        if (!has_sok0 || cur.phi_qk < best_sok0_e.phi_qk) {
                            has_sok0 = true; best_sok0_g = g; best_sok0_e = cur;
                        }
                    }
                    if (cur.phi_qk < min_phi) {
                        min_phi = cur.phi_qk; has_phi = true; best_phi_g = g; best_phi_e = cur;
                    }
                    min_qk = min(min_qk, cur.qk);
                    if (cur.B_sz > 0) {
                        surv_Bpos++;
                        min_max_pb = min(min_max_pb, max(cur.phi_qk, cur.bqk));
                        if (!cur.B_2qk) {
                            surv_Bno2++;
                            if (cur.qk < min_qk_Bno2) {
                                min_qk_Bno2 = cur.qk; has_Bno2 = true; best_Bno2_g = g; best_Bno2_e = cur;
                            }
                        }
                        if (!cur.B_semi) surv_Bnonsemi++;
                    }
                }
            }
        }
    }
    cout << "restarts=" << restarts << " surv=" << surv << " surv_sok0=" << surv_sok0
         << " Bpos=" << surv_Bpos << " Bno2=" << surv_Bno2 << " Bnonsemi=" << surv_Bnonsemi << "\n";
    cout << fixed << setprecision(6) << "min_phi=" << min_phi << " min_qk=" << min_qk
         << " min_max_pb=" << min_max_pb << " min_qk_Bno2=" << min_qk_Bno2 << "\n";
    if (has_phi) print_inst("BEST_PHI", best_phi_g, best_phi_e);
    if (has_sok0) print_inst("BEST_SOK0", best_sok0_g, best_sok0_e);
    if (has_Bno2) print_inst("BEST_BNO2", best_Bno2_g, best_Bno2_e);
    return 0;
}
