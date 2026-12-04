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

struct RedInfo {
    int v1=0, v2=0, v3=0;
    double pen1=0, pen2=0, pen3=0;
};

RedInfo eval_red(const Digraph& g) {
    RedInfo ri;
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
        if (woS <= wS) { ri.v1++; ri.pen1 += (double)(wS - woS + 1) / W; }
        uint32_t rem = full & ~cS, S_lock = 0, tmp = S;
        while (tmp) { int s = __builtin_ctz(tmp); tmp &= tmp-1; if ((g.in[s] & rem) == 0) S_lock |= 1u<<s; }
        uint32_t safe_out = out_mask(g, S_lock);
        int64_t m2 = mask_w(g, oS & ~safe_out) - (wS + mask_w(g, safe_out));
        if (m2 <= 0) { ri.v2++; ri.pen2 += (double)(1 - m2) / W; }
        for (uint32_t S0 = S; S0; S0 = (S0 - 1) & S) {
            uint32_t in_S0 = 0, t = S0;
            while (t) { int s = __builtin_ctz(t); t &= t-1; in_S0 |= g.in[s]; }
            uint32_t need_C = in_S0 & ~cS;
            uint32_t reach2_S0 = out_mask(g, out_mask(g, S0)) & ~cS;
            if ((need_C & ~reach2_S0) == 0) {
                uint32_t rem2 = full & ~(cS | need_C), real_lock = 0, ts = S;
                while (ts) { int s = __builtin_ctz(ts); ts &= ts-1; if ((g.in[s] & rem2) == 0) real_lock |= 1u<<s; }
                uint32_t safe_o = out_mask(g, real_lock);
                int64_t m3 = mask_w(g, oS & ~safe_o) + mask_w(g, need_C) - (wS + mask_w(g, safe_o));
                if (m3 <= 0) { ri.v3++; ri.pen3 += (double)(1 - m3) / W; }
            }
        }
    }
    return ri;
}

int main() {
    mt19937_64 rng(42);
    int c_tot=0, c_r1=0, c_r12=0, c_r123=0;
    int min_v3_given_r12 = 999;
    int c_r123_sok0 = 0, c_r123_Bpos = 0, c_r123_Bno2 = 0, c_r123_Bnonsemi = 0;
    double min_phi_qk = 1e9, min_qk = 1e9, min_max_phi_b = 1e9;
    Digraph best_g{}; int best_sok = 999; double best_pq = 1e9;

    // SA minimizing ONLY (pen1 + pen2 + pen3) first, then once 0, minimizing sok + phi_qk!
    auto t0 = chrono::steady_clock::now();
    for (int rest = 0; rest < 20000; ++rest) {
        if (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() >= 18) break;
        int n = 7 + (rest % 7); // 7..13
        Digraph g{}; g.n = n;
        int a = n / 2;
        bool digon = (rest % 4 == 0);
        for (int i = 0; i < n; ++i) {
            g.w[i] = 100;
            for (int j = i + 1; j < n; ++j) {
                if (i < a && j >= a && (rng() % 100) < 45) continue;
                int r = rng() % (digon ? 8 : 2);
                if (digon && r == 0) { g.out[i] |= 1u<<j; g.in[j] |= 1u<<i; g.out[j] |= 1u<<i; g.in[i] |= 1u<<j; }
                else if (r & 1) { g.out[i] |= 1u<<j; g.in[j] |= 1u<<i; }
                else { g.out[j] |= 1u<<i; g.in[i] |= 1u<<j; }
            }
        }
        if (has_alpha_gt_2(g) || !is_sc(g)) continue;
        c_tot++;
        RedInfo cur = eval_red(g);
        double cur_obj = cur.pen1 + cur.pen2 + cur.pen3 + 0.05 * (cur.v1 + cur.v2 + cur.v3);

        for (int step = 0; step < 1200; ++step) {
            Digraph ng = g;
            if (rng() % 2 == 0) {
                int u = rng() % n;
                int64_t d = (int64_t)(rng() % 41) - 20;
                ng.w[u] = max<int64_t>(0, ng.w[u] + d);
                if (mask_w(ng, (1u<<n)-1) == 0) continue;
            } else {
                int i = rng() % n, j = rng() % (n - 1); if (j >= i) j++;
                int st = (((ng.out[i]>>j)&1)<<1) | ((ng.out[j]>>i)&1);
                int nst = (st + 1 + (rng() % (digon ? 3 : 2))) % (digon ? 4 : 3);
                ng.out[i] &= ~(1u<<j); ng.in[j] &= ~(1u<<i);
                ng.out[j] &= ~(1u<<i); ng.in[i] &= ~(1u<<j);
                if (nst & 2) { ng.out[i] |= 1u<<j; ng.in[j] |= 1u<<i; }
                if (nst & 1) { ng.out[j] |= 1u<<i; ng.in[i] |= 1u<<j; }
                if (has_alpha_gt_2(ng) || !is_sc(ng)) continue;
            }
            RedInfo nr = eval_red(ng);
            double nobj = nr.pen1 + nr.pen2 + nr.pen3 + 0.05 * (nr.v1 + nr.v2 + nr.v3);
            double temp = 0.2 * pow(0.01, (double)step / 1200.0);
            if (nobj <= cur_obj || exp((cur_obj - nobj) / temp) > (double)(rng() % 1000000) / 1000000.0) {
                g = ng; cur = nr; cur_obj = nobj;
                if (cur.v1 == 0) {
                    c_r1++;
                    if (cur.v2 == 0) {
                        c_r12++;
                        min_v3_given_r12 = min(min_v3_given_r12, cur.v3);
                        if (cur.v3 == 0) {
                            c_r123++;
                            // Analyze this survivor!
                            uint32_t full = (1u << g.n) - 1;
                            int64_t W = mask_w(g, full);
                            uint32_t in_qk = 0, qkp[MAXN] = {};
                            int64_t mqk = -1, mphi2 = -1;
                            vector<uint32_t> qks;
                            for (int i = 0; i < g.n; ++i) {
                                if (is_qk(g, 1u<<i)) { qks.push_back(1u<<i); in_qk |= 1u<<i; mqk = max(mqk, mask_w(g, (1u<<i)|g.out[i])); }
                                for (int j = i+1; j < g.n; ++j)
                                    if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1)) {
                                        uint32_t p = (1u<<i)|(1u<<j);
                                        if (is_qk(g, p)) { qks.push_back(p); in_qk |= p; qkp[i]|=1u<<j; qkp[j]|=1u<<i; mqk = max(mqk, mask_w(g, p|g.out[i]|g.out[j])); }
                                    }
                            }
                            int sok = 0;
                            for (int i = 0; i < g.n; ++i) {
                                uint32_t Mv = full & ~(g.out[i]|g.in[i]|(1u<<i));
                                if (Mv == 0 ? is_qk(g, 1u<<i) : (qkp[i] == Mv)) sok++;
                                if ((in_qk>>i)&1) mphi2 = max(mphi2, 2*mask_w(g, (1u<<i)|g.out[i]) + mask_w(g, qkp[i]));
                            }
                            if (sok == 0) c_r123_sok0++;
                            double pr = (double)mphi2 / (2.0 * W);
                            double qr = (double)mqk / (double)W;
                            if (pr < min_phi_qk) { min_phi_qk = pr; best_g = g; best_sok = sok; best_pq = pr; }
                            min_qk = min(min_qk, qr);

                            // B(I*)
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
                            if (B) {
                                c_r123_Bpos++;
                                bool has2 = false, semi = true;
                                for (int i = 0; i < g.n; ++i) if ((B>>i)&1)
                                    for (int j = i+1; j < g.n; ++j) if ((B>>j)&1)
                                        if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1)) {
                                            semi = false;
                                            uint32_t p = (1u<<i)|(1u<<j), ob = (g.out[i]|g.out[j]) & B;
                                            if ((p | ob | (out_mask(g, ob) & B)) == B) has2 = true;
                                        }
                                if (!has2) c_r123_Bno2++;
                                if (!semi) c_r123_Bnonsemi++;
                                int64_t mb = -1;
                                for (uint32_t q : qks) if (q & B) mb = max(mb, mask_w(g, q|out_mask(g,q)));
                                double br = (mb >= 0) ? (double)mb / W : 0.0;
                                min_max_phi_b = min(min_max_phi_b, max(pr, br));
                            }
                            break; // move to next restart once we found a survivor
                        }
                    }
                }
            }
        }
    }
    cout << "c_tot=" << c_tot << " c_r1=" << c_r1 << " c_r12=" << c_r12 << " c_r123=" << c_r123
         << " min_v3_given_r12=" << min_v3_given_r12 << "\n";
    cout << "c_r123_sok0=" << c_r123_sok0 << " Bpos=" << c_r123_Bpos
         << " Bno2=" << c_r123_Bno2 << " Bnonsemi=" << c_r123_Bnonsemi << "\n";
    cout << fixed << setprecision(6) << "min_phi_qk=" << min_phi_qk
         << " min_qk=" << min_qk << " min_max_phi_b=" << min_max_phi_b << "\n";
    if (c_r123 > 0) {
        cout << "BEST_PHI_QK n=" << best_g.n << " sok=" << best_sok << " phi_qk=" << best_pq << "\n";
    }
    return 0;
}
