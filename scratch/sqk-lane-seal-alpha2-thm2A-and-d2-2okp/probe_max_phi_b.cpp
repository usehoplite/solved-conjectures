#include <bits/stdc++.h>
using namespace std;

// Test whether ANY alpha(D)<=2 digraph (first unconstrained, then 3-reduction surviving)
// with every QK of D[B(I*)] of size 1 can break max(Phi_QK, B-QK) >= W/2!

static const int MAXN = 14;
struct Digraph { int n; uint32_t out[MAXN], in[MAXN]; int64_t w[MAXN]; };

inline int64_t mask_w(const Digraph& g, uint32_t m) {
    int64_t s = 0; while (m) { int u = __builtin_ctz(m); m &= m-1; s += g.w[u]; } return s;
}
inline uint32_t out_mask(const Digraph& g, uint32_t s) {
    uint32_t r = 0; while (s) { int u = __builtin_ctz(s); s &= s-1; r |= g.out[u]; } return r;
}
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
bool is_qk(const Digraph& g, uint32_t q) {
    uint32_t oq = out_mask(g, q);
    if (oq & q) return false;
    return (q | oq | out_mask(g, oq)) == ((1u << g.n) - 1);
}

struct Res {
    double phi_qk, bqk, qk, max_pb;
    int B_sz;
    bool B_2qk;
    int red_viol;
    double red_pen;
};

Res eval_g(const Digraph& g, bool check_red) {
    Res r{};
    uint32_t full = (1u << g.n) - 1;
    int64_t W = mask_w(g, full);
    vector<uint32_t> is_list;
    for (int i = 0; i < g.n; ++i) {
        is_list.push_back(1u << i);
        for (int j = i + 1; j < g.n; ++j)
            if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1))
                is_list.push_back((1u<<i)|(1u<<j));
    }
    if (check_red) {
        for (uint32_t S : is_list) {
            uint32_t oS = out_mask(g, S), cS = S | oS;
            int64_t wS = mask_w(g, S), woS = mask_w(g, oS);
            if (woS <= wS) { r.red_viol++; r.red_pen += (double)(wS - woS + 1) / W; }
            uint32_t rem = full & ~cS, S_lock = 0;
            for (uint32_t t = S; t; t &= t-1) { int s = __builtin_ctz(t); if ((g.in[s] & rem) == 0) S_lock |= 1u<<s; }
            uint32_t so = out_mask(g, S_lock);
            int64_t m2 = mask_w(g, oS & ~so) - (wS + mask_w(g, so));
            if (m2 <= 0) { r.red_viol++; r.red_pen += (double)(1 - m2) / W; }
            if (!is_qk(g, S)) {
                for (uint32_t S0 = S; S0; S0 = (S0 - 1) & S) {
                    uint32_t in_S0 = 0;
                    for (uint32_t t = S0; t; t &= t-1) in_S0 |= g.in[__builtin_ctz(t)];
                    uint32_t need_C = in_S0 & ~cS;
                    uint32_t reach2_S0 = out_mask(g, out_mask(g, S0)) & ~cS;
                    if ((need_C & ~reach2_S0) == 0) {
                        uint32_t rem2 = full & ~(cS | need_C);
                        if (rem2 == 0) continue;
                        uint32_t rl = 0;
                        for (uint32_t t = S; t; t &= t-1) { int s = __builtin_ctz(t); if ((g.in[s] & rem2) == 0) rl |= 1u<<s; }
                        uint32_t s2 = out_mask(g, rl);
                        int64_t m3 = mask_w(g, oS & ~s2) + mask_w(g, need_C) - (wS + mask_w(g, s2));
                        if (m3 <= 0) { r.red_viol++; r.red_pen += (double)(1 - m3) / W; }
                    }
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
    for (int i = 0; i < g.n; ++i)
        if ((in_qk>>i)&1) mphi2 = max(mphi2, 2*mask_w(g, (1u<<i)|g.out[i]) + mask_w(g, qkp[i]));
    r.phi_qk = (double)mphi2 / (2.0 * W);
    r.qk = (double)mqk / W;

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
    r.B_sz = __builtin_popcount(B);
    r.B_2qk = false;
    for (int i = 0; i < g.n; ++i) if ((B>>i)&1)
        for (int j = i+1; j < g.n; ++j) if ((B>>j)&1)
            if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1)) {
                uint32_t p = (1u<<i)|(1u<<j), ob = (g.out[i]|g.out[j]) & B;
                if ((p | ob | (out_mask(g, ob) & B)) == B) r.B_2qk = true;
            }
    int64_t mb = -1;
    for (uint32_t q : qks) if (q & B) mb = max(mb, mask_w(g, q|out_mask(g,q)));
    r.bqk = (mb >= 0) ? (double)mb / W : 0.0;
    r.max_pb = max(r.phi_qk, r.bqk);
    return r;
}

void run_mode(const string& tag, bool check_red, int sec_budget, uint64_t seed) {
    mt19937_64 rng(seed);
    auto t0 = chrono::steady_clock::now();
    double best_pb = 1e9;
    Digraph best_g{}; Res best_r{};
    bool found = false;
    int restarts = 0;

    while (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() < sec_budget) {
        restarts++;
        int n = 7 + (restarts % 5); // 7..11
        Digraph g{}; g.n = n;
        int a = n / 2;
        for (int i = 0; i < n; ++i) {
            g.w[i] = 10 + (rng() % 50);
            for (int j = i + 1; j < n; ++j) {
                if (i < a && j >= a && (rng() % 100) < 45) continue;
                if (rng() & 1) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; }
                else { g.out[j]|=1u<<i; g.in[i]|=1u<<j; }
            }
        }
        if (has_alpha_gt_2(g) || !is_sc(g)) continue;
        auto obj = [&](const Res& r) -> double {
            double p = check_red ? (3.0 * r.red_pen + 0.3 * r.red_viol) : 0.0;
            return p + (r.B_sz == 0 ? 1.0 : 0.0) + (r.B_2qk ? 0.5 : 0.0) + r.max_pb;
        };
        Res cur = eval_g(g, check_red);
        double cv = obj(cur);
        for (int step = 0; step < 1500; ++step) {
            Digraph ng = g;
            if (rng() % 2 == 0) {
                int u = rng() % n;
                int64_t d = (int64_t)(rng() % 31) - 15;
                ng.w[u] = max<int64_t>(0, ng.w[u] + d);
                if (mask_w(ng, (1u<<n)-1) == 0) continue;
            } else {
                int i = rng() % n, j = rng() % (n - 1); if (j >= i) j++;
                int st = (((ng.out[i]>>j)&1)<<1) | ((ng.out[j]>>i)&1);
                int nst = (st + 1 + (rng() % 2)) % 3;
                ng.out[i] &= ~(1u<<j); ng.in[j] &= ~(1u<<i);
                ng.out[j] &= ~(1u<<i); ng.in[i] &= ~(1u<<j);
                if (nst & 2) { ng.out[i]|=1u<<j; ng.in[j]|=1u<<i; }
                if (nst & 1) { ng.out[j]|=1u<<i; ng.in[i]|=1u<<j; }
                if (has_alpha_gt_2(ng) || !is_sc(ng)) continue;
            }
            Res ne = eval_g(ng, check_red);
            double nv = obj(ne);
            double temp = 0.2 * pow(0.01, (double)step / 1500.0);
            if (nv <= cv || exp((cv - nv) / temp) > (double)(rng() % 1000000) / 1000000.0) {
                g = ng; cur = ne; cv = nv;
                if ((!check_red || cur.red_viol == 0) && cur.B_sz > 0 && !cur.B_2qk) {
                    if (cur.max_pb < best_pb) {
                        best_pb = cur.max_pb; best_g = g; best_r = cur; found = true;
                    }
                }
            }
        }
    }
    cout << "[" << tag << "] restarts=" << restarts << " min_max(phi_qk,bqk)=" << fixed << setprecision(6) << best_pb << "\n";
    if (found) {
        cout << "  n=" << best_g.n << " phi_qk=" << best_r.phi_qk << " bqk=" << best_r.bqk
             << " qk=" << best_r.qk << " B=" << best_r.B_sz << " B2qk=" << best_r.B_2qk << "\n  w=[";
        for (int i=0;i<best_g.n;++i) cout<<(i?",":"")<<best_g.w[i];
        cout << "] arcs=[";
        bool f=true;
        for(int i=0;i<best_g.n;++i) for(int j=0;j<best_g.n;++j) if((best_g.out[i]>>j)&1){cout<<(f?"":",")<<"("<<i<<","<<j<<")";f=false;}
        cout << "]\n";
    }
}

int main() {
    run_mode("UNCONSTRAINED", false, 10, 167001);
    run_mode("3RED_SURV", true, 12, 167002);
    return 0;
}
