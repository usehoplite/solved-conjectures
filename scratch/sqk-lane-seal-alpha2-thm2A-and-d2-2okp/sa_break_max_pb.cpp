#include <bits/stdc++.h>
using namespace std;

static const int MAXN = 13;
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
bool is_qk(const Digraph& g, uint32_t q) {
    uint32_t oq = out_mask(g, q);
    if (oq & q) return false;
    return (q | oq | out_mask(g, oq)) == ((1u << g.n) - 1);
}

struct Res { double phi_qk, bqk, qk, max_pb; int B_sz; bool B_2qk; };

Res eval_g(const Digraph& g) {
    Res r{};
    uint32_t full = (1u << g.n) - 1;
    int64_t W = mask_w(g, full);
    uint32_t in_qk = 0, qkp[MAXN] = {};
    int64_t mqk = -1, mphi2 = -1;
    vector<uint32_t> qks;
    for (int i = 0; i < g.n; ++i) {
        if (is_qk(g, 1u<<i)) {
            qks.push_back(1u<<i); in_qk |= 1u<<i;
            mqk = max(mqk, mask_w(g, (1u<<i)|g.out[i]));
        }
        for (int j = i + 1; j < g.n; ++j)
            if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1)) {
                uint32_t p = (1u<<i)|(1u<<j);
                if (is_qk(g, p)) {
                    qks.push_back(p); in_qk |= p;
                    qkp[i] |= 1u<<j; qkp[j] |= 1u<<i;
                    mqk = max(mqk, mask_w(g, p|g.out[i]|g.out[j]));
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

int main() {
    mt19937_64 rng(167999111ULL);
    auto t0 = chrono::steady_clock::now();
    double best_pb = 1e9;
    Digraph best_g{}; Res best_r{};
    int restarts = 0, evals = 0;

    while (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() < 18) {
        restarts++;
        int n = 6 + (restarts % 6); // 6..11
        Digraph g{}; g.n = n;
        int a = n / 2;
        bool digon = (restarts % 4 == 0);
        for (int i = 0; i < n; ++i) {
            g.w[i] = (rng() % 3 == 0) ? 0 : (1 + rng() % 100);
            for (int j = i + 1; j < n; ++j) {
                if (i < a && j >= a && (rng() % 100) < 45) continue;
                int r = rng() % (digon ? 8 : 2);
                if (digon && r == 0) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; g.out[j]|=1u<<i; g.in[i]|=1u<<j; }
                else if (r & 1) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; }
                else { g.out[j]|=1u<<i; g.in[i]|=1u<<j; }
            }
        }
        if (has_alpha_gt_2(g) || mask_w(g, (1u<<n)-1) == 0) continue;

        auto obj = [&](const Res& r) -> double {
            return (r.B_sz == 0 ? 0.8 : 0.0) + (r.B_2qk ? 0.5 : 0.0) + r.max_pb;
        };
        Res cur = eval_g(g); evals++;
        double cv = obj(cur);
        for (int step = 0; step < 2000; ++step) {
            Digraph ng = g;
            if (rng() % 2 == 0) {
                int u = rng() % n;
                if (rng() % 5 == 0) ng.w[u] = 0;
                else ng.w[u] = max<int64_t>(0, ng.w[u] + (int64_t)(rng() % 41) - 20);
                if (mask_w(ng, (1u<<n)-1) == 0) continue;
            } else {
                int i = rng() % n, j = rng() % (n - 1); if (j >= i) j++;
                int st = (((ng.out[i]>>j)&1)<<1) | ((ng.out[j]>>i)&1);
                int nst = (st + 1 + (rng() % (digon ? 3 : 2))) % (digon ? 4 : 3);
                ng.out[i] &= ~(1u<<j); ng.in[j] &= ~(1u<<i);
                ng.out[j] &= ~(1u<<i); ng.in[i] &= ~(1u<<j);
                if (nst & 2) { ng.out[i]|=1u<<j; ng.in[j]|=1u<<i; }
                if (nst & 1) { ng.out[j]|=1u<<i; ng.in[i]|=1u<<j; }
                if (has_alpha_gt_2(ng)) continue;
            }
            Res ne = eval_g(ng); evals++;
            double nv = obj(ne);
            double temp = 0.15 * pow(0.005, (double)step / 2000.0);
            if (nv <= cv || exp((cv - nv) / temp) > (double)(rng() % 1000000) / 1000000.0) {
                g = ng; cur = ne; cv = nv;
                if (cur.B_sz > 0 && !cur.B_2qk && cur.max_pb < best_pb) {
                    best_pb = cur.max_pb; best_g = g; best_r = cur;
                    if (best_pb < 0.4999) break;
                }
            }
        }
        if (best_pb < 0.4999) break;
    }
    cout << "restarts=" << restarts << " evals=" << evals
         << " best_max_pb=" << fixed << setprecision(6) << best_pb << "\n";
    cout << "  n=" << best_g.n << " phi_qk=" << best_r.phi_qk << " bqk=" << best_r.bqk
         << " qk=" << best_r.qk << " B=" << best_r.B_sz << " B2qk=" << best_r.B_2qk << "\n  w=[";
    for (int i=0;i<best_g.n;++i) cout<<(i?",":"")<<best_g.w[i];
    cout << "] arcs=[";
    bool f=true;
    for(int i=0;i<best_g.n;++i) for(int j=0;j<best_g.n;++j) if((best_g.out[i]>>j)&1){cout<<(f?"":",")<<"("<<i<<","<<j<<")";f=false;}
    cout << "]\n";
    return 0;
}
