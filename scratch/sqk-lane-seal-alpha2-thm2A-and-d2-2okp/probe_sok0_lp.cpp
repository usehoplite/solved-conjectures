#include <bits/stdc++.h>
using namespace std;

static const int MAXN = 15;
struct Digraph { int n; uint32_t out[MAXN], in[MAXN]; };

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

int count_sok(const Digraph& g) {
    uint32_t full = (1u << g.n) - 1;
    uint32_t qkp[MAXN] = {};
    for (int i = 0; i < g.n; ++i)
        for (int j = i + 1; j < g.n; ++j)
            if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1)) {
                uint32_t p = (1u<<i)|(1u<<j);
                if (is_qk(g, p)) { qkp[i] |= 1u<<j; qkp[j] |= 1u<<i; }
            }
    int sok = 0;
    for (int i = 0; i < g.n; ++i) {
        uint32_t Mv = full & ~(g.out[i]|g.in[i]|(1u<<i));
        if (Mv == 0 ? is_qk(g, 1u<<i) : (qkp[i] == Mv)) sok++;
    }
    return sok;
}

// Build linear constraints c^T w > 0 for R1, R2, proper non-QK R3
// Each constraint is vector<int> of length n with coeffs in {-1, 0, +1}
vector<array<int, MAXN>> build_constraints(const Digraph& g, bool include_r3_nonqk) {
    uint32_t full = (1u << g.n) - 1;
    vector<uint32_t> is_list;
    for (int i = 0; i < g.n; ++i) {
        is_list.push_back(1u << i);
        for (int j = i + 1; j < g.n; ++j)
            if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1))
                is_list.push_back((1u<<i)|(1u<<j));
    }
    vector<array<int, MAXN>> cons;
    auto add_con = [&](uint32_t pos_mask, uint32_t neg_mask) {
        array<int, MAXN> c{};
        for (int i = 0; i < g.n; ++i) {
            if ((pos_mask >> i) & 1) c[i] += 1;
            if ((neg_mask >> i) & 1) c[i] -= 1;
        }
        cons.push_back(c);
    };
    for (uint32_t S : is_list) {
        uint32_t oS = out_mask(g, S), cS = S | oS;
        add_con(oS, S); // R1: w(oS) - w(S) > 0
        uint32_t rem = full & ~cS, S_lock = 0;
        for (uint32_t t = S; t; t &= t-1) {
            int s = __builtin_ctz(t);
            if ((g.in[s] & rem) == 0) S_lock |= 1u<<s;
        }
        uint32_t safe_out = out_mask(g, S_lock);
        if (safe_out) add_con(oS & ~safe_out, S | safe_out); // R2
        if (include_r3_nonqk && !is_qk(g, S)) {
            for (uint32_t S0 = S; S0; S0 = (S0 - 1) & S) {
                uint32_t in_S0 = 0;
                for (uint32_t t = S0; t; t &= t-1) in_S0 |= g.in[__builtin_ctz(t)];
                uint32_t need_C = in_S0 & ~cS;
                uint32_t reach2_S0 = out_mask(g, out_mask(g, S0)) & ~cS;
                if ((need_C & ~reach2_S0) == 0) {
                    uint32_t rem2 = full & ~(cS | need_C);
                    if (rem2 == 0) continue;
                    uint32_t real_lock = 0;
                    for (uint32_t t = S; t; t &= t-1) {
                        int s = __builtin_ctz(t);
                        if ((g.in[s] & rem2) == 0) real_lock |= 1u<<s;
                    }
                    uint32_t safe_o = out_mask(g, real_lock);
                    add_con((oS & ~safe_o) | need_C, S | safe_o); // R3
                }
            }
        }
    }
    return cons;
}

// Multiplicative weights / subgradient to check if exists w >= 0, sum w = 1 with c^T w > 0 for all c
bool find_feasible_w(int n, const vector<array<int, MAXN>>& cons, vector<int64_t>& w_out) {
    vector<double> w(n, 1.0 / n);
    for (int it = 0; it < 2000; ++it) {
        int worst_idx = -1;
        double worst_val = 1e9;
        for (int i = 0; i < (int)cons.size(); ++i) {
            double v = 0;
            for (int j = 0; j < n; ++j) v += cons[i][j] * w[j];
            if (v < worst_val) { worst_val = v; worst_idx = i; }
        }
        if (worst_val > 1e-4) {
            // Convert to integer weights and verify strictly > 0
            w_out.assign(n, 0);
            for (int j = 0; j < n; ++j) w_out[j] = (int64_t)llround(w[j] * 100000.0);
            bool ok = true;
            for (auto& c : cons) {
                int64_t v = 0;
                for (int j = 0; j < n; ++j) v += c[j] * w_out[j];
                if (v <= 0) { ok = false; break; }
            }
            if (ok) return true;
        }
        double eta = 0.25 / sqrt(1.0 + 0.02 * it);
        double sum = 0;
        for (int j = 0; j < n; ++j) {
            w[j] *= exp(eta * cons[worst_idx][j]);
            sum += w[j];
        }
        for (int j = 0; j < n; ++j) w[j] /= sum;
    }
    return false;
}

int main() {
    mt19937_64 rng(202616788ULL);
    auto t0 = chrono::steady_clock::now();
    int sok0_found = 0, feas_r12 = 0, feas_r123 = 0;
    int printed = 0;

    while (chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count() < 18) {
        int n = 7 + (rng() % 6); // 7..12
        Digraph g{}; g.n = n;
        int a = n / 2;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                if (i < a && j >= a && (rng() % 100) < 45) continue;
                if (rng() & 1) { g.out[i]|=1u<<j; g.in[j]|=1u<<i; }
                else { g.out[j]|=1u<<i; g.in[i]|=1u<<j; }
            }
        if (has_alpha_gt_2(g) || !is_sc(g)) continue;
        int cur_sok = count_sok(g);
        // SA to reach sok == 0
        for (int step = 0; step < 300 && cur_sok > 0; ++step) {
            Digraph ng = g;
            int i = rng() % n, j = rng() % (n - 1); if (j >= i) j++;
            int st = (((ng.out[i]>>j)&1)<<1) | ((ng.out[j]>>i)&1);
            int nst = (st + 1 + (rng() % 2)) % 3;
            ng.out[i] &= ~(1u<<j); ng.in[j] &= ~(1u<<i);
            ng.out[j] &= ~(1u<<i); ng.in[i] &= ~(1u<<j);
            if (nst & 2) { ng.out[i]|=1u<<j; ng.in[j]|=1u<<i; }
            if (nst & 1) { ng.out[j]|=1u<<i; ng.in[i]|=1u<<j; }
            if (has_alpha_gt_2(ng) || !is_sc(ng)) continue;
            int nsok = count_sok(ng);
            if (nsok <= cur_sok || (rng() % 10 == 0 && nsok <= cur_sok + 1)) {
                g = ng; cur_sok = nsok;
            }
        }
        if (cur_sok != 0) continue;
        sok0_found++;

        vector<int64_t> w;
        auto c12 = build_constraints(g, false);
        if (find_feasible_w(n, c12, w)) {
            feas_r12++;
            auto c123 = build_constraints(g, true);
            if (find_feasible_w(n, c123, w)) {
                feas_r123++;
                if (printed < 3) {
                    printed++;
                    // Compute exact phi_qk / W and max_qk / W
                    uint32_t full = (1u<<n)-1;
                    int64_t W = 0; for (int i=0;i<n;++i) W += w[i];
                    uint32_t in_qk = 0, qkp[MAXN] = {};
                    int64_t mqk = -1, mphi2 = -1;
                    for (int i=0;i<n;++i) {
                        if (is_qk(g, 1u<<i)) { in_qk |= 1u<<i; int64_t s=0; uint32_t m=(1u<<i)|g.out[i]; for(int k=0;k<n;++k) if((m>>k)&1) s+=w[k]; mqk=max(mqk,s); }
                        for (int j=i+1;j<n;++j) if (!((g.out[i]>>j)&1) && !((g.out[j]>>i)&1)) {
                            uint32_t p=(1u<<i)|(1u<<j);
                            if (is_qk(g, p)) {
                                in_qk |= p; qkp[i]|=1u<<j; qkp[j]|=1u<<i;
                                int64_t s=0; uint32_t m=p|g.out[i]|g.out[j]; for(int k=0;k<n;++k) if((m>>k)&1) s+=w[k]; mqk=max(mqk,s);
                            }
                        }
                    }
                    for (int i=0;i<n;++i) if ((in_qk>>i)&1) {
                        int64_t s1=0, s2=0; uint32_t m1=(1u<<i)|g.out[i], m2=qkp[i];
                        for(int k=0;k<n;++k) { if((m1>>k)&1) s1+=w[k]; if((m2>>k)&1) s2+=w[k]; }
                        mphi2 = max(mphi2, 2*s1 + s2);
                    }
                    cout << "FEAS_SOK0_R123 n=" << n << " phi_qk/W=" << fixed << setprecision(6)
                         << (double)mphi2/(2.0*W) << " qk/W=" << (double)mqk/W << "\n";
                    cout << "  w=["; for(int i=0;i<n;++i) cout<<(i?",":"")<<w[i]; cout << "]\n  arcs=[";
                    bool f=true;
                    for(int i=0;i<n;++i) for(int j=0;j<n;++j) if((g.out[i]>>j)&1){cout<<(f?"":",")<<"("<<i<<","<<j<<")";f=false;}
                    cout << "]\n";
                }
            }
        }
    }
    cout << "sok0_found=" << sok0_found << " feas_r12=" << feas_r12 << " feas_r123=" << feas_r123 << "\n";
    return 0;
}
