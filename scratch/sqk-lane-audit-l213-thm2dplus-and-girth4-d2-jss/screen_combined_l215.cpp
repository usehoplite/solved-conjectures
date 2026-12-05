#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n_=0): n(n_) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add(int u, int v) { out[u] |= (1u<<v); in[v] |= (1u<<u); }
};

bool is_sc(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u<<n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q-1; uint32_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) return false;
    vis = 1; q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q-1; uint32_t nxt = D.in[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == all;
}

bool is_sf(const Digraph& D, uint32_t mask) {
    uint32_t m = mask;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        if ((D.in[u] & mask) == 0) return false;
    }
    return true;
}

bool has_hb_in_sub(const Digraph& D, uint32_t H_mask, uint32_t M_mask) {
    if (__builtin_popcount(M_mask) <= 1) return true;
    uint32_t hm = H_mask;
    while (hm) {
        int x = __builtin_ctz(hm); hm &= hm - 1;
        uint32_t cl_in = ((D.in[x] & H_mask) | (1u << x));
        if (cl_in & M_mask) continue;
        bool ok = true;
        uint32_t qm = cl_in;
        while (qm && ok) {
            int q = __builtin_ctz(qm); qm &= qm - 1;
            uint32_t adj_q = (D.out[q] | D.in[q]) & H_mask;
            if ((M_mask & adj_q) != M_mask) ok = false;
        }
        if (ok) return true;
    }
    return false;
}

// NEW THM A: 2-Step Isolated-Bridge (u1 -> u2 -> W) JSS Reduction
bool hit_two_step_bridge(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u<<n) - 1;
    for (int u1 = 0; u1 < n; ++u1) {
        uint32_t out1 = D.out[u1];
        while (out1) {
            int u2 = __builtin_ctz(out1); out1 &= out1 - 1;
            uint32_t W = D.out[u2] & ~(1u << u1);
            uint32_t Z = (1u << u1) | (1u << u2) | W;
            uint32_t H = all & ~Z;
            if (!H) continue;
            if (D.out[u1] & H) continue;
            if (D.in[u2] & H) continue;
            uint32_t A1 = D.in[u1] & H;
            if (!A1) continue;
            if (!is_sf(D, H)) continue;
            if (has_hb_in_sub(D, H, A1)) return true;
        }
    }
    return false;
}

// NEW THM B: Unconditional 3-Vertex Subdivision-Path Contraction (p -> u1 -> u2 -> u3 -> w, p != w)
bool hit_subdiv3(const Digraph& D) {
    int n = D.n;
    for (int u1 = 0; u1 < n; ++u1) {
        if (__builtin_popcount(D.in[u1]) != 1 || __builtin_popcount(D.out[u1]) != 1) continue;
        int p = __builtin_ctz(D.in[u1]);
        int u2 = __builtin_ctz(D.out[u1]);
        if (u2 == p) continue;
        if (__builtin_popcount(D.in[u2]) != 1 || __builtin_popcount(D.out[u2]) != 1) continue;
        int u3 = __builtin_ctz(D.out[u2]);
        if (u3 == p || u3 == u1) continue;
        if (__builtin_popcount(D.in[u3]) != 1 || __builtin_popcount(D.out[u3]) != 1) continue;
        int w = __builtin_ctz(D.out[u3]);
        if (w == p || w == u1 || w == u2) continue;
        return true;
    }
    return false;
}

bool hit_modular(const Digraph& D) {
    int n = D.n;
    for (int u = 0; u < n; ++u)
        for (int v = u+1; v < n; ++v) {
            uint32_t mask = ~((1u<<u)|(1u<<v));
            if ((D.out[u] & mask) == (D.out[v] & mask) && (D.in[u] & mask) == (D.in[v] & mask))
                return true;
        }
    return false;
}

bool hit_unified_hb_single(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u<<n) - 1;
    for (int k = 0; k < n; ++k) {
        uint32_t H = all ^ (1u<<k);
        if (!is_sf(D, H)) continue;
        uint32_t Ak = D.in[k] & H;
        uint32_t Bk = (D.out[k] & H) & ~Ak;
        uint32_t N1_Ak = Ak;
        { uint32_t m = Ak; while (m) { int a = __builtin_ctz(m); m &= m-1; N1_Ak |= (D.in[a] & H); } }
        uint32_t bad_B = Bk & ~N1_Ak;
        bool reach_ok = true;
        if (bad_B) {
            uint32_t bm = bad_B;
            while (bm && reach_ok) {
                int b = __builtin_ctz(bm); bm &= bm - 1;
                uint32_t forb = ((D.out[b] | D.in[b]) & H) | (1u<<b);
                uint32_t rem = H & ~forb & ~N1_Ak;
                uint32_t r1_b = (1u<<b) | (D.out[b] & H);
                uint32_t r2_b = r1_b;
                { uint32_t m = r1_b; while (m) { int u = __builtin_ctz(m); m &= m-1; r2_b |= (D.out[u] & H); } }
                bool blocked = false;
                uint32_t vm = H & ~r2_b;
                while (vm) {
                    int v = __builtin_ctz(vm); vm &= vm - 1;
                    uint32_t in1 = (D.in[v] & H) | (1u<<v);
                    uint32_t in2 = in1, m = in1;
                    while (m) { int u = __builtin_ctz(m); m &= m-1; in2 |= (D.in[u] & H); }
                    if ((in2 & rem) == 0) { blocked = true; break; }
                }
                if (!blocked) reach_ok = false;
            }
        }
        if (!reach_ok) continue;
        if (has_hb_in_sub(D, H, Bk)) return true;
        uint32_t am = Ak;
        while (am) {
            int a = __builtin_ctz(am); am &= am - 1;
            if (((D.in[a] & H) & ~Ak) == 0) return true;
        }
    }
    return false;
}

struct Branch {
    uint32_t A, U, S;
    int p_ub[20], c_lb[20];
    bool valid;
};

Branch build_branch(const Digraph& D, uint32_t A_mask) {
    int n = D.n;
    Branch B; B.A = A_mask; B.valid = false;
    uint32_t all = (1u<<n) - 1;
    uint32_t outA = 0;
    { uint32_t m = A_mask; while (m) { int a = __builtin_ctz(m); m &= m-1; outA |= D.out[a]; } }
    if (outA & A_mask) return B;
    uint32_t R = all & ~(A_mask | outA);
    uint32_t U = R;
    while (true) {
        uint32_t peeled = 0, m = U;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; if ((D.in[u] & U) == 0) peeled |= (1u<<u); }
        if (!peeled) break;
        U &= ~peeled;
    }
    uint32_t S = R & ~U;
    B.U = U; B.S = S;
    uint32_t A_safe = 0, A_hb = 0, A_drop_half = 0;
    {
        uint32_t m = A_mask;
        while (m) {
            int a = __builtin_ctz(m); m &= m - 1;
            uint32_t Ma = D.in[a] & U;
            if (Ma == 0) { A_safe |= (1u<<a); A_hb |= (1u<<a); }
            else {
                if (has_hb_in_sub(D, U, Ma)) A_hb |= (1u<<a);
                uint32_t xm = U;
                while (xm) {
                    int x = __builtin_ctz(xm); xm &= xm - 1;
                    if ((((D.in[x] & U) | (1u<<x)) & ~Ma) == 0) { A_drop_half |= (1u<<a); break; }
                }
            }
        }
    }
    if (S) {
        uint32_t n1_safe = 0, n2_safe = 0, m = A_safe;
        while (m) { int a = __builtin_ctz(m); m &= m-1; n1_safe |= D.out[a]; }
        m = n1_safe;
        while (m) { int w = __builtin_ctz(m); m &= m-1; n2_safe |= D.out[w]; }
        if ((S & ~n2_safe) != 0) return B;
    }
    B.valid = true;
    uint32_t n1_safe = 0, n1_hb = 0;
    { uint32_t m = A_safe; while (m) { int a = __builtin_ctz(m); m &= m-1; n1_safe |= D.out[a]; } }
    { uint32_t m = A_hb;   while (m) { int a = __builtin_ctz(m); m &= m-1; n1_hb   |= D.out[a]; } }
    for (int v = 0; v < n; ++v) {
        uint32_t vb = 1u << v;
        if (A_mask & vb) { B.p_ub[v] = (A_drop_half & vb) ? 1 : 2; B.c_lb[v] = 2; }
        else if (outA & vb) {
            B.p_ub[v] = 0;
            if (n1_safe & vb) B.c_lb[v] = 2;
            else if (n1_hb & vb) B.c_lb[v] = 1;
            else {
                uint32_t mv = D.in[v] & U; int cl = 0; uint32_t xm = U;
                while (xm) { int x = __builtin_ctz(xm); xm &= xm - 1; if ((((D.in[x] & U) | (1u<<x)) & ~mv) == 0) { cl = 1; break; } }
                B.c_lb[v] = cl;
            }
        } else if (S & vb) { B.p_ub[v] = 0; B.c_lb[v] = 0; }
        else { B.p_ub[v] = 1; B.c_lb[v] = 1; }
    }
    return B;
}

bool check_branches_unif(const vector<Branch>& bs, int n) {
    int k = (int)bs.size();
    for (int v = 0; v < n; ++v) {
        int sp = 0, sc = 0;
        for (int i = 0; i < k; ++i) { sp += bs[i].p_ub[v]; sc += bs[i].c_lb[v]; }
        if (sp > k || sc < k) return false;
    }
    return true;
}

bool hit_thm2dp_small(const Digraph& D) {
    int n = D.n;
    vector<Branch> sb(n);
    for (int i = 0; i < n; ++i) sb[i] = build_branch(D, 1u<<i);
    for (int i = 0; i < n; ++i) if (sb[i].valid)
        for (int j = i+1; j < n; ++j) if (sb[j].valid)
            if (check_branches_unif({sb[i], sb[j]}, n)) return true;
    for (int i = 0; i < n; ++i) if (sb[i].valid)
        for (int j = i+1; j < n; ++j) if (sb[j].valid)
            for (int l = j+1; l < n; ++l) if (sb[l].valid)
                if (check_branches_unif({sb[i], sb[j], sb[l]}, n)) return true;
    vector<Branch> pb;
    for (int i = 0; i < n; ++i) {
        if (sb[i].valid) pb.push_back(sb[i]);
        for (int j = i+1; j < n; ++j) {
            if ((D.out[i] & (1u<<j)) || (D.out[j] & (1u<<i))) continue;
            Branch b = build_branch(D, (1u<<i)|(1u<<j));
            if (b.valid) pb.push_back(b);
        }
    }
    int m = (int)pb.size();
    for (int i = 0; i < m; ++i)
        for (int j = i+1; j < m; ++j)
            if (check_branches_unif({pb[i], pb[j]}, n)) return true;
    return false;
}

Digraph gen_ori_sc_dmax(int n, int dmax, bool bound_in, mt19937& rng) {
    while (true) {
        Digraph D(n);
        vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < n; ++i) D.add(perm[i], perm[(i+1)%n]);
        double p = (dmax == 2) ? 0.55 : 0.45;
        for (int u = 0; u < n; ++u) {
            int extra = dmax - 1;
            for (int e = 0; e < extra; ++e) {
                if ((double)(rng() % 1000) / 1000.0 >= p) continue;
                vector<int> cand;
                for (int v = 0; v < n; ++v) {
                    if (v == u || (D.out[u] & (1u<<v)) || (D.out[v] & (1u<<u))) continue;
                    if (bound_in && __builtin_popcount(D.in[v]) >= dmax) continue;
                    cand.push_back(v);
                }
                if (!cand.empty()) D.add(u, cand[rng() % cand.size()]);
            }
        }
        if (is_sc(D)) return D;
    }
}

int main() {
    mt19937 rng(215003);
    cout << "=== Combined Hit Rate: L213 + Thm A (2-Step Bridge) + Thm B (3-Subdiv Contraction) ===\n";
    for (int cfg = 0; cfg < 2; ++cfg) {
        int dmax = (cfg == 0 ? 2 : 3);
        bool bound_in = (cfg == 1);
        cout << (cfg == 0 ? "\n--- Oriented SC Delta^+ <= 2 (N=2000) ---\n" : "\n--- Oriented SC Delta^+- <= 3 (N=2000) ---\n");
        for (int n : (cfg == 0 ? vector<int>{6, 7, 8, 9, 10, 11, 12} : vector<int>{8, 9, 10, 11, 12})) {
            int N = 2000;
            int hit_l213 = 0, hit_A = 0, hit_B = 0, hit_AB = 0, rem = 0;
            for (int t = 0; t < N; ++t) {
                Digraph D = gen_ori_sc_dmax(n, dmax, bound_in, rng);
                bool h_old = hit_modular(D) || hit_unified_hb_single(D) || hit_thm2dp_small(D);
                if (h_old) { hit_l213++; continue; }
                bool hA = hit_two_step_bridge(D);
                bool hB = hit_subdiv3(D);
                if (hA) hit_A++;
                if (hB) hit_B++;
                if (hA || hB) hit_AB++;
                else rem++;
            }
            int esc = N - hit_l213;
            cout << "n=" << n << ": L213=" << fixed << setprecision(1) << (100.0*hit_l213/N) << "% (esc=" << esc << ")"
                 << " | +ThmA=" << hit_A << " +ThmB=" << hit_B << " (+A|B=" << hit_AB << "/" << esc << ")"
                 << " -> COMBINED=" << (100.0*(hit_l213+hit_AB)/N) << "% (rem=" << rem << ")\n";
        }
    }
    return 0;
}
