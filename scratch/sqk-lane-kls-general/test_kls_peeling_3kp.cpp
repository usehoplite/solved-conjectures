#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[28];
    uint32_t in[28];
    int part[28];

    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(part, 0, sizeof(part));
    }

    inline void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    uint32_t Nplus(uint32_t mask) const {
        uint32_t res = 0, m = mask;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= out[u]; }
        return res & ~mask;
    }
    uint32_t NplusClosed(uint32_t mask) const { return mask | Nplus(mask); }

    bool is_qk(uint32_t Q) const {
        uint32_t m = Q, n1 = Q;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if (out[u] & Q) return false;
            n1 |= out[u];
        }
        uint32_t n2 = n1, t = n1 & ~Q;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; n2 |= out[u]; }
        return n2 == ((1u << n) - 1u);
    }

    bool is_acyclic(uint32_t sub) const {
        uint32_t rem = sub;
        while (rem) {
            uint32_t srcs = 0, t = rem;
            while (t) {
                int u = __builtin_ctz(t); t &= t - 1;
                if ((in[u] & rem) == 0) srcs |= (1u << u);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }

    uint32_t one_kernel(uint32_t sub) const {
        if (sub == 0) return 0;
        uint32_t res_k = 0;
        bool found = false;
        auto bt = [&](auto&& self, uint32_t rem, uint32_t cur, uint32_t dom) -> void {
            if (found) return;
            if (dom == sub) { res_k = cur; found = true; return; }
            uint32_t undom = sub ^ dom;
            int best_u = -1, best_cnt = 100;
            uint32_t tmp = undom;
            while (tmp) {
                int u = __builtin_ctz(tmp); tmp &= tmp - 1;
                uint32_t cands = (in[u] | (1u << u)) & rem;
                int cnt = __builtin_popcount(cands);
                if (cnt == 0) return;
                if (cnt < best_cnt) { best_cnt = cnt; best_u = u; if (cnt == 1) break; }
            }
            uint32_t cands = (in[best_u] | (1u << best_u)) & rem;
            while (cands) {
                int c = __builtin_ctz(cands); cands &= cands - 1;
                uint32_t bit = 1u << c;
                self(self, rem & ~(bit | out[c] | in[c]), cur | bit, dom | ((bit | out[c]) & sub));
                if (found) return;
            }
        };
        bt(bt, sub, 0, 0);
        return found ? res_k : 0u;
    }

    uint32_t weighted_indep_half_dom(uint32_t sub, const vector<int>& g) const {
        uint32_t rem = sub, I = 0;
        while (rem) {
            int best_v = -1;
            long long best_diff = -1;
            uint32_t t = rem;
            while (t) {
                int v = __builtin_ctz(t); t &= t - 1;
                uint32_t np = ((1u << v) | out[v]) & rem;
                uint32_t nm_only = (in[v] & rem) & ~np;
                long long s_pos = 0, s_neg = 0;
                uint32_t m = np;
                while (m) { int u = __builtin_ctz(m); m &= m - 1; s_pos += g[u]; }
                m = nm_only;
                while (m) { int u = __builtin_ctz(m); m &= m - 1; s_neg += g[u]; }
                if (best_v == -1 || s_pos - s_neg > best_diff) {
                    best_diff = s_pos - s_neg;
                    best_v = v;
                }
            }
            I |= (1u << best_v);
            rem &= ~((1u << best_v) | out[best_v] | in[best_v]);
        }
        return I;
    }

    void enum_qks(uint32_t sub, vector<uint32_t>& qks, int cap = 256) const {
        qks.clear();
        if (sub == 0) { qks.push_back(0); return; }
        uint32_t forced = 0, t = sub;
        while (t) {
            int u = __builtin_ctz(t); t &= t - 1;
            if ((in[u] & sub) == 0) forced |= (1u << u);
        }
        uint32_t rem = sub & ~forced;
        uint32_t f = forced;
        while (f) { int u = __builtin_ctz(f); f &= f - 1; rem &= ~(out[u] | in[u]); }
        auto bt = [&](auto&& self, uint32_t cur, uint32_t avail) -> void {
            if ((int)qks.size() >= cap) return;
            uint32_t n1 = cur | (Nplus(cur) & sub);
            uint32_t n2 = n1 | (Nplus(n1) & sub);
            if (n2 == sub) qks.push_back(cur);
            if (!avail) return;
            int u = __builtin_ctz(avail);
            uint32_t bit = 1u << u;
            uint32_t navail = avail & ~bit;
            self(self, cur | bit, navail & ~(out[u] | in[u]));
            self(self, cur, navail);
        };
        bt(bt, forced, rem);
    }

    int kls_peeling_best(uint32_t B) const {
        uint32_t full = (1u << n) - 1u;
        uint32_t R = one_kernel(B);
        uint32_t NR = Nplus(R);
        uint32_t R0 = R, rt = R;
        while (rt) {
            int u = __builtin_ctz(rt); rt &= rt - 1;
            uint32_t cand = R0 & ~(1u << u);
            if ((Nplus(cand) & ~R) == NR) R0 = cand;
        }
        uint32_t D2 = full & ~(R0 | NR);
        uint32_t S2 = 0, dt = D2;
        while (dt) {
            int u = __builtin_ctz(dt); dt &= dt - 1;
            if ((in[u] & D2) == 0) S2 |= (1u << u);
        }
        uint32_t S2p = S2 & (R & ~R0);
        uint32_t T2 = (R & ~R0) & ~S2p;
        uint32_t U = (full & ~B) & ~NR;

        int best = __builtin_popcount(R0 | T2);
        vector<int> w(n, 0);
        uint32_t tt = T2;
        while (tt) {
            int t = __builtin_ctz(tt); tt &= tt - 1;
            uint32_t inU = in[t] & U;
            if (inU) w[__builtin_ctz(inU)]++;
        }
        uint32_t Uplus = 0;
        vector<int> g(n, 0);
        for (int u = 0; u < n; ++u) {
            if ((U & (1u << u)) && w[u] >= 2) { Uplus |= (1u << u); g[u] = w[u] - 1; }
        }
        uint32_t I = weighted_indep_half_dom(Uplus, g);
        {
            uint32_t base = I | (R0 & ~Nplus(I));
            uint32_t n2 = NplusClosed(NplusClosed(base));
            uint32_t miss = (T2 | S2p) & ~n2;
            uint32_t Q = base | miss;
            if (is_qk(Q)) best = min(best, __builtin_popcount(Q));
        }
        vector<uint32_t> qks;
        enum_qks(U, qks, 128);
        for (uint32_t WU : qks) {
            uint32_t base = WU | (R0 & ~Nplus(WU));
            uint32_t n2 = NplusClosed(NplusClosed(base));
            uint32_t miss = (T2 | S2p) & ~n2;
            uint32_t Q = base | miss;
            if (is_qk(Q)) best = min(best, __builtin_popcount(Q));
        }
        return best;
    }

    uint32_t maximize_kp(uint32_t V1) const {
        uint32_t full = (1u << n) - 1u;
        bool ch = true;
        while (ch) {
            ch = false;
            uint32_t rem = full & ~V1;
            while (rem) {
                int v = __builtin_ctz(rem); rem &= rem - 1;
                if ((in[v] & V1) == 0) {
                    V1 |= (1u << v);
                    ch = true;
                }
            }
        }
        return V1;
    }

    int min_3part_kls_peeling() const {
        uint32_t V[3] = {0, 0, 0};
        for (int i = 0; i < n; ++i) V[part[i]] |= (1u << i);
        int best = n + 1;
        for (int p = 0; p < 3; ++p) {
            uint32_t B = maximize_kp(V[p]);
            best = min(best, kls_peeling_best(B));
        }
        return best;
    }
};

int main() {
    mt19937 rng(2026);

    int wihd_ok = 0;
    for (int t = 0; t < 5000; ++t) {
        int n = 3 + (rng() % 14);
        Digraph D(n);
        vector<int> g(n);
        long long tot = 0;
        for (int i = 0; i < n; ++i) { g[i] = 1 + (rng() % 10); tot += g[i]; }
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (i != j && (rng() % 100) < 40) D.add_arc(i, j);
        uint32_t full = (1u << n) - 1u;
        uint32_t I = D.weighted_indep_half_dom(full, g);
        uint32_t m = I;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; assert((D.out[u] & I) == 0); }
        uint32_t np = D.NplusClosed(I);
        long long cov = 0;
        while (np) { int u = __builtin_ctz(np); np &= np - 1; cov += g[u]; }
        assert(2 * cov >= tot);
        wihd_ok++;
    }
    cout << "Weighted Independent Half-Domination Lemma: " << wihd_ok << "/5000 PASS\n";

    {
        Digraph G(25);
        G.add_arc(0, 1);
        G.add_arc(2, 3); G.add_arc(3, 4); G.add_arc(4, 2);
        for (int u = 2; u <= 4; ++u) { G.add_arc(1, u); G.add_arc(u, 0); }
        for (int s = 5; s <= 12; ++s) G.add_arc(1, s);
        for (int i = 0; i < 12; ++i) G.add_arc(2 + (i % 3), 13 + i);
        assert(G.is_source_free());
        uint32_t B = (1u << 0) | (1u << 1);
        for (int i = 5; i <= 24; ++i) B |= (1u << i);
        assert(G.is_acyclic(B));
        for (int u = 2; u <= 4; ++u) assert(!G.is_acyclic(B | (1u << u)));
        int best_B = G.kls_peeling_best(B);
        cout << "Fixed-B n=25 gadget: is_sf=1, B_max_acyc=1, kls_peeling_best(B)=" << best_B
             << " > floor(25/2)=12 (TRUE QK {1} has size 1!)\n";
    }

    for (int digons = 0; digons <= 1; ++digons) {
        cout << "=== SA attacking 3-part KLS-Peeling on chi_vec<=3 (digons=" << digons << ") ===\n";
        int fails = 0;
        for (int n = 7; n <= 14; ++n) {
            int worst = 0;
            for (int restart = 0; restart < 30; ++restart) {
                Digraph D(n);
                for (int i = 0; i < n; ++i) D.part[i] = i % 3;
                uniform_real_distribution<double> U(0.0, 1.0);
                double p = 0.2 + 0.5 * U(rng);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        if (D.part[i] == D.part[j]) { if (U(rng) < p) D.add_arc(i, j); }
                        else if (U(rng) < p) {
                            if (U(rng) < 0.5) D.add_arc(i, j); else D.add_arc(j, i);
                            if (digons && U(rng) < 0.25) { D.add_arc(i, j); D.add_arc(j, i); }
                        }
                    }
                for (int v = 0; v < n; ++v) if (D.in[v] == 0) {
                    vector<int> cands;
                    for (int u = 0; u < n; ++u) if (u != v && (D.part[u] != D.part[v] || u < v)) cands.push_back(u);
                    D.add_arc(cands[rng() % cands.size()], v);
                }
                int cur = D.min_3part_kls_peeling();
                for (int step = 0; step < 300; ++step) {
                    worst = max(worst, cur);
                    if (cur > n / 2) {
                        fails++;
                        cout << "  FAIL at n=" << n << " val=" << cur << " > " << (n/2) << "\n";
                        break;
                    }
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (D.part[u] == D.part[v] && u > v) swap(u, v);
                    Digraph D2 = D;
                    if (D2.out[u] & (1u << v)) D2.del_arc(u, v);
                    else {
                        if (!digons && (D2.out[v] & (1u << u))) D2.del_arc(v, u);
                        D2.add_arc(u, v);
                    }
                    if (!D2.is_source_free()) continue;
                    int nv = D2.min_3part_kls_peeling();
                    if (nv >= cur || (rng() % 100) < 12) { D = D2; cur = nv; }
                }
                if (fails) break;
            }
            cout << "  n=" << n << " (target=" << (n/2) << "): SA max = " << worst << "\n";
            if (fails) break;
        }
    }
    return 0;
}
