#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];

    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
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
        for (int i = 0; i < n; ++i)
            if (in[i] == 0) return false;
        return true;
    }

    uint32_t Nplus(uint32_t mask) const {
        uint32_t res = 0;
        uint32_t m = mask;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            res |= out[u];
        }
        return res & ~mask;
    }

    uint32_t NplusClosed(uint32_t mask) const {
        return mask | Nplus(mask);
    }

    bool is_qk(uint32_t Q) const {
        uint32_t m = Q;
        uint32_t n1 = Q;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if (out[u] & Q) return false;
            n1 |= out[u];
        }
        uint32_t n2 = n1;
        uint32_t t = n1 & ~Q;
        while (t) {
            int u = __builtin_ctz(t);
            t &= t - 1;
            n2 |= out[u];
        }
        return n2 == ((1u << n) - 1u);
    }

    bool is_acyclic(uint32_t sub) const {
        uint32_t rem = sub;
        while (rem) {
            uint32_t srcs = 0, t = rem;
            while (t) {
                int u = __builtin_ctz(t);
                t &= t - 1;
                if ((in[u] & rem) == 0) srcs |= (1u << u);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }

    uint32_t acyclic_kernel(uint32_t sub) const {
        uint32_t K = 0, rem = sub;
        while (rem) {
            uint32_t srcs = 0, t = rem;
            while (t) {
                int u = __builtin_ctz(t);
                t &= t - 1;
                if ((in[u] & rem) == 0) srcs |= (1u << u);
            }
            K |= srcs;
            rem &= ~NplusClosed(srcs);
        }
        return K;
    }

    void enum_qks(uint32_t sub, vector<uint32_t>& qks, int cap = 512) const {
        qks.clear();
        if (sub == 0) { qks.push_back(0); return; }
        vector<int> verts;
        for (int i = 0; i < n; ++i) if (sub & (1u << i)) verts.push_back(i);
        uint32_t forced = 0;
        for (int u : verts) if ((in[u] & sub) == 0) forced |= (1u << u);
        uint32_t rem = sub & ~forced;
        uint32_t f = forced;
        while (f) {
            int u = __builtin_ctz(f); f &= f - 1;
            rem &= ~(out[u] | in[u]);
        }
        auto bt = [&](auto&& self, uint32_t cur, uint32_t avail) -> void {
            if ((int)qks.size() >= cap) return;
            uint32_t n1 = cur | (Nplus(cur) & sub);
            uint32_t n2 = n1 | (Nplus(n1) & sub);
            if (n2 == sub) {
                qks.push_back(cur);
            }
            if (avail == 0) return;
            int u = __builtin_ctz(avail);
            uint32_t bit = 1u << u;
            uint32_t navail = avail & ~bit;
            self(self, cur | bit, navail & ~(out[u] | in[u]));
            self(self, cur, navail);
        };
        bt(bt, forced, rem);
    }

    uint32_t maximal_acyclic(uint32_t seed = 0) const {
        uint32_t B = seed;
        bool ch = true;
        while (ch) {
            ch = false;
            int best_v = -1;
            int best_score = -1;
            for (int v = 0; v < n; ++v) {
                if (B & (1u << v)) continue;
                if (is_acyclic(B | (1u << v))) {
                    int sc = ((in[v] & B) == 0 ? 100 : 0) + __builtin_popcount(out[v]);
                    if (sc > best_score) { best_score = sc; best_v = v; }
                }
            }
            if (best_v != -1) {
                B |= (1u << best_v);
                ch = true;
            }
        }
        return B;
    }

    struct PeelingResult {
        int best_simple_revlift;
        int K1_size;
        int best_K2_S2p;
        int best_K2_smart;
        int sz_T2, sz_VD2, sz_U, sz_S2p;
    };

    PeelingResult eval_kls_peeling(uint32_t B) const {
        uint32_t full = (1u << n) - 1u;
        uint32_t R = acyclic_kernel(B);
        uint32_t NR = Nplus(R);
        uint32_t U = (full & ~B) & ~NR;
        vector<uint32_t> qks_U;
        enum_qks(U, qks_U, 256);
        int best_rev = n + 1;
        for (uint32_t QR : qks_U) {
            uint32_t Q = QR | (R & ~Nplus(QR));
            best_rev = min(best_rev, __builtin_popcount(Q));
        }

        uint32_t R0 = R;
        uint32_t rt = R;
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
        uint32_t K1 = R0 | T2;
        int K1_sz = __builtin_popcount(K1);

        int best_K2_S2p = n + 1;
        int best_K2_smart = n + 1;
        for (uint32_t WU : qks_U) {
            {
                uint32_t W = S2p | WU;
                uint32_t base = W | (R0 & ~Nplus(W));
                uint32_t n1 = NplusClosed(base);
                uint32_t n2 = NplusClosed(n1);
                uint32_t miss = T2 & ~n2;
                uint32_t Q = base | miss;
                if (is_qk(Q)) best_K2_S2p = min(best_K2_S2p, __builtin_popcount(Q));
            }
            {
                uint32_t base = WU | (R0 & ~Nplus(WU));
                uint32_t n1 = NplusClosed(base);
                uint32_t n2 = NplusClosed(n1);
                uint32_t miss = (T2 | S2p) & ~n2;
                uint32_t Q = base | miss;
                if (is_qk(Q)) best_K2_smart = min(best_K2_smart, __builtin_popcount(Q));
            }
        }
        return {best_rev, K1_sz, best_K2_S2p, best_K2_smart,
                __builtin_popcount(T2), __builtin_popcount(D2),
                __builtin_popcount(U), __builtin_popcount(S2p)};
    }
};

Digraph random_sf(int n, mt19937& rng, bool digons, int max_col = 0) {
    Digraph D(n);
    vector<int> col(n);
    for (int i = 0; i < n; ++i) col[i] = (max_col > 0) ? (i % max_col) : i;
    uniform_real_distribution<double> U(0.0, 1.0);
    double p = 0.2 + 0.5 * U(rng);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (max_col > 0 && col[i] == col[j]) continue;
            if (U(rng) < p) {
                if (U(rng) < 0.5) D.add_arc(i, j);
                else D.add_arc(j, i);
                if (digons && U(rng) < 0.25) { D.add_arc(i, j); D.add_arc(j, i); }
            }
        }
    }
    for (int v = 0; v < n; ++v) {
        if (D.in[v] == 0) {
            vector<int> cands;
            for (int u = 0; u < n; ++u)
                if (u != v && (max_col == 0 || col[u] != col[v])) cands.push_back(u);
            D.add_arc(cands[rng() % cands.size()], v);
        }
    }
    return D;
}

int main() {
    mt19937 rng(777);
    cout << "=== Attack B: KLS-Peeling (single maximal acyclic B) on general sf digraphs (n=7..13) ===\n";
    int total = 0, rev_fail = 0, k1_fail = 0, k1_k2s2p_fail = 0, k1_k2smart_fail = 0;
    int max_def_rev = -10, max_def_k1k2s2p = -10, max_def_smart = -10;
    bool printed_smart_fail = false;

    for (int n = 7; n <= 13; ++n) {
        for (int t = 0; t < 2000; ++t) {
            Digraph D = random_sf(n, rng, (t % 2 == 1), 0);
            uint32_t B = D.maximal_acyclic();
            auto res = D.eval_kls_peeling(B);
            total++;
            int half = n / 2;
            if (res.best_simple_revlift > half) rev_fail++;
            if (res.K1_size > half) k1_fail++;
            int b_s2p = min(res.K1_size, res.best_K2_S2p);
            int b_smart = min(res.K1_size, res.best_K2_smart);
            if (b_s2p > half) k1_k2s2p_fail++;
            if (b_smart > half) {
                k1_k2smart_fail++;
                if (!printed_smart_fail) {
                    printed_smart_fail = true;
                    cout << "FIRST SMART FAIL (random) at n=" << n << ": K1=" << res.K1_size
                         << " K2_s2p=" << res.best_K2_S2p << " K2_smart=" << res.best_K2_smart
                         << " T2=" << res.sz_T2 << " VD2=" << res.sz_VD2 << " U=" << res.sz_U
                         << " S2p=" << res.sz_S2p << "\n";
                }
            }
            max_def_rev = max(max_def_rev, res.best_simple_revlift - half);
            max_def_k1k2s2p = max(max_def_k1k2s2p, b_s2p - half);
            max_def_smart = max(max_def_smart, b_smart - half);
        }
    }
    cout << "Random general sf (" << total << " graphs):\n"
         << "  simple_revlift > n/2: " << rev_fail << " (max deficit " << max_def_rev << ")\n"
         << "  K1 alone > n/2:       " << k1_fail << "\n"
         << "  min(K1,K2_S2p) > n/2: " << k1_k2s2p_fail << " (max deficit " << max_def_k1k2s2p << ")\n"
         << "  min(K1,K2_smart)>n/2: " << k1_k2smart_fail << " (max deficit " << max_def_smart << ")\n\n";

    cout << "=== SA attacking KLS-Peeling (single greedy B AND n-seeded maximal acyclic B) ===\n";
    for (int n = 7; n <= 12; ++n) {
        int best_single = 0;
        Digraph worst_D(n);
        bool found_single_fail = false;
        for (int restart = 0; restart < 50; ++restart) {
            Digraph D = random_sf(n, rng, (restart % 2 == 1), 0);
            auto eval_obj = [&](const Digraph& G) -> int {
                uint32_t B = G.maximal_acyclic();
                auto r = G.eval_kls_peeling(B);
                int b = min(r.K1_size, r.best_K2_smart);
                return b * 100 + r.K1_size * 5 + r.sz_T2;
            };
            int cur = eval_obj(D);
            for (int step = 0; step < 500; ++step) {
                int b = cur / 100;
                if (b > best_single) { best_single = b; worst_D = D; }
                if (b > n / 2) found_single_fail = true;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                if (D2.out[u] & (1u << v)) D2.del_arc(u, v);
                else D2.add_arc(u, v);
                if (!D2.is_source_free()) continue;
                int nv = eval_obj(D2);
                if (nv >= cur || (rng() % 100) < 10) { D = D2; cur = nv; }
            }
        }
        cout << "n=" << n << " (target=" << (n/2) << "): SA max min(K1,K2_smart) on greedy B = " << best_single;
        if (found_single_fail) {
            auto r = worst_D.eval_kls_peeling(worst_D.maximal_acyclic());
            cout << " [FAIL! K1=" << r.K1_size << " K2_s2p=" << r.best_K2_S2p
                 << " K2_smart=" << r.best_K2_smart << " T2=" << r.sz_T2
                 << " U=" << r.sz_U << " S2p=" << r.sz_S2p << "]";
            int best_over_seeds = n + 1;
            for (int s = 0; s < n; ++s) {
                uint32_t Bs = worst_D.maximal_acyclic(1u << s);
                auto rs = worst_D.eval_kls_peeling(Bs);
                best_over_seeds = min(best_over_seeds, min(rs.K1_size, rs.best_K2_smart));
            }
            cout << " -> best over n-seeded maximal acyclic B = " << best_over_seeds << "\n";
            cout << "  arcs = [";
            bool first = true;
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (worst_D.out[u] & (1u << v)) {
                        if (!first) cout << ", ";
                        cout << "(" << u << "," << v << ")";
                        first = false;
                    }
            cout << "]\n";
        } else {
            cout << " [0 failures]\n";
        }
    }
    return 0;
}
