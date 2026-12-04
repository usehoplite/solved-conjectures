#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n, k;
    uint32_t out[32], in[32], adj[32];
    int col[32];
    uint32_t all;

    void init(int N, int K) {
        n = N; k = K; all = (1u << n) - 1;
        for (int i = 0; i < n; ++i) {
            out[i] = in[i] = adj[i] = 0;
            col[i] = i % k;
        }
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        adj[u] |= (1u << v); adj[v] |= (1u << u);
    }
    inline void rem_arc(int u, int v) {
        out[u] &= ~(1u << v); in[v] &= ~(1u << u);
        if (!((out[u] >> v) & 1u) && !((out[v] >> u) & 1u)) {
            adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
        }
    }
    inline uint32_t N1(uint32_t S) const {
        uint32_t r = S, x = S;
        while (x) { int u = __builtin_ctz(x); r |= out[u]; x &= x - 1; }
        return r;
    }
    inline bool is_qk(uint32_t S) const { return N1(N1(S)) == all; }

    inline bool is_bipartite(uint32_t M) const {
        if (__builtin_popcount(M) <= 2) return true;
        uint32_t c0 = 0, c1 = 0, vis = 0, rem = M;
        while (rem) {
            int s = __builtin_ctz(rem);
            c0 |= (1u << s); vis |= (1u << s);
            uint32_t fr = (1u << s); int side = 0;
            while (fr) {
                uint32_t nxt = 0, f = fr;
                while (f) { int u = __builtin_ctz(f); nxt |= (adj[u] & M); f &= f - 1; }
                if (side == 0) {
                    if (nxt & c0) return false;
                    uint32_t nw = nxt & ~vis; c1 |= nw; vis |= nw; fr = nw;
                } else {
                    if (nxt & c1) return false;
                    uint32_t nw = nxt & ~vis; c0 |= nw; vis |= nw; fr = nw;
                }
                side ^= 1;
            }
            rem = M & ~vis;
        }
        return true;
    }

    inline bool has_pure_c3(uint32_t M) const {
        if (__builtin_popcount(M) < 3) return false;
        uint32_t a = M;
        while (a) {
            int u = __builtin_ctz(a);
            uint32_t b = (out[u] & ~in[u]) & M;
            while (b) {
                int v = __builtin_ctz(b);
                if (v > u) {
                    uint32_t c = (out[v] & ~in[v]) & (in[u] & ~out[u]) & M;
                    c &= ~((1u << (u + 1)) - 1);
                    if (c) return true;
                }
                b &= b - 1;
            }
            a &= a - 1;
        }
        return false;
    }

    bool has_out_kernel_rec(uint32_t avail, uint32_t uncov) const {
        if (!uncov) return true;
        int best_v = -1, best_cnt = 100;
        uint32_t u = uncov;
        while (u) {
            int v = __builtin_ctz(u);
            uint32_t doms = (in[v] | (1u << v)) & avail;
            int c = __builtin_popcount(doms);
            if (c == 0) return false;
            if (c < best_cnt) { best_cnt = c; best_v = v; if (c == 1) break; }
            u &= u - 1;
        }
        uint32_t doms = (in[best_v] | (1u << best_v)) & avail;
        while (doms) {
            int w = __builtin_ctz(doms);
            if (has_out_kernel_rec(avail & ~(adj[w] | (1u << w)), uncov & ~(out[w] | (1u << w)))) return true;
            doms &= doms - 1;
        }
        return false;
    }
    bool has_out_kernel(uint32_t M) const { return !M || has_out_kernel_rec(M, M); }

    void bk(uint32_t R, uint32_t P, uint32_t X, vector<uint32_t>& qks, int limit = 15000) const {
        if ((int)qks.size() >= limit) return;
        if (!P && !X) {
            if (is_qk(R)) qks.push_back(R);
            return;
        }
        uint32_t PX = P | X;
        int pivot = -1, best = -1;
        uint32_t tmp = PX;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            uint32_t na = all & ~adj[u] & ~(1u << u);
            int c = __builtin_popcount(P & na);
            if (c > best) { best = c; pivot = u; }
            tmp &= tmp - 1;
        }
        uint32_t cand = P & (adj[pivot] | (1u << pivot));
        while (cand) {
            int v = __builtin_ctz(cand);
            uint32_t bit = 1u << v;
            uint32_t na = all & ~adj[v] & ~bit;
            bk(R | bit, P & na, X & na, qks, limit);
            if ((int)qks.size() >= limit) return;
            P &= ~bit; X |= bit; cand &= ~bit;
        }
    }
    vector<uint32_t> maximal_qks(int limit = 15000) const {
        vector<uint32_t> qks;
        bk(0, all, 0, qks, limit);
        return qks;
    }
};

void print_digraph(const Digraph& G, const string& tag) {
    cout << "=== FOUND [" << tag << "] n=" << G.n << " k=" << G.k << " ===\n";
    cout << "cols = [";
    for (int i = 0; i < G.n; ++i) cout << G.col[i] << (i + 1 < G.n ? "," : "");
    cout << "]\narcs = [";
    bool first = true;
    for (int i = 0; i < G.n; ++i)
        for (int j = 0; j < G.n; ++j)
            if ((G.out[i] >> j) & 1u) {
                if (!first) cout << ",";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
    cout << "]\n" << flush;
}

struct Stats {
    int nqk, bip, c3f, outk, ps_pairs;
};

Stats eval_full(const Digraph& G) {
    auto qks = G.maximal_qks();
    Stats st{(int)qks.size(), 0, 0, 0, 0};
    vector<uint32_t> n1s;
    n1s.reserve(qks.size());
    for (uint32_t S : qks) {
        uint32_t n1 = G.N1(S);
        n1s.push_back(n1);
        uint32_t R = G.all & ~n1;
        if (G.is_bipartite(R)) { st.bip++; st.c3f++; st.outk++; }
        else {
            if (!G.has_pure_c3(R)) st.c3f++;
            if (G.has_out_kernel(R)) st.outk++;
        }
    }
    for (size_t i = 0; i < n1s.size(); ++i)
        for (size_t j = i; j < n1s.size(); ++j)
            if ((n1s[i] | n1s[j]) == G.all) st.ps_pairs++;
    return st;
}

int main() {
    mt19937 rng(20261204);
    uniform_real_distribution<double> U(0, 1);

    vector<pair<int,int>> g18_arcs = {
        {0,1},{0,4},{0,7},{0,8},{0,10},{0,11},{0,14},{0,16},{1,4},{1,14},{1,16},{1,17},
        {2,1},{2,9},{3,1},{3,2},{3,5},{3,8},{3,11},{3,14},{4,2},{4,12},{5,0},{5,1},{5,2},
        {5,4},{5,6},{5,12},{5,13},{5,15},{6,1},{6,2},{6,3},{6,4},{6,11},{6,14},{6,15},{6,17},
        {7,6},{7,11},{7,12},{7,17},{8,1},{8,5},{8,6},{8,9},{8,10},{8,11},{8,12},{8,13},{8,17},
        {9,0},{9,1},{9,4},{9,5},{9,7},{9,10},{9,11},{9,12},{10,1},{10,2},{10,3},{10,5},{10,6},
        {10,7},{10,11},{10,13},{10,15},{10,17},{11,1},{11,13},{11,16},{12,1},{12,2},{12,10},
        {12,11},{12,14},{12,17},{13,0},{13,2},{13,3},{13,4},{13,6},{13,9},{13,12},{13,16},{13,17},
        {14,4},{14,5},{14,7},{14,9},{14,10},{14,11},{14,13},{15,0},{15,1},{15,2},{15,7},{15,8},
        {15,11},{15,12},{15,13},{15,14},{16,2},{16,3},{16,5},{16,6},{16,8},{16,12},{16,15},
        {17,0},{17,2},{17,4},{17,9},{17,14},{17,15},{17,16}
    };
    Digraph G0; G0.init(18, 6);
    for (auto [u, v] : g18_arcs) G0.add_arc(u, v);
    Stats s0 = eval_full(G0);
    cout << "G18_okp initial: nqk=" << s0.nqk << " bip=" << s0.bip << " c3f=" << s0.c3f
         << " outk=" << s0.outk << " ps_pairs=" << s0.ps_pairs << "\n" << flush;

    vector<pair<int,int>> pairs;
    for (int i = 0; i < 18; ++i)
        for (int j = i + 1; j < 18; ++j)
            if ((i % 6) != (j % 6)) pairs.push_back({i, j});

    int best_outk = s0.outk, best_ps = s0.ps_pairs;
    bool printed_outk = false, printed_ps = false;
    for (int r = 0; r < 80; ++r) {
        Digraph G = G0;
        if (r > 0) {
            for (int k = 0; k < 5; ++k) {
                auto [u, w] = pairs[rng() % pairs.size()];
                bool uv = (G.out[u] >> w) & 1u, vu = (G.out[w] >> u) & 1u;
                int old_st = (uv ? 1 : 0) | (vu ? 2 : 0);
                int new_st = (old_st + 1 + (rng() % 2)) % 3;
                G.rem_arc(u, w); G.rem_arc(w, u);
                if (new_st & 1) G.add_arc(u, w);
                if (new_st & 2) G.add_arc(w, u);
            }
        }
        Stats cur = eval_full(G);
        auto energy = [&](const Stats& st) -> double {
            return st.ps_pairs * 50.0 + st.outk * 20.0 + st.c3f * 5.0 + st.nqk * 0.05;
        };
        double curE = energy(cur);
        for (int step = 0; step < 2000; ++step) {
            if (cur.outk < best_outk) best_outk = cur.outk;
            if (cur.ps_pairs < best_ps) best_ps = cur.ps_pairs;
            if (cur.outk == 0 && !printed_outk) {
                printed_outk = true;
                print_digraph(G, "6COL_OUTK_FAIL nqk=" + to_string(cur.nqk) +
                              " c3f=" + to_string(cur.c3f) + " outk=0 ps_pairs=" + to_string(cur.ps_pairs));
            }
            if (cur.ps_pairs == 0 && !printed_ps) {
                printed_ps = true;
                print_digraph(G, "6COL_PAIRSPLIT_FAIL nqk=" + to_string(cur.nqk) +
                              " c3f=" + to_string(cur.c3f) + " outk=" + to_string(cur.outk) + " ps=0");
                break;
            }
            auto [u, w] = pairs[rng() % pairs.size()];
            bool uv = (G.out[u] >> w) & 1u, vu = (G.out[w] >> u) & 1u;
            int old_st = (uv ? 1 : 0) | (vu ? 2 : 0);
            int new_st;
            if (old_st == 0) new_st = (rng() & 1) ? 1 : 2;
            else if (U(rng) < 0.15) new_st = 0;
            else new_st = (old_st == 1) ? 2 : 1;
            G.rem_arc(u, w); G.rem_arc(w, u);
            if (new_st & 1) G.add_arc(u, w);
            if (new_st & 2) G.add_arc(w, u);
            Stats nxt = eval_full(G);
            double nxtE = energy(nxt);
            double T = 10.0 * pow(0.01, (double)step / 2000.0);
            if (nxtE <= curE || U(rng) < exp((curE - nxtE) / T)) {
                cur = nxt; curE = nxtE;
            } else {
                G.rem_arc(u, w); G.rem_arc(w, u);
                if (old_st & 1) G.add_arc(u, w);
                if (old_st & 2) G.add_arc(w, u);
            }
        }
        if (printed_ps) break;
    }
    cout << "G18_okp push result: best_outk=" << best_outk << " best_ps_pairs=" << best_ps << "\n" << flush;

    vector<pair<int,int>> pairs5;
    for (int i = 0; i < 20; ++i)
        for (int j = i + 1; j < 20; ++j)
            if ((i % 5) != (j % 5)) pairs5.push_back({i, j});
    int min_bip5 = 1e9, fails5 = 0;
    for (int r = 0; r < 60; ++r) {
        Digraph G; G.init(20, 5);
        for (auto [u, v] : pairs5)
            if (U(rng) < 0.92) { if (U(rng) < 0.5) G.add_arc(u, v); else G.add_arc(v, u); }
        auto eval5 = [&](const Digraph& H) -> pair<int,int> {
            auto qks = H.maximal_qks(5000);
            int b = 0;
            for (uint32_t S : qks) if (H.is_bipartite(H.all & ~H.N1(S))) b++;
            return {b, (int)qks.size()};
        };
        auto [cb, cnq] = eval5(G);
        double curE = cb * 20.0 + cnq * 0.03;
        for (int step = 0; step < 1500; ++step) {
            if (cb < min_bip5) min_bip5 = cb;
            if (cb == 0) {
                fails5++;
                print_digraph(G, "5COL_N20_BIP_FAIL nqk=" + to_string(cnq));
                break;
            }
            auto [u, w] = pairs5[rng() % pairs5.size()];
            bool uv = (G.out[u] >> w) & 1u, vu = (G.out[w] >> u) & 1u;
            int old_st = (uv ? 1 : 0) | (vu ? 2 : 0);
            int new_st = (old_st == 0) ? ((rng() & 1) ? 1 : 2) : ((U(rng) < 0.15) ? 0 : (old_st == 1 ? 2 : 1));
            G.rem_arc(u, w); G.rem_arc(w, u);
            if (new_st & 1) G.add_arc(u, w);
            if (new_st & 2) G.add_arc(w, u);
            auto [nb, nnq] = eval5(G);
            double nxtE = nb * 20.0 + nnq * 0.03;
            double T = 6.0 * pow(0.01, (double)step / 1500.0);
            if (nxtE <= curE || U(rng) < exp((curE - nxtE) / T)) {
                cb = nb; cnq = nnq; curE = nxtE;
            } else {
                G.rem_arc(u, w); G.rem_arc(w, u);
                if (old_st & 1) G.add_arc(u, w);
                if (old_st & 2) G.add_arc(w, u);
            }
        }
        if (fails5) break;
    }
    cout << "5-col n=20 BIP SA: min_bip=" << min_bip5 << " fails=" << fails5 << "/60\n";
    return 0;
}
