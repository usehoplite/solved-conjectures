#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n, k;
    uint32_t out[32], in[32], adj[32];
    int col[32];
    uint32_t all;

    void init(int N, int K) {
        n = N; k = K;
        all = (1u << n) - 1;
        for (int i = 0; i < n; ++i) {
            out[i] = in[i] = adj[i] = 0;
            col[i] = i % k;
        }
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    inline void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
        if (!((out[u] >> v) & 1u) && !((out[v] >> u) & 1u)) {
            adj[u] &= ~(1u << v);
            adj[v] &= ~(1u << u);
        }
    }
    inline uint32_t N1(uint32_t S) const {
        uint32_t r = S, x = S;
        while (x) {
            int u = __builtin_ctz(x);
            r |= out[u];
            x &= x - 1;
        }
        return r;
    }
    inline uint32_t N2(uint32_t S) const { return N1(N1(S)); }
    inline bool is_qk(uint32_t S) const { return N2(S) == all; }

    bool is_bipartite(uint32_t M) const {
        if (__builtin_popcount(M) <= 2) return true;
        uint32_t c0 = 0, c1 = 0, vis = 0, rem = M;
        while (rem) {
            int s = __builtin_ctz(rem);
            uint32_t q0 = (1u << s);
            c0 |= q0; vis |= q0;
            uint32_t frontier = q0;
            int side = 0;
            while (frontier) {
                uint32_t nxt = 0, f = frontier;
                while (f) {
                    int u = __builtin_ctz(f);
                    nxt |= (adj[u] & M);
                    f &= f - 1;
                }
                if (side == 0) {
                    if (nxt & c0) return false;
                    uint32_t nw = nxt & ~vis;
                    c1 |= nw; vis |= nw;
                    frontier = nw;
                } else {
                    if (nxt & c1) return false;
                    uint32_t nw = nxt & ~vis;
                    c0 |= nw; vis |= nw;
                    frontier = nw;
                }
                side ^= 1;
            }
            rem = M & ~vis;
        }
        return true;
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
    bool has_out_kernel(uint32_t M) const {
        return !M || has_out_kernel_rec(M, M);
    }
    bool is_out_kp(uint32_t M) const {
        if (is_bipartite(M)) return true;
        int sz = __builtin_popcount(M);
        if (!has_out_kernel(M)) return false;
        if (sz <= 11) {
            for (uint32_t sub = (M - 1) & M; sub; sub = (sub - 1) & M) {
                if (__builtin_popcount(sub) >= 3 && !is_bipartite(sub)) {
                    if (!has_out_kernel(sub)) return false;
                }
            }
            return true;
        }
        // Check triangles
        uint32_t a = M;
        while (a) {
            int u = __builtin_ctz(a);
            uint32_t b = (out[u] & ~in[u]) & M;
            while (b) {
                int v = __builtin_ctz(b);
                if (v > u) {
                    uint32_t c = (out[v] & ~in[v]) & (in[u] & ~out[u]) & M;
                    c &= ~((1u << (u + 1)) - 1);
                    if (c) return false;
                }
                b &= b - 1;
            }
            a &= a - 1;
        }
        return true;
    }

    void bk(uint32_t R, uint32_t P, uint32_t X, vector<uint32_t>& qks, int limit = 100000) const {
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
            uint32_t non_adj = all & ~adj[u] & ~(1u << u);
            int c = __builtin_popcount(P & non_adj);
            if (c > best) { best = c; pivot = u; }
            tmp &= tmp - 1;
        }
        uint32_t pivot_non_adj = all & ~adj[pivot] & ~(1u << pivot);
        uint32_t cand = P & ~pivot_non_adj;
        while (cand) {
            int v = __builtin_ctz(cand);
            uint32_t bit = 1u << v;
            uint32_t non_adj = all & ~adj[v] & ~bit;
            bk(R | bit, P & non_adj, X & non_adj, qks, limit);
            if ((int)qks.size() >= limit) return;
            P &= ~bit;
            X |= bit;
            cand &= ~bit;
        }
    }
    vector<uint32_t> maximal_qks(int limit = 100000) const {
        vector<uint32_t> qks;
        bk(0, all, 0, qks, limit);
        return qks;
    }
};

struct Eval {
    int nqk, bip, outkp, outk;
    bool ps;
};

Eval evaluate(const Digraph& G, bool full_check = false) {
    auto qks = G.maximal_qks();
    Eval e{(int)qks.size(), 0, 0, 0, false};
    vector<uint32_t> n1s;
    if (full_check) n1s.reserve(qks.size());
    for (uint32_t S : qks) {
        uint32_t n1 = G.N1(S);
        if (full_check) n1s.push_back(n1);
        uint32_t R = G.all & ~n1;
        if (G.is_bipartite(R)) {
            e.bip++;
            e.outkp++;
            e.outk++;
        } else if (full_check) {
            if (G.has_out_kernel(R)) {
                e.outk++;
                if (G.is_out_kp(R)) e.outkp++;
            }
        }
    }
    if (full_check) {
        if (e.outk > 0) e.ps = true;
        else {
            for (size_t i = 0; i < n1s.size() && !e.ps; ++i)
                for (size_t j = i; j < n1s.size(); ++j)
                    if ((n1s[i] | n1s[j]) == G.all) { e.ps = true; break; }
        }
    }
    return e;
}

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

void hard_sa(int k, int n, double p, bool digons, int restarts, int steps, mt19937& rng) {
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if ((i % k) != (j % k)) pairs.push_back({i, j});

    int min_bip = 1e9, bip_fails = 0, outkp_fails = 0, outk_fails = 0, ps_fails = 0;
    bool printed = false;
    uniform_real_distribution<double> U(0.0, 1.0);

    for (int r = 0; r < restarts; ++r) {
        Digraph G; G.init(n, k);
        for (auto [u, v] : pairs) {
            if (U(rng) < p) {
                if (digons && U(rng) < 0.2) { G.add_arc(u, v); G.add_arc(v, u); }
                else if (U(rng) < 0.5) G.add_arc(u, v);
                else G.add_arc(v, u);
            }
        }
        Eval cur = evaluate(G, false);
        double curE = cur.bip * 10.0 + cur.nqk * 0.01;

        for (int s = 0; s < steps; ++s) {
            if (cur.bip < min_bip) min_bip = cur.bip;
            if (cur.bip == 0) {
                Eval full = evaluate(G, true);
                bip_fails++;
                if (full.outkp == 0) outkp_fails++;
                if (full.outk == 0) outk_fails++;
                if (!full.ps) ps_fails++;
                if (!printed) {
                    printed = true;
                    print_digraph(G, "BIP_FAIL k=" + to_string(k) + " n=" + to_string(n) +
                                  " nqk=" + to_string(full.nqk) +
                                  " outkp=" + to_string(full.outkp) +
                                  " outk=" + to_string(full.outk) +
                                  " ps=" + to_string(full.ps));
                }
                break;
            }
            auto [u, v] = pairs[rng() % pairs.size()];
            bool uv = (G.out[u] >> v) & 1u, vu = (G.out[v] >> u) & 1u;
            int old_st = (uv ? 1 : 0) | (vu ? 2 : 0);
            int max_st = digons ? 4 : 3;
            int new_st = (old_st + 1 + (rng() % (max_st - 1))) % max_st;
            G.rem_arc(u, v); G.rem_arc(v, u);
            if (new_st & 1) G.add_arc(u, v);
            if (new_st & 2) G.add_arc(v, u);

            Eval nxt = evaluate(G, false);
            double nxtE = nxt.bip * 10.0 + nxt.nqk * 0.01;
            double T = 8.0 * pow(0.01, (double)s / steps);
            if (nxtE <= curE || U(rng) < exp((curE - nxtE) / T)) {
                cur = nxt; curE = nxtE;
            } else {
                G.rem_arc(u, v); G.rem_arc(v, u);
                if (old_st & 1) G.add_arc(u, v);
                if (old_st & 2) G.add_arc(v, u);
            }
        }
    }
    cout << "HARD_SA k=" << k << " n=" << n << " p=" << p << " dig=" << digons
         << " (R=" << restarts << ",S=" << steps << ")"
         << " | min_bip=" << min_bip
         << " | fails(bip/outkp/outk/ps)=" << bip_fails << "/" << outkp_fails << "/" << outk_fails << "/" << ps_fails
         << "\n" << flush;
}

int main() {
    mt19937 rng(12345);
    cout << "=== Sanity check: k=7, n=7 (should find Paley_7!) ===\n";
    hard_sa(7, 7, 1.0, false, 30, 500, rng);

    cout << "\n=== Hard SA on k=6 (n=7..14, oriented) ===\n";
    for (int n : {7, 8, 9, 10, 11, 12, 13, 14}) {
        for (double p : {0.60, 0.85, 1.0}) {
            hard_sa(6, n, p, false, 40, (n <= 11 ? 1500 : 800), rng);
        }
    }

    cout << "\n=== Hard SA on k=5 (n=7..14, oriented) ===\n";
    for (int n : {7, 8, 9, 10, 12, 14}) {
        for (double p : {0.55, 0.80, 1.0}) {
            hard_sa(5, n, p, false, 40, (n <= 11 ? 1500 : 800), rng);
        }
    }

    cout << "\n=== Hard SA on k=4 (n=8, 10, 12) ===\n";
    for (int n : {8, 10, 12}) {
        hard_sa(4, n, 0.70, false, 30, 1000, rng);
    }
    return 0;
}
