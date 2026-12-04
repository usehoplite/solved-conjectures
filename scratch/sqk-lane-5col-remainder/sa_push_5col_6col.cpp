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

    bool has_pure_c3(uint32_t M) const {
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
    bool has_out_kernel(uint32_t M) const {
        return !M || has_out_kernel_rec(M, M);
    }
    bool is_out_kp(uint32_t M) const {
        if (is_bipartite(M)) return true;
        if (has_pure_c3(M)) return false;
        if (!has_out_kernel(M)) return false;
        int sz = __builtin_popcount(M);
        if (sz <= 9) {
            for (uint32_t sub = (M - 1) & M; sub; sub = (sub - 1) & M) {
                if (__builtin_popcount(sub) >= 3 && !is_bipartite(sub)) {
                    if (!has_out_kernel(sub)) return false;
                }
            }
        }
        return true;
    }

    void bk(uint32_t R, uint32_t P, uint32_t X, vector<uint32_t>& qks, int limit = 20000) const {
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
    vector<uint32_t> maximal_qks(int limit = 20000) const {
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

void attack_dense(int k, int n, double p_init, double p_del_move, bool target_outkp,
                  int restarts, int steps, mt19937& rng) {
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if ((i % k) != (j % k)) pairs.push_back({i, j});

    int min_val = 1e9, fails = 0;
    bool printed = false;
    uniform_real_distribution<double> U(0.0, 1.0);

    auto eval = [&](const Digraph& G, int& nqk) -> int {
        auto qks = G.maximal_qks();
        nqk = (int)qks.size();
        int cnt = 0;
        for (uint32_t S : qks) {
            uint32_t R = G.all & ~G.N1(S);
            if (!target_outkp) {
                if (G.is_bipartite(R)) cnt++;
            } else {
                if (G.is_out_kp(R)) cnt++;
            }
        }
        return cnt;
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph G; G.init(n, k);
        for (auto [u, v] : pairs) {
            if (U(rng) < p_init) {
                if (U(rng) < 0.5) G.add_arc(u, v); else G.add_arc(v, u);
            }
        }
        int nqk = 0;
        int curV = eval(G, nqk);
        double curE = curV * 20.0 + nqk * 0.05;

        for (int s = 0; s < steps; ++s) {
            if (curV < min_val) min_val = curV;
            if (curV == 0) {
                fails++;
                if (!printed) {
                    printed = true;
                    // Full check
                    auto qks = G.maximal_qks();
                    int bip = 0, outkp = 0, outk = 0;
                    vector<uint32_t> n1s;
                    for (uint32_t S : qks) {
                        uint32_t n1 = G.N1(S); n1s.push_back(n1);
                        uint32_t R = G.all & ~n1;
                        if (G.is_bipartite(R)) { bip++; outkp++; outk++; }
                        else if (G.has_out_kernel(R)) {
                            outk++;
                            if (G.is_out_kp(R)) outkp++;
                        }
                    }
                    bool ps = (outk > 0);
                    for (size_t i = 0; i < n1s.size() && !ps; ++i)
                        for (size_t j = i; j < n1s.size(); ++j)
                            if ((n1s[i] | n1s[j]) == G.all) { ps = true; break; }
                    print_digraph(G, string(target_outkp ? "OUTKP" : "BIP") + "_FAIL k=" + to_string(k) +
                                  " n=" + to_string(n) + " nqk=" + to_string(qks.size()) +
                                  " bip=" + to_string(bip) + " outkp=" + to_string(outkp) +
                                  " outk=" + to_string(outk) + " ps=" + to_string(ps));
                }
                break;
            }
            auto [u, w] = pairs[rng() % pairs.size()];
            bool uv = (G.out[u] >> w) & 1u, vu = (G.out[w] >> u) & 1u;
            int old_st = (uv ? 1 : 0) | (vu ? 2 : 0);
            int new_st;
            if (old_st == 0) {
                new_st = (rng() & 1) ? 1 : 2;
            } else {
                if (U(rng) < p_del_move) new_st = 0;
                else new_st = (old_st == 1) ? 2 : 1;
            }
            G.rem_arc(u, w); G.rem_arc(w, u);
            if (new_st & 1) G.add_arc(u, w);
            if (new_st & 2) G.add_arc(w, u);

            int nnqk = 0;
            int nxtV = eval(G, nnqk);
            double nxtE = nxtV * 20.0 + nnqk * 0.05;
            double T = 8.0 * pow(0.01, (double)s / steps);
            if (nxtE <= curE || U(rng) < exp((curE - nxtE) / T)) {
                curV = nxtV; nqk = nnqk; curE = nxtE;
            } else {
                G.rem_arc(u, w); G.rem_arc(w, u);
                if (old_st & 1) G.add_arc(u, w);
                if (old_st & 2) G.add_arc(w, u);
            }
        }
    }
    cout << "DENSE_SA " << (target_outkp ? "OUTKP" : "BIP") << " k=" << k << " n=" << n
         << " p0=" << p_init << " pdel=" << p_del_move
         << " | min=" << min_val << " fails=" << fails << "/" << restarts << "\n" << flush;
}

int main() {
    mt19937 rng(2026);
    cout << "=== A. Attack 6-col Bipartite Remainder (find smallest n <= 13) ===\n";
    for (int n : {10, 11, 12, 13}) {
        attack_dense(6, n, 0.90, 0.25, false, 100, 1500, rng);
    }
    cout << "\n=== B. Attack 6-col Out-KP Remainder (near-complete n=12..18) ===\n";
    for (int n : {12, 14, 15, 16, 18}) {
        attack_dense(6, n, 0.90, 0.20, true, 80, 1500, rng);
    }
    cout << "\n=== C. Attack 5-col Bipartite Remainder (near-complete n=10..18) ===\n";
    for (int n : {10, 12, 14, 15, 16, 18}) {
        attack_dense(5, n, 0.90, 0.20, false, 80, 1500, rng);
    }
    cout << "\n=== D. Attack 5-col Out-KP Remainder (near-complete n=12..18) ===\n";
    for (int n : {12, 15, 18}) {
        attack_dense(5, n, 0.90, 0.20, true, 60, 1500, rng);
    }
    return 0;
}
