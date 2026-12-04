#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20], adj[20];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); memset(adj, 0, sizeof(adj)); }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        adj[u] |= (1u << v); adj[v] |= (1u << u);
    }
};

uint32_t nplus_closed(const Digraph &D, uint32_t S) {
    uint32_t res = S;
    for (uint32_t x = S; x; x &= x - 1) res |= D.out[__builtin_ctz(x)];
    return res;
}
uint32_t npp_closed(const Digraph &D, uint32_t S) {
    uint32_t n1 = nplus_closed(D, S);
    uint32_t n2 = n1;
    for (uint32_t x = n1; x; x &= x - 1) n2 |= D.out[__builtin_ctz(x)];
    return n2;
}

// Compute all M-Completion QKs of D (capped at max_qks for speed)
vector<uint32_t> get_mcomp_qks(const Digraph &D, int max_qks = 300) {
    uint32_t full = (1u << D.n) - 1;
    vector<uint32_t> res;
    unordered_set<uint32_t> seen;
    for (int u = 0; u < D.n && (int)res.size() < max_qks; u++) {
        uint32_t n1_u = (1u << u) | D.out[u];
        uint32_t n2_u = n1_u;
        for (uint32_t x = n1_u; x; x &= x - 1) n2_u |= D.out[__builtin_ctz(x)];
        uint32_t Bu = D.in[u] & ~n2_u;
        uint32_t Mu = full & ~((1u << u) | D.adj[u]);
        if (Mu == 0) {
            if (Bu == 0) {
                uint32_t q = 1u << u;
                if (seen.insert(q).second) res.push_back(q);
            }
            continue;
        }
        int local_cnt = 0;
        function<void(uint32_t, uint32_t, uint32_t)> rec = [&](uint32_t cand, uint32_t cur_q, uint32_t cur_npp) {
            if ((int)res.size() >= max_qks || local_cnt >= 150) return;
            if (cur_npp == Mu) {
                local_cnt++;
                uint32_t n1 = cur_q;
                for (uint32_t x = cur_q; x; x &= x - 1) n1 |= D.out[__builtin_ctz(x)];
                uint32_t n2 = n1;
                for (uint32_t x = n1; x; x &= x - 1) n2 |= D.out[__builtin_ctz(x)];
                if ((Bu & ~n2) == 0) {
                    uint32_t q = cur_q | (1u << u);
                    if (seen.insert(q).second) res.push_back(q);
                }
                if (cand == 0) return;
                int v = __builtin_ctz(cand);
                uint32_t rem_cand = cand & ~(1u << v);
                rec(rem_cand & ~D.adj[v], cur_q | (1u << v), cur_npp);
                rec(rem_cand, cur_q, cur_npp);
                return;
            }
            uint32_t rem = Mu & ~cur_npp;
            int best_cnt = 100;
            uint32_t best_doms = 0;
            for (uint32_t r = rem; r; r &= r - 1) {
                int v = __builtin_ctz(r);
                uint32_t in_v = D.in[v] & Mu;
                uint32_t doms = (1u << v) | in_v;
                uint32_t c2 = cand & ~doms;
                for (uint32_t c = c2; c; c &= c - 1) {
                    int w = __builtin_ctz(c);
                    if (D.out[w] & in_v) doms |= (1u << w);
                }
                doms &= cand;
                int cnt = __builtin_popcount(doms);
                if (cnt == 0) return;
                if (cnt < best_cnt) {
                    best_cnt = cnt; best_doms = doms;
                    if (cnt == 1) break;
                }
            }
            uint32_t next_cand = cand;
            for (uint32_t d = best_doms; d; d &= d - 1) {
                int w = __builtin_ctz(d);
                uint32_t n1 = (D.out[w] & Mu) | (1u << w);
                uint32_t n2 = n1;
                for (uint32_t x = D.out[w] & Mu; x; x &= x - 1) n2 |= (D.out[__builtin_ctz(x)] & Mu);
                rec(next_cand & ~((1u << w) | D.adj[w]), cur_q | (1u << w), cur_npp | n2);
                next_cand &= ~(1u << w);
            }
        };
        rec(Mu, 0, 0);
    }
    return res;
}

// Fast MWU estimate of min_w max_{Q in qks} w(N^+[Q])
double mwu_wlqk(const Digraph &D, const vector<uint32_t> &qks) {
    if (qks.empty()) return 0.0;
    int m = qks.size();
    vector<uint32_t> cov(m);
    for (int i = 0; i < m; i++) cov[i] = nplus_closed(D, qks[i]);
    vector<double> w(D.n, 1.0 / D.n);
    vector<double> w_avg(D.n, 0.0);
    int iters = 60;
    double eta = 0.6;
    for (int it = 0; it < iters; it++) {
        // Find Q maximizing w(cov[i])
        int best_i = 0;
        double best_v = -1.0;
        for (int i = 0; i < m; i++) {
            double s = 0;
            for (uint32_t x = cov[i]; x; x &= x - 1) s += w[__builtin_ctz(x)];
            if (s > best_v) { best_v = s; best_i = i; }
        }
        for (int v = 0; v < D.n; v++) w_avg[v] += w[v];
        // Decrease weight on vertices covered by best_i
        double sum_w = 0;
        for (int v = 0; v < D.n; v++) {
            if ((cov[best_i] >> v) & 1) w[v] *= exp(-eta);
            sum_w += w[v];
        }
        for (int v = 0; v < D.n; v++) w[v] /= sum_w;
    }
    for (int v = 0; v < D.n; v++) w_avg[v] /= iters;
    double val = 0.0;
    for (int i = 0; i < m; i++) {
        double s = 0;
        for (uint32_t x = cov[i]; x; x &= x - 1) s += w_avg[__builtin_ctz(x)];
        val = max(val, s);
    }
    return val;
}

int main() {
    mt19937 rng(2026);
    uniform_real_distribution<double> U(0, 1);

    for (int allow_digon : {0, 1}) {
        for (int n : {6, 7, 8, 9, 10, 11}) {
            double best_val = 1.0;
            Digraph best_D(n);
            int empty_cnt = 0;
            for (int restart = 0; restart < 120; restart++) {
                Digraph D(n);
                double p = 0.15 + 0.55 * (restart % 6) / 5.0;
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (allow_digon) {
                            if (U(rng) < p) D.add_arc(i, j);
                            if (U(rng) < p) D.add_arc(j, i);
                        } else {
                            if (U(rng) < p) {
                                if (rng() & 1) D.add_arc(i, j);
                                else D.add_arc(j, i);
                            }
                        }
                    }
                }
                auto qks = get_mcomp_qks(D);
                double cur = mwu_wlqk(D, qks);
                if (qks.empty()) empty_cnt++;
                if (cur < best_val) { best_val = cur; best_D = D; }
                for (int step = 0; step < 400; step++) {
                    Digraph D2 = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (allow_digon) {
                        D2.out[u] ^= (1u << v);
                        D2.in[v] ^= (1u << u);
                        if (((D2.out[u] >> v) & 1) || ((D2.out[v] >> u) & 1)) {
                            D2.adj[u] |= (1u << v); D2.adj[v] |= (1u << u);
                        } else {
                            D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                        }
                    } else {
                        int st = ((D2.out[u] >> v) & 1) ? 1 : (((D2.out[v] >> u) & 1) ? 2 : 0);
                        int nst = (st + 1 + (rng() % 2)) % 3;
                        D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                        D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                        D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                        if (nst == 1) D2.add_arc(u, v);
                        else if (nst == 2) D2.add_arc(v, u);
                    }
                    auto qks2 = get_mcomp_qks(D2);
                    double val2 = mwu_wlqk(D2, qks2);
                    if (qks2.empty()) empty_cnt++;
                    if (val2 < best_val) { best_val = val2; best_D = D2; }
                    double T = max(0.003, 0.08 * (1.0 - step / 400.0));
                    if (val2 <= cur || U(rng) < exp((cur - val2) / T)) {
                        D = D2; cur = val2;
                    }
                }
            }
            cout << "dig=" << allow_digon << " n=" << n << ": min_mcomp_WLQK=" << best_val << " empty=" << empty_cnt << endl;
            if (best_val < 0.505) {
                cout << "  WITNESS (dig=" << allow_digon << ", n=" << n << "):" << endl;
                for (int i = 0; i < n; i++) {
                    cout << "    " << i << ":";
                    for (int j = 0; j < n; j++) if ((best_D.out[i] >> j) & 1) cout << " " << j;
                    cout << endl;
                }
            }
        }
    }
    return 0;
}
