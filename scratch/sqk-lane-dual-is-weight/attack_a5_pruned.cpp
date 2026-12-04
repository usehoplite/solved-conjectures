#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> adj, radj;
    Digraph(int n_ = 0) : n(n_), adj(n_, 0), radj(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        adj[u] |= (1u << v);
        radj[v] |= (1u << u);
    }
    void rebuild_radj() {
        radj.assign(n, 0);
        for (int u = 0; u < n; ++u)
            for (uint32_t m = adj[u]; m; m &= m - 1)
                radj[__builtin_ctz(m)] |= (1u << u);
    }
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (radj[v] == 0) return false;
        return true;
    }
    uint32_t out_set(uint32_t S) const {
        uint32_t res = 0;
        for (uint32_t m = S; m; m &= m - 1) res |= adj[__builtin_ctz(m)];
        return res;
    }
    uint32_t dom2(uint32_t S, uint32_t sub = ~0u) const {
        uint32_t d1 = S;
        for (uint32_t m = S; m; m &= m - 1) d1 |= (adj[__builtin_ctz(m)] & sub);
        uint32_t d2 = d1;
        for (uint32_t m = d1 & ~S; m; m &= m - 1) d2 |= (adj[__builtin_ctz(m)] & sub);
        return d2;
    }
};

static double weight_of(uint32_t mask, const vector<double>& w) {
    double s = 0.0;
    for (uint32_t m = mask; m; m &= m - 1) s += w[__builtin_ctz(m)];
    return s;
}

static uint32_t end_prune_Q(const Digraph& D, uint32_t F, uint32_t Qmask, const vector<double>& w) {
    vector<int> fq;
    for (uint32_t m = F & Qmask; m; m &= m - 1) fq.push_back(__builtin_ctz(m));
    sort(fq.begin(), fq.end(), [&](int a, int b) { return w[a] > w[b]; });
    uint32_t all = (1u << D.n) - 1u;
    for (int q : fq) {
        uint32_t cand = F & ~(1u << q);
        if (D.dom2(cand, all) == all) F = cand;
    }
    return F;
}

static double best_subset_qk_w(const Digraph& D, uint32_t F, uint32_t Qmask, const vector<double>& w) {
    uint32_t Fg = end_prune_Q(D, F, Qmask, w);
    double best = weight_of(Fg & Qmask, w);
    vector<int> fq;
    for (uint32_t m = F & Qmask; m; m &= m - 1) fq.push_back(__builtin_ctz(m));
    if (fq.size() <= 8) {
        uint32_t all = (1u << D.n) - 1u;
        uint32_t base = F & ~Qmask;
        int k = fq.size();
        for (int mask = 0; mask < (1 << k); ++mask) {
            uint32_t cand = base;
            double cw = 0.0;
            for (int i = 0; i < k; ++i) if ((mask >> i) & 1) { cand |= (1u << fq[i]); cw += w[fq[i]]; }
            if (cw < best - 1e-12 && D.dom2(cand, all) == all) best = cw;
        }
    }
    return best;
}

static void enum_qks_sub(const Digraph& D, uint32_t sub, vector<uint32_t>& out, int cap = 50000) {
    out.clear();
    if (sub == 0) { out.push_back(0); return; }
    vector<int> verts;
    for (uint32_t m = sub; m; m &= m - 1) verts.push_back(__builtin_ctz(m));
    vector<uint32_t> a(D.n, 0), ra(D.n, 0), undir(D.n, 0), in2(D.n, 0);
    for (int v : verts) {
        a[v] = D.adj[v] & sub;
        ra[v] = D.radj[v] & sub;
        undir[v] = a[v] | ra[v];
    }
    for (int v : verts) {
        uint32_t s = ra[v] | (1u << v);
        for (uint32_t m = ra[v]; m; m &= m - 1) s |= ra[__builtin_ctz(m)];
        in2[v] = s;
    }
    auto dom2_s = [&](uint32_t mask) {
        uint32_t d1 = mask;
        for (uint32_t m = mask; m; m &= m - 1) d1 |= a[__builtin_ctz(m)];
        uint32_t d2 = d1;
        for (uint32_t m = d1 & ~mask; m; m &= m - 1) d2 |= a[__builtin_ctz(m)];
        return d2;
    };
    auto bt = [&](auto&& self, uint32_t cur, uint32_t avail) -> void {
        if ((int)out.size() >= cap) return;
        uint32_t uncov = sub & ~dom2_s(cur);
        if (uncov == 0) {
            out.push_back(cur);
            for (uint32_t m = avail; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                uint32_t hi = avail & ~((1u << (v + 1)) - 1u);
                self(self, cur | (1u << v), hi & ~undir[v]);
            }
            return;
        }
        int bv = -1, bc = 1e9;
        for (uint32_t m = uncov; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            int c = __builtin_popcount(in2[v] & avail);
            if (c == 0) return;
            if (c < bc) { bc = c; bv = v; if (c == 1) break; }
        }
        uint32_t cand = in2[bv] & avail;
        uint32_t rem = avail;
        for (uint32_t m = cand; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            rem &= ~(1u << u);
            self(self, cur | (1u << u), rem & ~undir[u]);
        }
    };
    bt(bt, 0, sub);
    sort(out.begin(), out.end());
    out.erase(unique(out.begin(), out.end()), out.end());
}

static pair<double, double> eval_a5_both(const Digraph& D, uint32_t Qmask, const vector<double>& w) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t U = all & ~Qmask;
    double best_greedy = 1e9;
    double best_opt_sub = 1e9;
    vector<uint32_t> qks_sub;
    for (uint32_t m = U; m; m &= m - 1) {
        int u = __builtin_ctz(m);
        uint32_t sub = all & ~((1u << u) | D.adj[u]);
        enum_qks_sub(D, sub, qks_sub);
        for (uint32_t qp : qks_sub) {
            uint32_t F_raw = qp | (((D.out_set(qp) >> u) & 1) ? 0u : (1u << u));
            uint32_t Fg = end_prune_Q(D, F_raw, Qmask, w);
            double wg = weight_of(Fg & Qmask, w);
            if (wg < best_greedy) best_greedy = wg;
            double ws = best_subset_qk_w(D, F_raw, Qmask, w);
            if (ws < best_opt_sub) best_opt_sub = ws;
        }
    }
    return {best_greedy, best_opt_sub};
}

int main() {
    mt19937 rng(987654);

    int missed_min_qks = 0;
    for (int n = 5; n <= 9; ++n) {
        for (int t = 0; t < 200; ++t) {
            Digraph D(n);
            bool dig = (t % 2 == 1);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    double r = uniform_real_distribution<double>(0, 1)(rng);
                    if (dig) {
                        if (r < 0.3) D.add_arc(u, v);
                        if (uniform_real_distribution<double>(0, 1)(rng) < 0.3) D.add_arc(v, u);
                    } else {
                        if (r < 0.28) D.add_arc(u, v);
                        else if (r < 0.56) D.add_arc(v, u);
                    }
                }
            for (int v = 0; v < n; ++v)
                if (D.radj[v] == 0) D.add_arc((v + 1) % n, v);
            D.rebuild_radj();
            if (!D.is_source_free()) continue;

            uint32_t all = (1u << n) - 1u;
            vector<uint32_t> all_qks;
            enum_qks_sub(D, all, all_qks);
            vector<uint32_t> lifted;
            vector<uint32_t> qsub;
            for (int u = 0; u < n; ++u) {
                uint32_t sub = all & ~((1u << u) | D.adj[u]);
                enum_qks_sub(D, sub, qsub);
                for (uint32_t qp : qsub) {
                    uint32_t F_raw = qp | (((D.out_set(qp) >> u) & 1) ? 0u : (1u << u));
                    lifted.push_back(F_raw);
                }
            }
            for (uint32_t F : all_qks) {
                bool is_min = true;
                for (uint32_t F2 : all_qks)
                    if (F2 != F && (F2 & F) == F2) { is_min = false; break; }
                if (!is_min) continue;
                bool covered = false;
                for (uint32_t L : lifted)
                    if ((F & L) == F) { covered = true; break; }
                if (!covered) {
                    missed_min_qks++;
                    if (missed_min_qks <= 3) {
                        cout << "MISSED MINIMAL QK! n=" << n << " F=" << F << " arcs=[";
                        bool first = true;
                        for (int u = 0; u < n; ++u)
                            for (int v = 0; v < n; ++v)
                                if ((D.adj[u] >> v) & 1) { if (!first) cout << ","; cout << "(" << u << "," << v << ")"; first = false; }
                        cout << "]\n";
                    }
                }
            }
        }
    }
    cout << "Test 1 (minimal QK not subset of any L_u(Q')): total missed = " << missed_min_qks << "\n" << flush;

    {
        double worst_g = 0.0, worst_s = 0.0;
        int qr[3] = {1, 2, 4};
        for (int trial = 0; trial < 200; ++trial) {
            Digraph D(14);
            for (int i = 0; i < 7; ++i) {
                for (int d : qr) D.add_arc(i, (i + d) % 7);
                D.add_arc(i, 7 + i);
            }
            bool dig = (trial % 2 == 1);
            for (int j = 0; j < 7; ++j)
                for (int i = 0; i < 7; ++i) {
                    if (!dig && i == j) continue;
                    if (uniform_real_distribution<double>(0, 1)(rng) < 0.25) D.add_arc(7 + j, i);
                }
            uint32_t Qm = ((1u << 7) - 1u) << 7;
            vector<double> w(14, 0.0);
            for (int i = 7; i < 14; ++i) w[i] = 1.0 / 7.0;
            auto [cg, cs] = eval_a5_both(D, Qm, w);
            worst_g = max(worst_g, cg);
            worst_s = max(worst_s, cs);
            for (int step = 0; step < 50; ++step) {
                Digraph D2 = D;
                vector<double> w2 = w;
                if (rng() % 2 == 0) {
                    int i = 7 + (rng() % 7), j = 7 + (rng() % 7);
                    if (i != j) { double d = uniform_real_distribution<double>(0, 0.3)(rng) * w2[i]; w2[i] -= d; w2[j] += d; }
                } else {
                    int j = rng() % 7, i = rng() % 7;
                    if (!dig && i == j) continue;
                    if ((D2.adj[7 + j] >> i) & 1) { D2.adj[7 + j] &= ~(1u << i); D2.radj[i] &= ~(1u << (7 + j)); }
                    else D2.add_arc(7 + j, i);
                }
                auto [ng, ns] = eval_a5_both(D2, Qm, w2);
                if (ng >= cg || uniform_real_distribution<double>(0, 1)(rng) < exp((ng - cg) / 0.015)) {
                    D = move(D2); w = move(w2); cg = ng; cs = ns;
                    if (cg > worst_g) worst_g = cg;
                    if (cs > worst_s) worst_s = cs;
                    if (cg > 0.500001) {
                        cout << "FOUND Paley7+back-arcs CE! greedy=" << cg << " opt_sub=" << cs << "\n";
                        cout << "  w=[";
                        for (int i = 7; i < 14; ++i) cout << (i > 7 ? "," : "") << setprecision(4) << w[i];
                        cout << "]\n  back_arcs=[";
                        bool first = true;
                        for (int j = 0; j < 7; ++j)
                            for (int i = 0; i < 7; ++i)
                                if ((D.adj[7 + j] >> i) & 1) { if (!first) cout << ","; cout << "(" << 7+j << "," << i << ")"; first = false; }
                        cout << "]\n" << flush;
                        return 0;
                    }
                }
            }
        }
        cout << "Test 2 (Paley_7^+ + back-arcs SA): worst_greedy=" << fixed << setprecision(6) << worst_g
             << " worst_opt_sub=" << worst_s << "\n" << flush;
    }

    return 0;
}
