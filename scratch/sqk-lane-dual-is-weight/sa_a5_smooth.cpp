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
    bool is_oriented() const {
        for (int u = 0; u < n; ++u) if (adj[u] & radj[u]) return false;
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

static void enum_qks_sub(const Digraph& D, uint32_t sub, vector<uint32_t>& out, int cap = 30000) {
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

// Smooth evaluation: NO early exit! Also compute val_LP over the family of pruned L_u(Q')!
// Even better: collect the family F_A5(D, Q) of ALL minimal subsets of L_u(Q') for u in V\Q,
// and compute its exact minimax value val(F_A5(D, Q); Q) via MWU!!
// That optimizes BOTH D AND w simultaneously!!
static double eval_a5_family_mwu(const Digraph& D, uint32_t Qmask, vector<double>& best_w, bool opt_sub = false) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t U = all & ~Qmask;
    vector<uint32_t> fam;
    vector<uint32_t> qks_sub;
    for (uint32_t m = U; m; m &= m - 1) {
        int u = __builtin_ctz(m);
        uint32_t sub = all & ~((1u << u) | D.adj[u]);
        enum_qks_sub(D, sub, qks_sub);
        for (uint32_t qp : qks_sub) {
            uint32_t F_raw = qp | (((D.out_set(qp) >> u) & 1) ? 0u : (1u << u));
            // Collect ALL inclusion-minimal Q-subsets of F_raw that still 2-dominate D!
            uint32_t base = F_raw & ~Qmask;
            vector<int> fq;
            for (uint32_t m2 = F_raw & Qmask; m2; m2 &= m2 - 1) fq.push_back(__builtin_ctz(m2));
            if (fq.empty()) {
                return 0.0;
            }
            if (opt_sub && fq.size() <= 7) {
                int k = fq.size();
                for (int mask = 0; mask < (1 << k); ++mask) {
                    uint32_t cand = base;
                    for (int i = 0; i < k; ++i) if ((mask >> i) & 1) cand |= (1u << fq[i]);
                    if (D.dom2(cand, all) == all) {
                        if ((cand & Qmask) == 0) return 0.0;
                        fam.push_back(cand & Qmask);
                    }
                }
            } else {
                // Single arbitrary prune (just check if any q is prunable in order)
                uint32_t F = F_raw;
                for (int q : fq) {
                    uint32_t cand = F & ~(1u << q);
                    if (D.dom2(cand, all) == all) F = cand;
                }
                if ((F & Qmask) == 0) return 0.0;
                fam.push_back(F & Qmask);
            }
        }
    }
    sort(fam.begin(), fam.end());
    fam.erase(unique(fam.begin(), fam.end()), fam.end());
    // Prune supersets
    vector<uint32_t> minimal;
    sort(fam.begin(), fam.end(), [](uint32_t a, uint32_t b) { return __builtin_popcount(a) < __builtin_popcount(b); });
    for (uint32_t p : fam) {
        bool dom = false;
        for (uint32_t mp : minimal) if ((mp & p) == mp) { dom = true; break; }
        if (!dom) minimal.push_back(p);
    }

    vector<int> qv;
    for (uint32_t m = Qmask; m; m &= m - 1) qv.push_back(__builtin_ctz(m));
    int k = qv.size();
    vector<double> w(k, 1.0 / k);
    double best_dual = 0.0;
    double eta = 0.3;
    for (int it = 0; it < 200; ++it) {
        double min_w = 1e9;
        uint32_t best_p = minimal[0];
        for (uint32_t p : minimal) {
            double s = 0.0;
            for (int i = 0; i < k; ++i) if ((p >> qv[i]) & 1) s += w[i];
            if (s < min_w) { min_w = s; best_p = p; }
        }
        if (min_w > best_dual) {
            best_dual = min_w;
            best_w.assign(D.n, 0.0);
            for (int i = 0; i < k; ++i) best_w[qv[i]] = w[i];
        }
        double sum_w = 0.0;
        for (int i = 0; i < k; ++i) {
            if ((best_p >> qv[i]) & 1) w[i] *= exp(eta);
            sum_w += w[i];
        }
        for (int i = 0; i < k; ++i) w[i] /= sum_w;
        if (it == 80) eta = 0.12;
        if (it == 140) eta = 0.04;
    }
    return best_dual;
}

int main() {
    mt19937 rng(314159);
    double global_best = 0.0;
    for (int n = 6; n <= 11; ++n) {
        double best_n = 0.0;
        Digraph best_D;
        uint32_t best_Q = 0;
        vector<double> best_w;
        int trials = (n <= 9 ? 250 : 120);
        for (int t = 0; t < trials; ++t) {
            int qsz = 3 + (rng() % min(4, n - 3));
            uint32_t Qm = 0;
            for (int i = n - qsz; i < n; ++i) Qm |= (1u << i);
            bool dig = (t % 2 == 1);
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (((Qm >> u) & 1) && ((Qm >> v) & 1)) continue;
                    double r = uniform_real_distribution<double>(0, 1)(rng);
                    if (dig) {
                        if (r < 0.30) D.add_arc(u, v);
                        if (uniform_real_distribution<double>(0, 1)(rng) < 0.30) D.add_arc(v, u);
                    } else {
                        if (r < 0.25) D.add_arc(u, v);
                        else if (r < 0.50) D.add_arc(v, u);
                    }
                }
            for (int v = 0; v < n; ++v) if (D.radj[v] == 0) {
                int u = rng() % (n - qsz);
                if (u == v) u = (u + 1) % (n - qsz);
                D.add_arc(u, v);
            }
            D.rebuild_radj();
            if (!D.is_source_free()) continue;

            vector<double> cur_w;
            double cur = eval_a5_family_mwu(D, Qm, cur_w, true);
            for (int s = 0; s < 80; ++s) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v || (((Qm >> u) & 1) && ((Qm >> v) & 1))) continue;
                if ((D2.adj[u] >> v) & 1) { D2.adj[u] &= ~(1u << v); D2.radj[v] &= ~(1u << u); }
                else {
                    if (!dig && ((D2.adj[v] >> u) & 1)) { D2.adj[v] &= ~(1u << u); D2.radj[u] &= ~(1u << v); }
                    D2.add_arc(u, v);
                }
                if (!D2.is_source_free()) continue;
                vector<double> nxt_w;
                double nxt = eval_a5_family_mwu(D2, Qm, nxt_w, true);
                if (nxt >= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt - cur) / 0.015)) {
                    D = move(D2); cur = nxt; cur_w = move(nxt_w);
                    if (cur > best_n) { best_n = cur; best_D = D; best_Q = Qm; best_w = cur_w; }
                }
            }
            if (cur > best_n) { best_n = cur; best_D = D; best_Q = Qm; best_w = cur_w; }
        }
        global_best = max(global_best, best_n);
        cout << "n=" << n << " best_A5_opt_sub_val=" << fixed << setprecision(6) << best_n
             << " oriented=" << best_D.is_oriented() << " |Q|=" << __builtin_popcount(best_Q) << "\n";
        if (best_n > 0.500001) {
            cout << "  REFUTED A5-pruned(opt1v)! Q=[";
            bool f = true;
            for (int v = 0; v < best_D.n; ++v) if ((best_Q >> v) & 1) { if (!f) cout << ","; cout << v; f = false; }
            cout << "] w=[";
            for (int v = 0; v < best_D.n; ++v) { if (v) cout << ","; cout << setprecision(4) << best_w[v]; }
            cout << "]\n  arcs=[";
            f = true;
            for (int u = 0; u < best_D.n; ++u)
                for (int v = 0; v < best_D.n; ++v)
                    if ((best_D.adj[u] >> v) & 1) { if (!f) cout << ","; cout << "(" << u << "," << v << ")"; f = false; }
            cout << "]\n" << flush;
            break;
        }
    }
    cout << "GLOBAL BEST A5-pruned(opt-sub) = " << fixed << setprecision(6) << global_best << "\n";
    return 0;
}
