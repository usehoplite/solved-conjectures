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
        for (int u = 0; u < n; ++u)
            if (adj[u] & radj[u]) return false;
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
    bool is_indep(uint32_t S) const {
        for (uint32_t m = S; m; m &= m - 1)
            if (adj[__builtin_ctz(m)] & S) return false;
        return true;
    }
    bool is_qk(uint32_t F) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        return is_indep(F) && dom2(F, all) == all;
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

static uint32_t cl_lift(const Digraph& D, uint32_t S, uint32_t Qp) {
    return Qp | (S & ~D.out_set(Qp));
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

static double eval_a5_pruned_1v(const Digraph& D, uint32_t Qmask, const vector<double>& w) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t U = all & ~Qmask;
    double best = 1e9;
    vector<uint32_t> qks_sub;
    for (uint32_t m = U; m; m &= m - 1) {
        int u = __builtin_ctz(m);
        uint32_t sub = all & ~((1u << u) | D.adj[u]);
        enum_qks_sub(D, sub, qks_sub);
        for (uint32_t qp : qks_sub) {
            uint32_t F2 = end_prune_Q(D, cl_lift(D, 1u << u, qp), Qmask, w);
            best = min(best, weight_of(F2 & Qmask, w));
            if (best <= 0.5 - 1e-9) return best;
        }
    }
    return best;
}

static double eval_a5_unpruned_1v(const Digraph& D, uint32_t Qmask, const vector<double>& w) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t U = all & ~Qmask;
    double best = 1e9;
    vector<uint32_t> qks_sub;
    for (uint32_t m = U; m; m &= m - 1) {
        int u = __builtin_ctz(m);
        uint32_t sub = all & ~((1u << u) | D.adj[u]);
        enum_qks_sub(D, sub, qks_sub);
        for (uint32_t qp : qks_sub) {
            uint32_t F2 = cl_lift(D, 1u << u, qp);
            best = min(best, weight_of(F2 & Qmask, w));
        }
    }
    return best;
}

static double eval_a4c_exact_ls(const Digraph& D, uint32_t Qmask, const vector<double>& w) {
    uint32_t all = (1u << D.n) - 1u;
    vector<uint32_t> qks_sub;
    uint32_t rem = all & ~(Qmask | D.out_set(Qmask));
    enum_qks_sub(D, rem, qks_sub);
    uint32_t F = 0;
    double cur_w = 1e9;
    for (uint32_t qp : qks_sub) {
        uint32_t cand = end_prune_Q(D, cl_lift(D, Qmask, qp), Qmask, w);
        double cw = weight_of(cand & Qmask, w);
        if (cw < cur_w) { cur_w = cw; F = cand; }
    }
    bool improved = true;
    while (improved) {
        improved = false;
        uint32_t best_F = F;
        double best_w = cur_w;
        uint32_t cand = all & ~F;
        for (uint32_t m = cand; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            uint32_t base = (F & ~(D.adj[u] | D.radj[u])) | (1u << u);
            uint32_t rsub = all & ~(base | D.out_set(base));
            enum_qks_sub(D, rsub, qks_sub);
            for (uint32_t qp : qks_sub) {
                uint32_t F2 = end_prune_Q(D, cl_lift(D, base, qp), Qmask, w);
                double w2 = weight_of(F2 & Qmask, w);
                if (w2 < best_w - 1e-12) {
                    best_w = w2;
                    best_F = F2;
                    improved = true;
                }
            }
        }
        F = best_F;
        cur_w = best_w;
    }
    return cur_w;
}

static Digraph random_sf(int n, uint32_t Qmask, bool allow_digons, mt19937& rng) {
    Digraph D(n);
    uniform_real_distribution<double> uni(0.0, 1.0);
    double p = allow_digons ? 0.30 : 0.50;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (((Qmask >> u) & 1) && ((Qmask >> v) & 1)) continue;
            if (allow_digons) {
                if (uni(rng) < p) D.add_arc(u, v);
                if (uni(rng) < p) D.add_arc(v, u);
            } else {
                double r = uni(rng);
                if (r < p * 0.5) D.add_arc(u, v);
                else if (r < p) D.add_arc(v, u);
            }
        }
    }
    for (int v = 0; v < n; ++v) {
        if (D.radj[v] == 0) {
            vector<int> cands;
            for (int u = 0; u < n; ++u) {
                if (u == v) continue;
                if (((Qmask >> u) & 1) && ((Qmask >> v) & 1)) continue;
                if (!allow_digons && ((D.adj[v] >> u) & 1)) continue;
                cands.push_back(u);
            }
            if (cands.empty()) {
                for (int u = 0; u < n; ++u) {
                    if (u == v) continue;
                    if (((Qmask >> u) & 1) && ((Qmask >> v) & 1)) continue;
                    D.adj[v] &= ~(1u << u);
                    D.add_arc(u, v);
                    break;
                }
            } else {
                D.add_arc(cands[rng() % cands.size()], v);
            }
        }
    }
    D.rebuild_radj();
    return D;
}

static void print_ce(const string& tag, const Digraph& D, uint32_t Qmask, const vector<double>& w, double val) {
    cout << "CE [" << tag << "] n=" << D.n << " |Q|=" << __builtin_popcount(Qmask)
         << " oriented=" << D.is_oriented() << " val=" << fixed << setprecision(6) << val << "\n";
    cout << "  Q=[";
    bool f = true;
    for (int v = 0; v < D.n; ++v) if ((Qmask >> v) & 1) { if (!f) cout << ","; cout << v; f = false; }
    cout << "] w=[";
    for (int v = 0; v < D.n; ++v) { if (v) cout << ","; cout << setprecision(4) << w[v]; }
    cout << "]\n  arcs=[";
    f = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if ((D.adj[u] >> v) & 1) { if (!f) cout << ","; cout << "(" << u << "," << v << ")"; f = false; }
    cout << "]\n" << flush;
}

int main() {
    mt19937 rng(424242);

    // 1. Check Paley_7^+ for A5-unpruned vs A5-pruned vs A4c-LS
    {
        Digraph P(14);
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < 7; ++i) {
            for (int d : qr) P.add_arc(i, (i + d) % 7);
            P.add_arc(i, 7 + i);
        }
        uint32_t Qm = 0;
        vector<double> w(14, 0.0);
        for (int i = 7; i < 14; ++i) { Qm |= (1u << i); w[i] = 1.0 / 7.0; }
        cout << "Paley_7^+: A5-unpruned=" << eval_a5_unpruned_1v(P, Qm, w)
             << " A5-pruned=" << eval_a5_pruned_1v(P, Qm, w)
             << " A4c-LS=" << eval_a4c_exact_ls(P, Qm, w) << "\n" << flush;
    }

    // 2. Attack A4c-exact-LS on oriented n=6..10
    {
        bool found = false;
        double worst = 0.0;
        for (int n = 6; n <= 10 && !found; ++n) {
            for (int t = 0; t < 400 && !found; ++t) {
                int qsz = 3 + (rng() % min(4, n - 3));
                uint32_t Qm = 0;
                for (int i = n - qsz; i < n; ++i) Qm |= (1u << i);
                Digraph D = random_sf(n, Qm, false, rng);
                if (!D.is_source_free()) continue;
                vector<double> w(n, 0.0);
                for (int i = n - qsz; i < n; ++i) w[i] = 1.0 / qsz;
                double cur = eval_a4c_exact_ls(D, Qm, w);
                worst = max(worst, cur);
                if (cur > 0.500001) { print_ce("A4c-exact-LS(unif)", D, Qm, w, cur); found = true; break; }
                for (int s = 0; s < 100 && !found; ++s) {
                    Digraph D2 = D;
                    vector<double> w2 = w;
                    if (rng() % 2 == 0) {
                        int i = n - qsz + (rng() % qsz), j = n - qsz + (rng() % qsz);
                        if (i != j) { double d = uniform_real_distribution<double>(0, 0.3)(rng) * w2[i]; w2[i] -= d; w2[j] += d; }
                    } else {
                        int u = rng() % n, v = rng() % n;
                        if (u == v || (((Qm >> u) & 1) && ((Qm >> v) & 1))) continue;
                        if ((D2.adj[u] >> v) & 1) { D2.adj[u] &= ~(1u << v); D2.radj[v] &= ~(1u << u); }
                        else {
                            if ((D2.adj[v] >> u) & 1) { D2.adj[v] &= ~(1u << u); D2.radj[u] &= ~(1u << v); }
                            D2.add_arc(u, v);
                        }
                        if (!D2.is_source_free()) continue;
                    }
                    double nxt = eval_a4c_exact_ls(D2, Qm, w2);
                    if (nxt >= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt - cur) / 0.015)) {
                        D = move(D2); w = move(w2); cur = nxt;
                        worst = max(worst, cur);
                        if (cur > 0.500001) { print_ce("A4c-exact-LS", D, Qm, w, cur); found = true; break; }
                    }
                }
            }
        }
        if (!found) cout << "SURVIVED [A4c-exact-LS] worst=" << worst << "\n" << flush;
    }

    // 3. Deep attack on A5-pruned(opt1v) across n=6..12 (oriented & digons)
    {
        bool found = false;
        double worst = 0.0;
        long long evals = 0;
        for (int n = 6; n <= 12 && !found; ++n) {
            int trials = (n <= 10 ? 800 : 300);
            int steps = (n <= 10 ? 120 : 60);
            for (int t = 0; t < trials && !found; ++t) {
                int qsz = 3 + (rng() % min(5, n - 3));
                uint32_t Qm = 0;
                for (int i = n - qsz; i < n; ++i) Qm |= (1u << i);
                bool dig = (t % 2 == 1);
                Digraph D = random_sf(n, Qm, dig, rng);
                if (!D.is_source_free()) continue;
                vector<double> w(n, 0.0);
                for (int i = n - qsz; i < n; ++i) w[i] = 1.0 / qsz;
                double cur = eval_a5_pruned_1v(D, Qm, w);
                evals++;
                worst = max(worst, cur);
                if (cur > 0.500001) { print_ce("A5-pruned(opt1v)", D, Qm, w, cur); found = true; break; }
                for (int s = 0; s < steps && !found; ++s) {
                    Digraph D2 = D;
                    vector<double> w2 = w;
                    if (rng() % 2 == 0) {
                        int i = n - qsz + (rng() % qsz), j = n - qsz + (rng() % qsz);
                        if (i != j) { double d = uniform_real_distribution<double>(0, 0.3)(rng) * w2[i]; w2[i] -= d; w2[j] += d; }
                    } else {
                        int u = rng() % n, v = rng() % n;
                        if (u == v || (((Qm >> u) & 1) && ((Qm >> v) & 1))) continue;
                        if ((D2.adj[u] >> v) & 1) { D2.adj[u] &= ~(1u << v); D2.radj[v] &= ~(1u << u); }
                        else {
                            if (!dig && ((D2.adj[v] >> u) & 1)) { D2.adj[v] &= ~(1u << u); D2.radj[u] &= ~(1u << v); }
                            D2.add_arc(u, v);
                        }
                        if (!D2.is_source_free()) continue;
                    }
                    double nxt = eval_a5_pruned_1v(D2, Qm, w2);
                    evals++;
                    if (nxt >= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt - cur) / 0.015)) {
                        D = move(D2); w = move(w2); cur = nxt;
                        worst = max(worst, cur);
                        if (cur > 0.500001) { print_ce("A5-pruned(opt1v)", D, Qm, w, cur); found = true; break; }
                    }
                }
            }
        }
        if (!found) cout << "SURVIVED [A5-pruned(opt1v)] evals=" << evals << " worst=" << fixed << setprecision(6) << worst << "\n" << flush;
    }

    return 0;
}
