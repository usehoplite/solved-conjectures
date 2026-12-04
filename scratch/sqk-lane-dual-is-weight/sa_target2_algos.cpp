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
    vector<uint32_t> adj;
    vector<uint32_t> radj;

    Digraph(int n_ = 0) : n(n_), adj(n_, 0), radj(n_, 0) {}

    void add_arc(int u, int v) {
        if (u == v) return;
        adj[u] |= (1u << v);
        radj[v] |= (1u << u);
    }

    void rebuild_radj() {
        radj.assign(n, 0);
        for (int u = 0; u < n; ++u) {
            uint32_t m = adj[u];
            while (m) {
                int v = __builtin_ctz(m);
                radj[v] |= (1u << u);
                m &= m - 1;
            }
        }
    }

    bool is_source_free() const {
        for (int v = 0; v < n; ++v)
            if (radj[v] == 0) return false;
        return true;
    }

    uint32_t out_set(uint32_t S) const {
        uint32_t res = 0;
        uint32_t m = S;
        while (m) {
            int u = __builtin_ctz(m);
            res |= adj[u];
            m &= m - 1;
        }
        return res;
    }

    uint32_t dom2(uint32_t S, uint32_t sub = ~0u) const {
        uint32_t d1 = S;
        uint32_t m = S;
        while (m) {
            int u = __builtin_ctz(m);
            d1 |= (adj[u] & sub);
            m &= m - 1;
        }
        uint32_t d2 = d1;
        m = d1 & ~S;
        while (m) {
            int u = __builtin_ctz(m);
            d2 |= (adj[u] & sub);
            m &= m - 1;
        }
        return d2;
    }

    bool is_indep(uint32_t S) const {
        uint32_t m = S;
        while (m) {
            int u = __builtin_ctz(m);
            if (adj[u] & S) return false;
            m &= m - 1;
        }
        return true;
    }

    bool is_qk(uint32_t F) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        return is_indep(F) && dom2(F, all) == all;
    }
};

static double weight_of(uint32_t mask, const vector<double>& w) {
    double s = 0.0;
    while (mask) {
        int u = __builtin_ctz(mask);
        s += w[u];
        mask &= mask - 1;
    }
    return s;
}

static uint32_t end_prune_Q(const Digraph& D, uint32_t F, uint32_t Qmask, const vector<double>& w) {
    vector<int> fq;
    uint32_t m = F & Qmask;
    while (m) {
        fq.push_back(__builtin_ctz(m));
        m &= m - 1;
    }
    sort(fq.begin(), fq.end(), [&](int a, int b) { return w[a] > w[b]; });
    uint32_t all = (1u << D.n) - 1u;
    for (int q : fq) {
        uint32_t cand = F & ~(1u << q);
        if (D.dom2(cand, all) == all) F = cand;
    }
    return F;
}

static uint32_t cl_lift(const Digraph& D, uint32_t S, uint32_t Qp) {
    uint32_t outQp = D.out_set(Qp);
    return Qp | (S & ~outQp);
}

static uint32_t max_is_1ball(const Digraph& D, uint32_t sub, uint32_t Qmask, const vector<double>& w) {
    uint32_t U = sub & ~Qmask;
    vector<int> verts;
    for (uint32_t m = U; m; m &= m - 1) verts.push_back(__builtin_ctz(m));
    if (verts.empty()) return 0;
    uint32_t bestS = 0;
    double bestW = -1.0;
    if (verts.size() <= 16) {
        vector<uint32_t> undir(D.n, 0);
        for (int u : verts) undir[u] = (D.adj[u] | D.radj[u]) & U;
        auto dfs = [&](auto&& self, int idx, uint32_t curS, uint32_t forbid, uint32_t covQ) -> void {
            double cw = weight_of(covQ, w);
            if (cw > bestW + 1e-12 || (fabs(cw - bestW) <= 1e-12 && __builtin_popcount(curS) < __builtin_popcount(bestS))) {
                bestW = cw;
                bestS = curS;
            }
            if (idx == (int)verts.size()) return;
            uint32_t remQ = covQ;
            for (int j = idx; j < (int)verts.size(); ++j) {
                int v = verts[j];
                if (!((forbid >> v) & 1)) remQ |= (D.adj[v] & Qmask & sub);
            }
            if (weight_of(remQ, w) < bestW - 1e-12) return;
            int v = verts[idx];
            if (!((forbid >> v) & 1)) {
                self(self, idx + 1, curS | (1u << v), forbid | undir[v] | (1u << v), covQ | (D.adj[v] & Qmask & sub));
            }
            self(self, idx + 1, curS, forbid, covQ);
        };
        dfs(dfs, 0, 0, 0, 0);
        if (bestS == 0) bestS = (1u << verts[0]);
        return bestS;
    } else {
        uint32_t avail = U, S = 0, covQ = 0;
        while (avail) {
            int best_u = -1;
            double best_gain = -1.0;
            for (uint32_t m = avail; m; m &= m - 1) {
                int u = __builtin_ctz(m);
                double g = weight_of((D.adj[u] & Qmask & sub) & ~covQ, w);
                if (g > best_gain) { best_gain = g; best_u = u; }
            }
            if (best_u < 0 || (S != 0 && best_gain <= 1e-12)) break;
            S |= (1u << best_u);
            covQ |= (D.adj[best_u] & Qmask & sub);
            avail &= ~((1u << best_u) | D.adj[best_u] | D.radj[best_u]);
        }
        return S;
    }
}

static pair<double, uint32_t> eval_peel_balance(const Digraph& D, uint32_t sub, uint32_t S, uint32_t Qmask, const vector<double>& w) {
    uint32_t rem = sub & ~(S | D.out_set(S));
    uint32_t q_peeled = 0;
    while (rem) {
        uint32_t Z = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.radj[v] & rem) == 0) Z |= (1u << v);
        }
        if (!Z) break;
        q_peeled |= (Z & Qmask);
        rem &= ~(Z | D.out_set(Z));
    }
    uint32_t q_sub = sub & Qmask;
    uint32_t q_rem = rem & Qmask;
    uint32_t q_avoid = q_sub & ~(q_peeled | q_rem);
    return {weight_of(q_avoid, w) - weight_of(q_peeled, w), rem};
}

static uint32_t run_cl_algo(const Digraph& D, uint32_t sub, uint32_t Qmask, const vector<double>& w, int mode) {
    if (sub == 0) return 0;
    uint32_t U = sub & ~Qmask;
    if (U == 0) return sub;

    uint32_t S = 0;
    if (mode == 0) {
        int best_u = -1;
        double best_sc = -1.0;
        int best_deg = -1;
        for (uint32_t m = U; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            double sc = weight_of(D.adj[u] & Qmask & sub, w);
            int dg = __builtin_popcount(D.adj[u] & sub);
            if (sc > best_sc + 1e-12 || (fabs(sc - best_sc) <= 1e-12 && dg > best_deg)) {
                best_sc = sc; best_deg = dg; best_u = u;
            }
        }
        S = (1u << best_u);
    } else if (mode == 1) {
        int best_u = -1;
        double best_sc = -1.0;
        int best_deg = -1;
        for (uint32_t m = U; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            uint32_t d2 = D.dom2(1u << u, sub);
            double sc = weight_of(d2 & Qmask & sub, w);
            int dg = __builtin_popcount(d2 & sub);
            if (sc > best_sc + 1e-12 || (fabs(sc - best_sc) <= 1e-12 && dg > best_deg)) {
                best_sc = sc; best_deg = dg; best_u = u;
            }
        }
        S = (1u << best_u);
    } else if (mode == 2) {
        S = max_is_1ball(D, sub, Qmask, w);
    } else if (mode == 3) {
        int best_u = -1;
        double best_sc = -1e9;
        for (uint32_t m = U; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            auto [bal, _] = eval_peel_balance(D, sub, 1u << u, Qmask, w);
            if (bal > best_sc + 1e-12) { best_sc = bal; best_u = u; }
        }
        S = (1u << best_u);
    } else if (mode == 4) {
        vector<int> verts;
        for (uint32_t m = U; m; m &= m - 1) verts.push_back(__builtin_ctz(m));
        double best_sc = -1e9;
        uint32_t bestS = (1u << verts[0]);
        if (verts.size() <= 14) {
            vector<uint32_t> undir(D.n, 0);
            for (int u : verts) undir[u] = (D.adj[u] | D.radj[u]) & U;
            auto dfs = [&](auto&& self, int idx, uint32_t curS, uint32_t forbid) -> void {
                if (curS) {
                    auto [bal, _] = eval_peel_balance(D, sub, curS, Qmask, w);
                    if (bal > best_sc + 1e-12) { best_sc = bal; bestS = curS; }
                }
                if (idx == (int)verts.size()) return;
                int v = verts[idx];
                if (!((forbid >> v) & 1)) self(self, idx + 1, curS | (1u << v), forbid | undir[v] | (1u << v));
                self(self, idx + 1, curS, forbid);
            };
            dfs(dfs, 0, 0, 0);
        }
        S = bestS;
    }

    uint32_t next_sub = sub & ~(S | (D.out_set(S) & sub));
    uint32_t Qp = run_cl_algo(D, next_sub, Qmask, w, mode);
    return cl_lift(D, S, Qp);
}

static uint32_t run_a4_local_search(const Digraph& D, uint32_t Qmask, const vector<double>& w) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t rem = all & ~(Qmask | D.out_set(Qmask));
    uint32_t Qp = run_cl_algo(D, rem, Qmask, w, 0);
    uint32_t F = cl_lift(D, Qmask, Qp);
    F = end_prune_Q(D, F, Qmask, w);

    bool improved = true;
    while (improved) {
        improved = false;
        double cur_w = weight_of(F & Qmask, w);
        uint32_t best_F = F;
        double best_w = cur_w;
        uint32_t cand = all & ~F;
        for (uint32_t m = cand; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            uint32_t base = (F & ~(D.adj[u] | D.radj[u])) | (1u << u);
            uint32_t rsub = all & ~(base | D.out_set(base));
            uint32_t rQp = run_cl_algo(D, rsub, Qmask, w, 0);
            uint32_t F2 = cl_lift(D, base, rQp);
            F2 = end_prune_Q(D, F2, Qmask, w);
            assert(D.is_qk(F2));
            double w2 = weight_of(F2 & Qmask, w);
            if (w2 < best_w - 1e-12) {
                best_w = w2;
                best_F = F2;
                improved = true;
            }
        }
        F = best_F;
    }
    return F;
}

static void enum_qks_sub(const Digraph& D, uint32_t sub, vector<uint32_t>& out) {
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

static double eval_algo(const Digraph& D, uint32_t Qmask, const vector<double>& w, int algo) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t F = 0;
    if (algo >= 0 && algo <= 4) {
        F = run_cl_algo(D, all, Qmask, w, algo);
        F = end_prune_Q(D, F, Qmask, w);
    } else if (algo == 5) {
        F = run_a4_local_search(D, Qmask, w);
    } else if (algo == 6) {
        double best = 1e9;
        for (int a = 0; a <= 5; ++a) {
            if (a == 4) continue;
            best = min(best, eval_algo(D, Qmask, w, a));
        }
        return best;
    } else if (algo == 7) {
        double best = 1e9;
        vector<uint32_t> qks_sub;
        uint32_t U = all & ~Qmask;
        for (uint32_t m = U; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            uint32_t sub = all & ~((1u << u) | D.adj[u]);
            enum_qks_sub(D, sub, qks_sub);
            for (uint32_t qp : qks_sub) {
                uint32_t F2 = end_prune_Q(D, cl_lift(D, 1u << u, qp), Qmask, w);
                best = min(best, weight_of(F2 & Qmask, w));
            }
        }
        return best;
    }
    assert(D.is_qk(F));
    return weight_of(F & Qmask, w);
}

static Digraph random_sf_digraph(int n, uint32_t Qmask, bool allow_digons, mt19937& rng) {
    Digraph D(n);
    uniform_real_distribution<double> uni(0.0, 1.0);
    double p = allow_digons ? 0.28 : 0.45;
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
                int u = cands[rng() % cands.size()];
                D.add_arc(u, v);
            }
        }
    }
    D.rebuild_radj();
    return D;
}

static void print_instance(const string& name, const Digraph& D, uint32_t Qmask, const vector<double>& w, double val) {
    cout << "COUNTEREXAMPLE [" << name << "] n=" << D.n << " |Q|=" << __builtin_popcount(Qmask)
         << " val=" << fixed << setprecision(6) << val << "\n";
    cout << "  Q = [";
    bool first = true;
    for (int v = 0; v < D.n; ++v) if ((Qmask >> v) & 1) {
        if (!first) cout << ",";
        cout << v;
        first = false;
    }
    cout << "]\n  w = [";
    for (int v = 0; v < D.n; ++v) {
        if (v) cout << ", ";
        cout << setprecision(4) << w[v];
    }
    cout << "]\n  arcs = [";
    first = true;
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if ((D.adj[u] >> v) & 1) {
                if (!first) cout << ",";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
        }
    }
    cout << "]\n" << flush;
}

int main() {
    mt19937 rng(20261204);
    const char* names[] = {"A1a(1-ball)", "A2(2-ball)", "A1b(IS-1ball)", "A3-peel(1v)", "A3-peel(IS)", "A4a(LS)", "Best(A1..A4)", "A5-pruned(opt1v)"};

    for (int algo = 0; algo <= 7; ++algo) {
        bool found = false;
        double worst_val = 0.0;
        for (int n = 5; n <= (algo == 7 ? 10 : 12) && !found; ++n) {
            int max_q = min(n - 2, 7);
            int trials = (algo == 7 ? 400 : 1200);
            for (int t = 0; t < trials && !found; ++t) {
                int qsz = 2 + (rng() % (max_q - 1));
                uint32_t Qmask = 0;
                for (int i = n - qsz; i < n; ++i) Qmask |= (1u << i);
                bool allow_digons = (t % 2 == 1);
                Digraph D = random_sf_digraph(n, Qmask, allow_digons, rng);
                if (!D.is_source_free()) continue;

                vector<double> w(n, 0.0);
                for (int i = n - qsz; i < n; ++i) w[i] = 1.0 / qsz;
                double cur = eval_algo(D, Qmask, w, algo);
                if (cur > worst_val) worst_val = cur;
                if (cur > 0.500001) {
                    print_instance(names[algo], D, Qmask, w, cur);
                    found = true;
                    break;
                }

                int steps = (algo == 7 ? 80 : 250);
                for (int s = 0; s < steps; ++s) {
                    Digraph D2 = D;
                    vector<double> w2 = w;
                    if (rng() % 2 == 0) {
                        int i = n - qsz + (rng() % qsz);
                        int j = n - qsz + (rng() % qsz);
                        if (i != j) {
                            double delta = (uniform_real_distribution<double>(0.0, 0.25)(rng)) * w2[i];
                            w2[i] -= delta;
                            w2[j] += delta;
                        }
                    } else {
                        int u = rng() % n, v = rng() % n;
                        if (u == v || (((Qmask >> u) & 1) && ((Qmask >> v) & 1))) continue;
                        if ((D2.adj[u] >> v) & 1) {
                            D2.adj[u] &= ~(1u << v);
                            D2.radj[v] &= ~(1u << u);
                        } else {
                            if (!allow_digons && ((D2.adj[v] >> u) & 1)) {
                                D2.adj[v] &= ~(1u << u);
                                D2.radj[u] &= ~(1u << v);
                            }
                            D2.add_arc(u, v);
                        }
                        if (!D2.is_source_free()) continue;
                    }
                    double nxt = eval_algo(D2, Qmask, w2, algo);
                    double temp = 0.03 * (1.0 - (double)s / steps) + 0.001;
                    if (nxt >= cur || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((nxt - cur) / temp)) {
                        D = move(D2);
                        w = move(w2);
                        cur = nxt;
                        if (cur > worst_val) worst_val = cur;
                        if (cur > 0.500001) {
                            print_instance(names[algo], D, Qmask, w, cur);
                            found = true;
                            break;
                        }
                    }
                }
            }
        }
        if (!found) {
            cout << "SURVIVED [" << names[algo] << "] worst_val=" << fixed << setprecision(6) << worst_val << "\n" << flush;
        }
    }
    return 0;
}
