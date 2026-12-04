#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t adj[20];
    uint32_t radj[20];
};

inline void rebuild_radj(Digraph &D) {
    for (int i = 0; i < D.n; ++i) D.radj[i] = 0;
    for (int i = 0; i < D.n; ++i) {
        uint32_t a = D.adj[i];
        while (a) {
            int j = __builtin_ctz(a);
            D.radj[j] |= (1u << i);
            a &= a - 1;
        }
    }
}

inline bool is_source_free(const Digraph &D) {
    for (int i = 0; i < D.n; ++i) if (D.radj[i] == 0) return false;
    return true;
}

inline uint32_t n1(const Digraph &D, uint32_t S) {
    uint32_t r = S, t = S;
    while (t) {
        int u = __builtin_ctz(t);
        r |= D.adj[u];
        t &= t - 1;
    }
    return r;
}

inline bool is_qk_in(const Digraph &D, uint32_t mask, uint32_t S) {
    if (!S || (S & ~mask)) return false;
    uint32_t r1 = S, t = S;
    while (t) {
        int u = __builtin_ctz(t);
        if (D.adj[u] & S) return false;
        r1 |= (D.adj[u] & mask);
        t &= t - 1;
    }
    uint32_t r2 = r1;
    t = r1;
    while (t) {
        int u = __builtin_ctz(t);
        r2 |= (D.adj[u] & mask);
        t &= t - 1;
    }
    return r2 == mask;
}

void enum_qks_in(const Digraph &D, uint32_t mask, vector<uint32_t> &out) {
    out.clear();
    int verts[20], k = 0;
    uint32_t t = mask;
    while (t) { verts[k++] = __builtin_ctz(t); t &= t - 1; }
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t r1) {
        if (idx == k) {
            if (!cur) return;
            uint32_t r2 = r1, tt = r1;
            while (tt) {
                int u = __builtin_ctz(tt);
                r2 |= (D.adj[u] & mask);
                tt &= tt - 1;
            }
            if (r2 == mask) out.push_back(cur);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, r1);
        if (((D.adj[v] | D.radj[v]) & cur) == 0) {
            dfs(idx + 1, cur | (1u << v), r1 | (1u << v) | (D.adj[v] & mask));
        }
    };
    dfs(0, 0, 0);
}

// For Z_k symmetric digraph with orbits 0..B-1 of size k, we only need to compute M-Comp
// for one representative per orbit and rotate!
void get_mcomp_zk(const Digraph &D, int B, int k, vector<uint32_t> &mc) {
    uint32_t full = (1u << D.n) - 1;
    mc.clear();
    vector<uint32_t> qms;
    auto rot = [&](uint32_t S, int sh) {
        uint32_t R = 0;
        for (int b = 0; b < B; ++b) {
            for (int i = 0; i < k; ++i) {
                if ((S >> (b * k + i)) & 1) R |= (1u << (b * k + ((i + sh) % k)));
            }
        }
        return R;
    };
    for (int b = 0; b < B; ++b) {
        int u = b * k;
        uint32_t Mu = full & ~((1u << u) | D.adj[u] | D.radj[u]);
        if (Mu == 0) {
            if (is_qk_in(D, full, 1u << u)) {
                for (int sh = 0; sh < k; ++sh) mc.push_back(rot(1u << u, sh));
            }
        } else {
            enum_qks_in(D, Mu, qms);
            for (uint32_t qm : qms) {
                uint32_t q = qm | (1u << u);
                if (is_qk_in(D, full, q)) {
                    for (int sh = 0; sh < k; ++sh) mc.push_back(rot(q, sh));
                }
            }
        }
    }
    sort(mc.begin(), mc.end());
    mc.erase(unique(mc.begin(), mc.end()), mc.end());
}

void get_dpruned(const Digraph &D, const vector<uint32_t> &mc, vector<uint32_t> &dp) {
    uint32_t full = (1u << D.n) - 1;
    vector<uint32_t> allp;
    for (uint32_t q : mc) {
        for (uint32_t sub = q; sub > 0; sub = (sub - 1) & q) {
            if (is_qk_in(D, full, sub)) allp.push_back(sub);
        }
    }
    sort(allp.begin(), allp.end());
    allp.erase(unique(allp.begin(), allp.end()), allp.end());
    dp.clear();
    for (uint32_t q : allp) {
        bool minimal = true;
        for (uint32_t p : allp) {
            if (p != q && (p & q) == p) { minimal = false; break; }
        }
        if (minimal) dp.push_back(q);
    }
}

// For Z_k symmetric digraph, an invariant optimal w on the orbits has weight w_b on each vertex of orbit b!
// Let's evaluate BOTH orbit-symmetric LP (super fast!) and exact general LP when promising!
double solve_min_max_general(int m, int n, const vector<vector<double>> &M) {
    if (m == 0) return 0.0;
    for (int j = 0; j < n; ++j) {
        bool any = false;
        for (int i = 0; i < m; ++i) if (M[i][j] > 1e-12) { any = true; break; }
        if (!any) return 0.0;
    }
    int cols = n + m + 1;
    vector<vector<double>> tab(m + 1, vector<double>(cols, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) tab[i][j] = M[i][j];
        tab[i][n + i] = 1.0;
        tab[i][cols - 1] = 1.0;
    }
    for (int j = 0; j < n; ++j) tab[m][j] = -1.0;
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) basis[i] = n + i;
    for (int iter = 0; iter < 600; ++iter) {
        int enter = -1;
        double best_c = -1e-11;
        for (int j = 0; j < n + m; ++j) {
            if (tab[m][j] < best_c) { best_c = tab[m][j]; enter = j; }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_r = 1e100;
        for (int i = 0; i < m; ++i) {
            if (tab[i][enter] > 1e-11) {
                double r = tab[i][cols - 1] / tab[i][enter];
                if (r < best_r - 1e-12 || (fabs(r - best_r) <= 1e-12 && basis[i] < basis[leave])) {
                    best_r = r; leave = i;
                }
            }
        }
        if (leave == -1) return 0.0;
        double piv = tab[leave][enter];
        for (int j = 0; j < cols; ++j) tab[leave][j] /= piv;
        for (int i = 0; i <= m; ++i) {
            if (i == leave) continue;
            double f = tab[i][enter];
            if (fabs(f) > 1e-14) {
                for (int j = 0; j < cols; ++j) tab[i][j] -= f * tab[leave][j];
            }
        }
        basis[leave] = enter;
    }
    double sy = tab[m][cols - 1];
    if (sy <= 1e-12) return 1.0;
    return 1.0 / sy;
}

// Fast orbit-symmetric WLQK LP: weight w_b / k on each vertex of orbit b (sum w_b = 1)
// Each Q in mc has orbit-coverage row c_b = |N^+[Q] cap orbit_b| / k.
double eval_wlqk_orbit(const Digraph &D, int B, int k, const vector<uint32_t> &mc) {
    if (mc.empty()) return 0.0;
    // Deduplicate rows (many Qs are rotations of each other with identical orbit counts!)
    vector<vector<int>> irows;
    for (uint32_t q : mc) {
        uint32_t cov = n1(D, q);
        vector<int> row(B);
        for (int b = 0; b < B; ++b) {
            uint32_t om = ((1u << k) - 1) << (b * k);
            row[b] = __builtin_popcount(cov & om);
        }
        irows.push_back(row);
    }
    sort(irows.begin(), irows.end());
    irows.erase(unique(irows.begin(), irows.end()), irows.end());
    vector<vector<double>> M(irows.size(), vector<double>(B));
    for (size_t i = 0; i < irows.size(); ++i)
        for (int b = 0; b < B; ++b) M[i][b] = (double)irows[i][b] / k;
    return solve_min_max_general((int)M.size(), B, M);
}

// For FSQK on an orbit IS Q0 = orbit b (when orbit b is an IS!):
// Uniform weight 1/k on orbit b gives min_{Q in dp} |Q cap orbit_b| / k!
double eval_fsqk_orbits(const Digraph &D, int B, int k, const vector<uint32_t> &dp, int &best_b) {
    if (dp.empty()) return 1.0;
    double best = 0.0;
    best_b = -1;
    for (int b = 0; b < B; ++b) {
        uint32_t om = ((1u << k) - 1) << (b * k);
        // Check if orbit b is an IS
        if ((D.adj[b * k] & om) != 0) continue;
        int min_hit = k;
        for (uint32_t q : dp) {
            int h = __builtin_popcount(q & om);
            if (h < min_hit) min_hit = h;
            if (min_hit == 0) break;
        }
        double val = (double)min_hit / k;
        if (val > best) { best = val; best_b = b; }
    }
    return best;
}

// Z_k symmetric parametrization:
// intra[b] in {0=empty, 1=C_k (i->i+1), 2=digon C_k (or complete)}
// inter[b1][b2][sh] in {0=none, 1=b1->b2, 2=b2->b1, 3=digon} for b1 < b2, sh in 0..k-1
struct ZkParams {
    int B, k;
    int intra[6];
    int inter[6][6][5];
};

void build_from_zk(const ZkParams &P, Digraph &D) {
    D.n = P.B * P.k;
    for (int i = 0; i < D.n; ++i) D.adj[i] = 0;
    for (int b = 0; b < P.B; ++b) {
        if (P.intra[b] == 1) {
            // tournament (for k=3: C_3; for k=5: regular)
            for (int i = 0; i < P.k; ++i)
                for (int d = 1; d <= P.k / 2; ++d)
                    D.adj[b * P.k + i] |= (1u << (b * P.k + ((i + d) % P.k)));
        } else if (P.intra[b] == 2) {
            for (int i = 0; i < P.k; ++i)
                for (int j = 0; j < P.k; ++j)
                    if (i != j) D.adj[b * P.k + i] |= (1u << (b * P.k + j));
        }
    }
    for (int b1 = 0; b1 < P.B; ++b1) {
        for (int b2 = b1 + 1; b2 < P.B; ++b2) {
            for (int sh = 0; sh < P.k; ++sh) {
                int st = P.inter[b1][b2][sh];
                if (st == 0) continue;
                for (int i = 0; i < P.k; ++i) {
                    int u = b1 * P.k + i;
                    int v = b2 * P.k + ((i + sh) % P.k);
                    if (st == 1 || st == 3) D.adj[u] |= (1u << v);
                    if (st == 2 || st == 3) D.adj[v] |= (1u << u);
                }
            }
        }
    }
    rebuild_radj(D);
}

void print_graph(const Digraph &D) {
    cout << "n=" << D.n << " adj=[";
    for (int i = 0; i < D.n; ++i) {
        if (i) cout << ", ";
        cout << D.adj[i];
    }
    cout << "]" << endl;
}

int main() {
    mt19937 rng(20261204);
    // Search Z_3 (B=3,4,5 -> n=9,12,15) and Z_5 (B=3 -> n=15) for BOTH FSQK > 1/2 and WLQK < 1/2!
    vector<pair<int,int>> configs = {{3, 3}, {4, 3}, {5, 3}, {3, 5}};
    for (int digon = 0; digon <= 1; ++digon) {
        for (auto [B, k] : configs) {
            int n = B * k;
            double best_fsqk = 0.0;
            Digraph bestD_f; bestD_f.n = n;
            int best_b_f = -1;

            double best_wlqk = 1.0;
            Digraph bestD_w; bestD_w.n = n;

            int restarts = (n <= 12 ? 60 : 25);
            int steps = (n <= 12 ? 1200 : 400);
            int evals_f = 0, evals_w = 0;

            // --- FSQK SA ---
            for (int r = 0; r < restarts; ++r) {
                ZkParams P; P.B = B; P.k = k;
                for (int b = 0; b < B; ++b) P.intra[b] = (b == 0 ? 0 : (rng() % (digon ? 3 : 2)));
                for (int b1 = 0; b1 < B; ++b1)
                    for (int b2 = b1 + 1; b2 < B; ++b2)
                        for (int sh = 0; sh < k; ++sh)
                            P.inter[b1][b2][sh] = rng() % (digon ? 4 : 3);
                Digraph D; build_from_zk(P, D);
                if (!is_source_free(D)) {
                    // ensure source-free by adding cycle across orbits
                    for (int b = 0; b < B; ++b) {
                        int nb = (b + 1) % B;
                        if (b < nb) P.inter[b][nb][0] = 1;
                        else P.inter[nb][b][0] = 2;
                    }
                    build_from_zk(P, D);
                }
                vector<uint32_t> mc, dp;
                get_mcomp_zk(D, B, k, mc);
                get_dpruned(D, mc, dp);
                int bb = -1;
                double cv = eval_fsqk_orbits(D, B, k, dp, bb);
                // Also compute average min_hit-like smooth score:
                auto smooth = [&](double v, const vector<uint32_t> &d) {
                    if (d.empty()) return 2.0;
                    // check fraction of dp that hit orbit 0
                    uint32_t om0 = (1u << k) - 1;
                    int hit0 = 0;
                    double sumh = 0;
                    for (uint32_t q : d) {
                        int h = __builtin_popcount(q & om0);
                        if (h > 0) ++hit0;
                        sumh += (double)h / k;
                    }
                    return v + 0.15 * ((double)hit0 / d.size()) + 0.10 * (sumh / d.size()) + 0.05 / (1.0 + d.size());
                };
                double csc = smooth(cv, dp);
                if (cv > best_fsqk) { best_fsqk = cv; bestD_f = D; best_b_f = bb; }
                if (best_fsqk > 0.5001) break;

                for (int st = 0; st < steps; ++st) {
                    ZkParams Q = P;
                    if (rng() % 5 == 0) {
                        int b = 1 + (rng() % (B - 1));
                        Q.intra[b] = rng() % (digon ? 3 : 2);
                    } else {
                        int b1 = rng() % B, b2 = rng() % B;
                        if (b1 == b2) continue;
                        if (b1 > b2) swap(b1, b2);
                        int sh = rng() % k;
                        Q.inter[b1][b2][sh] = rng() % (digon ? 4 : 3);
                    }
                    Digraph Dn; build_from_zk(Q, Dn);
                    if (!is_source_free(Dn)) continue;
                    ++evals_f;
                    get_mcomp_zk(Dn, B, k, mc);
                    get_dpruned(Dn, mc, dp);
                    int nbb = -1;
                    double nv = eval_fsqk_orbits(Dn, B, k, dp, nbb);
                    double nsc = smooth(nv, dp);
                    double T = 0.06 * pow(0.02, (double)st / steps);
                    if (nsc >= csc || uniform_real_distribution<double>(0, 1)(rng) < exp((nsc - csc) / T)) {
                        P = Q; D = Dn; cv = nv; csc = nsc;
                        if (nv > best_fsqk) {
                            best_fsqk = nv; bestD_f = Dn; best_b_f = nbb;
                            if (nv > 0.5001) goto done_f;
                        }
                    }
                }
            }
            done_f:
            cout << "[FSQK] " << (digon ? "digon" : "ori  ") << " Z_" << k << "x" << B << " (n=" << n << ")"
                 << " evals=" << evals_f << " max_FSQK=" << fixed << setprecision(6) << best_fsqk
                 << " orbit=" << best_b_f << endl;
            if (best_fsqk > 0.5001) {
                cout << "  !!! COUNTEREXAMPLE FOUND FOR D-PRUNED M-COMPLETION FULL FSQK !!!" << endl;
                print_graph(bestD_f);
            }

            // --- WLQK SA ---
            for (int r = 0; r < restarts; ++r) {
                ZkParams P; P.B = B; P.k = k;
                for (int b = 0; b < B; ++b) P.intra[b] = rng() % (digon ? 3 : 2);
                for (int b1 = 0; b1 < B; ++b1)
                    for (int b2 = b1 + 1; b2 < B; ++b2)
                        for (int sh = 0; sh < k; ++sh)
                            P.inter[b1][b2][sh] = rng() % (digon ? 4 : 3);
                Digraph D; build_from_zk(P, D);
                vector<uint32_t> mc;
                get_mcomp_zk(D, B, k, mc);
                double cv = eval_wlqk_orbit(D, B, k, mc);
                auto scw = [&](double v, int msz) { return v - 0.04 / (1.0 + msz); };
                double csc = scw(cv, (int)mc.size());
                if (cv < best_wlqk) { best_wlqk = cv; bestD_w = D; }
                if (best_wlqk < 0.4999) break;

                for (int st = 0; st < steps; ++st) {
                    ZkParams Q = P;
                    if (rng() % 5 == 0) {
                        int b = rng() % B;
                        Q.intra[b] = rng() % (digon ? 3 : 2);
                    } else {
                        int b1 = rng() % B, b2 = rng() % B;
                        if (b1 == b2) continue;
                        if (b1 > b2) swap(b1, b2);
                        int sh = rng() % k;
                        Q.inter[b1][b2][sh] = rng() % (digon ? 4 : 3);
                    }
                    Digraph Dn; build_from_zk(Q, Dn);
                    ++evals_w;
                    get_mcomp_zk(Dn, B, k, mc);
                    double nv = eval_wlqk_orbit(Dn, B, k, mc);
                    double nsc = scw(nv, (int)mc.size());
                    double T = 0.06 * pow(0.02, (double)st / steps);
                    if (nsc <= csc || uniform_real_distribution<double>(0, 1)(rng) < exp((csc - nsc) / T)) {
                        P = Q; D = Dn; cv = nv; csc = nsc;
                        if (nv < best_wlqk) {
                            best_wlqk = nv; bestD_w = Dn;
                            if (nv < 0.4999) goto done_w;
                        }
                    }
                }
            }
            done_w:
            cout << "[WLQK] " << (digon ? "digon" : "ori  ") << " Z_" << k << "x" << B << " (n=" << n << ")"
                 << " evals=" << evals_w << " min_WLQK=" << fixed << setprecision(6) << best_wlqk << endl;
            if (best_wlqk < 0.4999) {
                cout << "  !!! COUNTEREXAMPLE FOUND FOR M-COMPLETION PLAIN WLQK !!!" << endl;
                print_graph(bestD_w);
            }
        }
    }
    return 0;
}
