#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in, out2;
    uint32_t all;

    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0), out2(n_, 0), all((1u << n_) - 1) {}

    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }

    void build_out2() {
        for (int v = 0; v < n; v++) {
            uint32_t c = (1u << v) | out[v];
            for (uint32_t m = out[v]; m; m &= m - 1) c |= out[__builtin_ctz(m)];
            out2[v] = c;
        }
    }
};

vector<uint32_t> enum_qks_induced(const Digraph& D, uint32_t sub, int limit = 100000) {
    vector<int> verts;
    for (uint32_t m = sub; m; m &= m - 1) verts.push_back(__builtin_ctz(m));
    int k = verts.size();
    if (k == 0) return {0u};

    vector<uint32_t> adj(k, 0), sub_out2(k, 0);
    for (int i = 0; i < k; i++) {
        int u = verts[i];
        uint32_t o = D.out[u] & sub;
        uint32_t o2 = (1u << u) | o;
        for (uint32_t m = o; m; m &= m - 1) o2 |= (D.out[__builtin_ctz(m)] & sub);
        sub_out2[i] = o2;
        uint32_t nb = (D.out[u] | D.in[u]) & sub;
        for (int j = 0; j < k; j++) if (nb & (1u << verts[j])) adj[i] |= (1u << j);
    }
    vector<uint32_t> suf(k + 1, 0);
    for (int i = k - 1; i >= 0; i--) suf[i] = suf[i + 1] | sub_out2[i];

    vector<uint32_t> res;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t cov, uint32_t forb) {
        if ((int)res.size() >= limit) return;
        if ((cov | suf[idx]) != sub) return;
        if (idx == k) {
            if (cov == sub) res.push_back(cur);
            return;
        }
        if (!(forb & (1u << idx))) {
            dfs(idx + 1, cur | (1u << verts[idx]), cov | sub_out2[idx], forb | adj[idx]);
        }
        dfs(idx + 1, cur, cov, forb);
    };
    dfs(0, 0, 0, 0);
    return res;
}

vector<uint32_t> compute_F1M(const Digraph& D) {
    set<uint32_t> f1m;
    for (int v = 0; v < D.n; v++) {
        uint32_t M = D.all & ~((1u << v) | D.out[v] | D.in[v]);
        auto qvs = enum_qks_induced(D, M);
        for (uint32_t qv : qvs) {
            uint32_t cov = D.out2[v];
            for (uint32_t m = qv; m; m &= m - 1) cov |= D.out2[__builtin_ctz(m)];
            if (cov == D.all) f1m.insert((1u << v) | qv);
        }
    }
    return vector<uint32_t>(f1m.begin(), f1m.end());
}

vector<uint32_t> enum_kernels_induced(const Digraph& D, uint32_t sub) {
    vector<int> verts;
    for (uint32_t m = sub; m; m &= m - 1) verts.push_back(__builtin_ctz(m));
    int k = verts.size();
    if (k == 0) return {0u};
    vector<uint32_t> adj(k, 0), sub_out1(k, 0);
    for (int i = 0; i < k; i++) {
        int u = verts[i];
        sub_out1[i] = ((1u << u) | D.out[u]) & sub;
        uint32_t nb = (D.out[u] | D.in[u]) & sub;
        for (int j = 0; j < k; j++) if (nb & (1u << verts[j])) adj[i] |= (1u << j);
    }
    vector<uint32_t> suf(k + 1, 0);
    for (int i = k - 1; i >= 0; i--) suf[i] = suf[i + 1] | sub_out1[i];
    vector<uint32_t> res;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t cov, uint32_t forb) {
        if ((cov | suf[idx]) != sub) return;
        if (idx == k) { if (cov == sub) res.push_back(cur); return; }
        if (!(forb & (1u << idx))) dfs(idx + 1, cur | (1u << verts[idx]), cov | sub_out1[idx], forb | adj[idx]);
        dfs(idx + 1, cur, cov, forb);
    };
    dfs(0, 0, 0, 0);
    return res;
}

struct EvalRes {
    double min_phi;
    double min_psi;
    double min_val; // approximate minimax LP value
    double cov_at_phi;
    double rhs_at_phi;
    vector<double> best_f;
};

// Strong multi-objective evaluator: finds BOTH min_phi (directly, avoids C3 trap when combined with random restarts + LP vertex) AND min_val (Hedge LP)
EvalRes eval_family(const Digraph& D, const vector<uint32_t>& fam, mt19937_64& rng, int restarts = 12) {
    int n = D.n, m = fam.size();
    if (m == 0) return {-1e9, -1e9, 0.0, 0.0, 1.0, vector<double>(n, 1.0 / n)};
    vector<uint32_t> cov_mask(m);
    for (int i = 0; i < m; i++) {
        uint32_t c = fam[i];
        for (uint32_t q = fam[i]; q; q &= q - 1) c |= D.out[__builtin_ctz(q)];
        cov_mask[i] = c;
    }

    // 1. Multiplicative Weights (Hedge) for minimax LP value: min_f max_i (cov_i . f)
    vector<double> w(n, 1.0 / n), avg_f(n, 0.0);
    double eta = 0.25;
    int T = 160;
    for (int t = 0; t < T; t++) {
        for (int j = 0; j < n; j++) avg_f[j] += w[j];
        int best_i = 0; double best_s = -1;
        for (int i = 0; i < m; i++) {
            double s = 0;
            for (uint32_t c = cov_mask[i]; c; c &= c - 1) s += w[__builtin_ctz(c)];
            if (s > best_s) { best_s = s; best_i = i; }
        }
        double sum = 0;
        for (int j = 0; j < n; j++) {
            if ((cov_mask[best_i] >> j) & 1u) w[j] *= exp(-eta);
            sum += w[j];
        }
        for (int j = 0; j < n; j++) w[j] /= sum;
    }
    for (int j = 0; j < n; j++) avg_f[j] /= T;

    auto eval_f = [&](const vector<double>& f) {
        double l2 = 0;
        for (double x : f) l2 += x * x;
        double mx = 0;
        for (int i = 0; i < m; i++) {
            double s = 0;
            for (uint32_t c = cov_mask[i]; c; c &= c - 1) s += f[__builtin_ctz(c)];
            if (s > mx) mx = s;
        }
        double rhs = 0.5 + 0.5 * l2;
        double phi = mx - rhs;
        double psi = (1.0 - l2 > 1e-8) ? (phi / (1.0 - l2)) : 1e9;
        return tuple<double,double,double,double>{phi, psi, mx, rhs};
    };

    auto [p0, ps0, mx0, r0] = eval_f(avg_f);
    double min_val = mx0;
    double best_phi = p0, best_psi = ps0, best_cov = mx0, best_rhs = r0;
    vector<double> best_f = avg_f;

    // 2. Subgradient descent directly on Phi(f) from avg_f + uniform + Dirichlet restarts
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int r = 0; r < restarts; r++) {
        vector<double> f(n);
        if (r == 0) f = avg_f;
        else if (r == 1) fill(f.begin(), f.end(), 1.0 / n);
        else {
            double s = 0;
            for (int j = 0; j < n; j++) { f[j] = -log(max(1e-12, U(rng))); s += f[j]; }
            for (int j = 0; j < n; j++) f[j] /= s;
        }
        for (int it = 0; it < 150; it++) {
            int argmax = 0; double mx = -1;
            for (int i = 0; i < m; i++) {
                double s = 0;
                for (uint32_t c = cov_mask[i]; c; c &= c - 1) s += f[__builtin_ctz(c)];
                if (s > mx) { mx = s; argmax = i; }
            }
            double l2 = 0;
            for (double x : f) l2 += x * x;
            double rhs = 0.5 + 0.5 * l2;
            double phi = mx - rhs;
            double psi = (1.0 - l2 > 1e-8) ? (phi / (1.0 - l2)) : 1e9;
            if (mx < min_val) min_val = mx;
            if (phi < best_phi) { best_phi = phi; best_psi = psi; best_cov = mx; best_rhs = rhs; best_f = f; }

            double step = 0.25 / sqrt(it + 1.0);
            vector<double> nf(n);
            for (int j = 0; j < n; j++) {
                double ind = ((cov_mask[argmax] >> j) & 1u) ? 1.0 : 0.0;
                // Subgradient of Phi(f) = 1_{cov} - f
                nf[j] = f[j] - step * (ind - f[j]);
            }
            vector<double> u = nf;
            sort(u.begin(), u.end(), greater<double>());
            double cssv = 0, theta = 0;
            for (int j = 0; j < n; j++) {
                cssv += u[j];
                double t = (cssv - 1.0) / (j + 1);
                if (u[j] - t > 0) theta = t;
            }
            for (int j = 0; j < n; j++) f[j] = max(0.0, nf[j] - theta);
        }
    }
    return {best_phi, best_psi, min_val, best_cov, best_rhs, best_f};
}

void print_digraph(const Digraph& D) {
    cout << "n=" << D.n << " arcs: ";
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if ((D.out[u] >> v) & 1u) cout << u << "->" << v << " ";
    cout << "\n";
}

int main() {
    mt19937_64 rng(20261203);
    uniform_real_distribution<double> U(0.0, 1.0);

    // === TEST 1: Exhaustive oriented circulants n=7..19 for F_1^M nonemptiness ===
    cout << "=== TEST 1: Exhaustive oriented circulants n=7..19 (odd) for F_1^M nonemptiness ===\n";
    int empty_circ = 0, tested_circ = 0;
    for (int n = 7; n <= 19; n += 2) {
        int h = (n - 1) / 2;
        int total = 1;
        for (int i = 0; i < h; i++) total *= 3;
        if (total > 20000) total = 20000;
        for (int code = 1; code < total; code++) {
            int tmp = code;
            Digraph D(n);
            for (int d = 1; d <= h; d++) {
                int st = tmp % 3; tmp /= 3;
                if (st == 1) for (int u = 0; u < n; u++) D.add_arc(u, (u + d) % n);
                else if (st == 2) for (int u = 0; u < n; u++) D.add_arc(u, (u + n - d) % n);
            }
            D.build_out2();
            uint32_t M0 = D.all & ~(1u | D.out[0] | D.in[0]);
            // If M0 is large, just find ONE QK of D[M0] that works, or enumerate
            auto q0s = enum_qks_induced(D, M0, 5000);
            bool ok = false;
            for (uint32_t q0 : q0s) {
                uint32_t cov = D.out2[0];
                for (uint32_t m = q0; m; m &= m - 1) cov |= D.out2[__builtin_ctz(m)];
                if (cov == D.all) { ok = true; break; }
            }
            tested_circ++;
            if (!ok) {
                empty_circ++;
                cout << "EMPTY F_1^M CIRCULANT! n=" << n << " code=" << code << " |Q(M0)|=" << q0s.size() << "\n";
                if (empty_circ >= 5) break;
            }
        }
        if (empty_circ >= 5) break;
    }
    cout << "Tested " << tested_circ << " oriented circulants (n<=19), empty=" << empty_circ << "\n";

    // === TEST 2: SA directly minimizing |F_1^M(D)| on n=6..12 ===
    cout << "\n=== TEST 2: SA minimizing |F_1^M(D)| on n=6..12 ===\n";
    for (int n = 6; n <= 12; n++) {
        int min_sz = 1e9;
        Digraph best_D(n);
        for (int run = 0; run < 16; run++) {
            bool digon = (run % 3 == 0);
            Digraph D(n);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    double r = U(rng);
                    if (digon) {
                        if (U(rng) < 0.3) D.add_arc(u, v);
                        if (U(rng) < 0.3) D.add_arc(v, u);
                    } else {
                        if (r < 0.3) D.add_arc(u, v);
                        else if (r < 0.6) D.add_arc(v, u);
                    }
                }
            D.build_out2();
            int cur_sz = compute_F1M(D).size();
            int steps = (n <= 10) ? 500 : 250;
            for (int st = 0; st < steps; st++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (digon) {
                    D2.out[u] ^= (1u << v); D2.in[v] ^= (1u << u);
                } else {
                    int s = (((D2.out[u] >> v) & 1u) ? 1 : (((D2.out[v] >> u) & 1u) ? 2 : 0));
                    int ns = (s + 1 + (rng() % 2)) % 3;
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                    if (ns == 1) D2.add_arc(u, v);
                    else if (ns == 2) D2.add_arc(v, u);
                }
                D2.build_out2();
                int sz2 = compute_F1M(D2).size();
                double temp = 1.5 * pow(0.05, double(st) / steps);
                if (sz2 <= cur_sz || U(rng) < exp(double(cur_sz - sz2) / temp)) {
                    D = D2; cur_sz = sz2;
                    if (cur_sz < min_sz) { min_sz = cur_sz; best_D = D; }
                    if (cur_sz == 0) break;
                }
            }
            if (min_sz == 0) break;
        }
        cout << "n=" << n << " min |F_1^M(D)|=" << min_sz;
        if (min_sz == 0) {
            cout << "  <-- EMPTY FOUND!!\n";
            print_digraph(best_D);
        } else {
            auto all_q = enum_qks_induced(best_D, best_D.all);
            cout << " (|Q(D)|=" << all_q.size() << ")\n";
        }
    }

    // === TEST 3: Gap-guided & Min-Phi SA for F_1^M(D) on n=6..11 ===
    cout << "\n=== TEST 3: Direct Min-Phi + Ratio-Guided SA for F_1^M(D) on n=6..11 ===\n";
    for (int n = 6; n <= 11; n++) {
        double best_phi = 1e9;
        int strict_sub = 0;
        for (int run = 0; run < 20; run++) {
            bool digon = (run % 3 == 0);
            Digraph D(n);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    double r = U(rng);
                    if (digon) {
                        if (U(rng) < 0.35) D.add_arc(u, v);
                        if (U(rng) < 0.35) D.add_arc(v, u);
                    } else {
                        if (r < 0.35) D.add_arc(u, v);
                        else if (r < 0.70) D.add_arc(v, u);
                    }
                }
            D.build_out2();
            auto f1m = compute_F1M(D);
            auto allq = enum_qks_induced(D, D.all);
            auto cur = eval_family(D, f1m, rng, 8);
            // Objective: min_phi + 0.05 * (|F1M| / |Q|) so SA strongly favors graphs where F1M << Q!
            double cur_obj = cur.min_phi + 0.03 * (double(f1m.size()) / max(1, (int)allq.size()));
            int steps = (n <= 9) ? 350 : 180;
            for (int st = 0; st < steps; st++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (digon) {
                    D2.out[u] ^= (1u << v); D2.in[v] ^= (1u << u);
                } else {
                    int s = (((D2.out[u] >> v) & 1u) ? 1 : (((D2.out[v] >> u) & 1u) ? 2 : 0));
                    int ns = (s + 1 + (rng() % 2)) % 3;
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                    if (ns == 1) D2.add_arc(u, v);
                    else if (ns == 2) D2.add_arc(v, u);
                }
                D2.build_out2();
                auto f1m2 = compute_F1M(D2);
                auto allq2 = enum_qks_induced(D2, D2.all);
                auto r2 = eval_family(D2, f1m2, rng, 8);
                if (f1m2.size() < allq2.size()) strict_sub++;
                if (r2.min_phi < best_phi) best_phi = r2.min_phi;
                if (r2.min_phi < -1e-4) {
                    cout << "F_1^M VIOLATION FOUND! n=" << n << " digon=" << digon
                         << " |F1M|=" << f1m2.size() << "/" << allq2.size()
                         << " phi=" << r2.min_phi << " psi=" << r2.min_psi
                         << " val=" << r2.min_val << " cov=" << r2.cov_at_phi << " rhs=" << r2.rhs_at_phi << "\n";
                    print_digraph(D2);
                    cout << "f: ";
                    for (double x : r2.best_f) cout << fixed << setprecision(5) << x << " ";
                    cout << "\n";
                    break;
                }
                double obj2 = r2.min_phi + 0.03 * (double(f1m2.size()) / max(1, (int)allq2.size()));
                double temp = 0.03 * pow(0.02, double(st) / steps);
                if (obj2 < cur_obj || U(rng) < exp((cur_obj - obj2) / temp)) {
                    D = D2; cur_obj = obj2; f1m = f1m2; allq = allq2; cur = r2;
                }
            }
            if (best_phi < -1e-4) break;
        }
        cout << "n=" << n << " best_phi=" << best_phi << " (strict F1M<Q seen: " << strict_sub << ")\n";
    }
    return 0;
}
