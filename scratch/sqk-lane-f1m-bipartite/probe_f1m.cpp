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
            uint32_t m = out[v];
            while (m) {
                int u = __builtin_ctz(m);
                m &= m - 1;
                c |= out[u];
            }
            out2[v] = c;
        }
    }
};

vector<uint32_t> enum_qks_induced(const Digraph& D, uint32_t sub) {
    vector<int> verts;
    for (uint32_t m = sub; m; m &= m - 1) verts.push_back(__builtin_ctz(m));
    int k = verts.size();
    if (k == 0) return {0u};

    vector<uint32_t> adj(k, 0), sub_out2(k, 0);
    for (int i = 0; i < k; i++) {
        int u = verts[i];
        uint32_t o = D.out[u] & sub;
        uint32_t o2 = (1u << u) | o;
        for (uint32_t m = o; m; m &= m - 1) {
            int w = __builtin_ctz(m);
            o2 |= (D.out[w] & sub);
        }
        sub_out2[i] = o2;
        uint32_t nb = (D.out[u] | D.in[u]) & sub;
        for (int j = 0; j < k; j++) {
            if (nb & (1u << verts[j])) adj[i] |= (1u << j);
        }
    }

    vector<uint32_t> suf_cov(k + 1, 0);
    for (int i = k - 1; i >= 0; i--) suf_cov[i] = suf_cov[i + 1] | sub_out2[i];

    vector<uint32_t> res;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur_mask, uint32_t cov, uint32_t forb) {
        if ((cov | suf_cov[idx]) != sub) return;
        if (idx == k) {
            if (cov == sub) res.push_back(cur_mask);
            return;
        }
        if (!(forb & (1u << idx))) {
            dfs(idx + 1, cur_mask | (1u << verts[idx]), cov | sub_out2[idx], forb | adj[idx]);
        }
        dfs(idx + 1, cur_mask, cov, forb);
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
            uint32_t Q = (1u << v) | qv;
            uint32_t cov = D.out2[v];
            for (uint32_t m = qv; m; m &= m - 1) {
                cov |= D.out2[__builtin_ctz(m)];
            }
            if (cov == D.all) {
                f1m.insert(Q);
            }
        }
    }
    return vector<uint32_t>(f1m.begin(), f1m.end());
}

struct PsiResult {
    double min_psi;
    double min_phi;
    double max_cov;
    double rhs;
    vector<double> best_f;
};

PsiResult eval_psi(const Digraph& D, const vector<uint32_t>& fam, mt19937_64& rng, int restarts = 10) {
    int n = D.n;
    int m = fam.size();
    if (m == 0) return {-1e9, -1e9, 0.0, 1.0, vector<double>(n, 1.0 / n)};

    vector<uint32_t> cov_mask(m);
    for (int i = 0; i < m; i++) {
        uint32_t c = fam[i];
        for (uint32_t q = fam[i]; q; q &= q - 1) {
            c |= D.out[__builtin_ctz(q)];
        }
        cov_mask[i] = c;
    }

    auto calc = [&](const vector<double>& f) -> tuple<double, double, double, double> {
        double l2 = 0.0;
        for (double x : f) l2 += x * x;
        double rhs = 0.5 + 0.5 * l2;
        double best = 0.0;
        for (int i = 0; i < m; i++) {
            double s = 0.0;
            for (uint32_t c = cov_mask[i]; c; c &= c - 1) s += f[__builtin_ctz(c)];
            if (s > best) best = s;
        }
        double phi = best - rhs;
        double denom = 1.0 - l2;
        double psi = (denom > 1e-9) ? (phi / denom) : 1e9;
        return {psi, phi, best, rhs};
    };

    double best_psi = 1e9, best_phi = 1e9, best_cov = 1.0, best_rhs = 0.5;
    vector<double> best_f(n, 1.0 / n);

    uniform_real_distribution<double> U(0.0, 1.0);
    for (int r = 0; r < restarts; r++) {
        vector<double> f(n);
        if (r == 0) {
            fill(f.begin(), f.end(), 1.0 / n);
        } else {
            double sum = 0;
            for (int i = 0; i < n; i++) { f[i] = -log(max(1e-12, U(rng))); sum += f[i]; }
            for (int i = 0; i < n; i++) f[i] /= sum;
        }

        auto [cur_psi, cur_phi, cur_cov, cur_rhs] = calc(f);
        if (cur_psi < best_psi) { best_psi = cur_psi; best_phi = cur_phi; best_cov = cur_cov; best_rhs = cur_rhs; best_f = f; }

        for (int it = 0; it < 180; it++) {
            double l2 = 0;
            for (double x : f) l2 += x * x;
            int argmax = 0;
            double mx = -1;
            for (int i = 0; i < m; i++) {
                double s = 0;
                for (uint32_t c = cov_mask[i]; c; c &= c - 1) s += f[__builtin_ctz(c)];
                if (s > mx) { mx = s; argmax = i; }
            }
            double denom = max(1e-6, 1.0 - l2);
            double phi = mx - 0.5 - 0.5 * l2;
            double step = 0.15 / sqrt(it + 1.0);
            vector<double> nf(n);
            for (int i = 0; i < n; i++) {
                double ind = ((cov_mask[argmax] >> i) & 1u) ? 1.0 : 0.0;
                double g_phi = ind - f[i];
                double g_psi = (g_phi * denom + 2.0 * phi * f[i]) / (denom * denom);
                nf[i] = f[i] - step * g_psi;
            }
            vector<double> u = nf;
            sort(u.begin(), u.end(), greater<double>());
            double cssv = 0, theta = 0;
            for (int i = 0; i < n; i++) {
                cssv += u[i];
                double t = (cssv - 1.0) / (i + 1);
                if (u[i] - t > 0) theta = t;
            }
            for (int i = 0; i < n; i++) f[i] = max(0.0, nf[i] - theta);
            auto [p2, ph2, c2, r2] = calc(f);
            if (p2 < best_psi) { best_psi = p2; best_phi = ph2; best_cov = c2; best_rhs = r2; best_f = f; }
        }
    }
    return {best_psi, best_phi, best_cov, best_rhs, best_f};
}

void print_digraph(const Digraph& D) {
    cout << "n=" << D.n << " arcs: ";
    for (int u = 0; u < D.n; u++) {
        for (int v = 0; v < D.n; v++) {
            if ((D.out[u] >> v) & 1u) cout << u << "->" << v << " ";
        }
    }
    cout << "\n";
}

int main() {
    mt19937_64 rng(42);

    cout << "=== Part 1: Circulant nonemptiness test (n=5..15) ===\n";
    int empty_circ = 0;
    for (int n = 5; n <= 15; n++) {
        int lim = (n <= 10) ? (1 << (n - 1)) : 4096;
        for (int mask = 1; mask < lim; mask++) {
            if (n >= 10) {
                bool has_digon = false;
                for (int d = 1; d < n; d++) {
                    if (((mask >> (d - 1)) & 1) && ((mask >> (n - 1 - d)) & 1)) { has_digon = true; break; }
                }
                if (has_digon) continue;
            }
            Digraph D(n);
            for (int u = 0; u < n; u++) {
                for (int d = 1; d < n; d++) {
                    if ((mask >> (d - 1)) & 1) D.add_arc(u, (u + d) % n);
                }
            }
            D.build_out2();
            uint32_t M0 = D.all & ~(1u | D.out[0] | D.in[0]);
            auto q0s = enum_qks_induced(D, M0);
            bool ok = false;
            for (uint32_t q0 : q0s) {
                uint32_t cov = D.out2[0];
                for (uint32_t m = q0; m; m &= m - 1) cov |= D.out2[__builtin_ctz(m)];
                if (cov == D.all) { ok = true; break; }
            }
            if (!ok) {
                empty_circ++;
                cout << "EMPTY F_1^M CIRCULANT FOUND! n=" << n << " S={";
                for (int d = 1; d < n; d++) if ((mask >> (d - 1)) & 1) cout << d << ",";
                cout << "}\n";
                if (empty_circ >= 5) break;
            }
        }
        if (empty_circ >= 5) break;
    }
    cout << "Empty circulants found: " << empty_circ << "\n";

    cout << "\n=== Part 2: Random digraphs (oriented & general, n=6..11) ===\n";
    int empty_rand = 0, neg_psi = 0;
    double global_min_psi = 1e9;
    for (int n = 6; n <= 11; n++) {
        int trials = (n <= 9) ? 400 : 120;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            bool allow_digon = (t % 3 == 0);
            double p = 0.2 + 0.55 * (double(t % 10) / 9.0);
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int u = 0; u < n; u++) {
                for (int v = u + 1; v < n; v++) {
                    if (allow_digon) {
                        if (U(rng) < p * 0.6) D.add_arc(u, v);
                        if (U(rng) < p * 0.6) D.add_arc(v, u);
                    } else {
                        double r = U(rng);
                        if (r < p * 0.5) D.add_arc(u, v);
                        else if (r < p) D.add_arc(v, u);
                    }
                }
            }
            D.build_out2();
            auto f1m = compute_F1M(D);
            if (f1m.empty()) {
                empty_rand++;
                cout << "EMPTY F_1^M RANDOM! n=" << n << "\n";
                print_digraph(D);
                if (empty_rand >= 3) break;
                continue;
            }
            auto res = eval_psi(D, f1m, rng, 6);
            if (res.min_psi < global_min_psi) global_min_psi = res.min_psi;
            if (res.min_psi < -1e-4) {
                neg_psi++;
                cout << "NEG PSI F_1^M! n=" << n << " |F1M|=" << f1m.size()
                     << " psi=" << res.min_psi << " phi=" << res.min_phi
                     << " cov=" << res.max_cov << " rhs=" << res.rhs << "\n";
                print_digraph(D);
                cout << "f: ";
                for (double x : res.best_f) cout << fixed << setprecision(4) << x << " ";
                cout << "\n";
                if (neg_psi >= 3) break;
            }
        }
        if (empty_rand >= 3 || neg_psi >= 3) break;
    }
    cout << "Random summary: empty=" << empty_rand << " neg_psi=" << neg_psi << " min_psi=" << global_min_psi << "\n";

    cout << "\n=== Part 3: SA minimizing Psi_{F_1^M}(D) on n=6..10 ===\n";
    for (int n = 6; n <= 10; n++) {
        double best_n_psi = 1e9;
        for (int run = 0; run < 12; run++) {
            bool allow_digon = (run % 2 == 1);
            Digraph D(n);
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if (allow_digon) {
                        if (U(rng) < 0.35) D.add_arc(u, v);
                        if (U(rng) < 0.35) D.add_arc(v, u);
                    } else {
                        double r = U(rng);
                        if (r < 0.35) D.add_arc(u, v);
                        else if (r < 0.70) D.add_arc(v, u);
                    }
                }
            D.build_out2();
            auto f1m = compute_F1M(D);
            auto cur = eval_psi(D, f1m, rng, 6);
            double cur_score = f1m.empty() ? -100.0 : cur.min_psi;

            for (int step = 0; step < 300; step++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (allow_digon) {
                    D2.out[u] ^= (1u << v);
                    D2.in[v] ^= (1u << u);
                } else {
                    int state = (((D2.out[u] >> v) & 1u) ? 1 : (((D2.out[v] >> u) & 1u) ? 2 : 0));
                    int nstate = (state + 1 + (rng() % 2)) % 3;
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                    if (nstate == 1) D2.add_arc(u, v);
                    else if (nstate == 2) D2.add_arc(v, u);
                }
                D2.build_out2();
                auto f1m2 = compute_F1M(D2);
                double score2;
                PsiResult r2;
                if (f1m2.empty()) {
                    score2 = -100.0;
                } else {
                    r2 = eval_psi(D2, f1m2, rng, 5);
                    score2 = r2.min_psi;
                }
                double temp = 0.05 * pow(0.02, double(step) / 300.0);
                if (score2 < cur_score || U(rng) < exp((cur_score - score2) / temp)) {
                    D = D2;
                    cur_score = score2;
                    f1m = f1m2;
                    cur = r2;
                    if (cur_score < best_n_psi) {
                        best_n_psi = cur_score;
                        if (cur_score < -1e-4) {
                            cout << "SA HIT! n=" << n << " digon=" << allow_digon
                                 << " |F1M|=" << f1m.size() << " score=" << cur_score << "\n";
                            print_digraph(D);
                            if (!f1m.empty()) {
                                cout << "f: ";
                                for (double x : cur.best_f) cout << fixed << setprecision(4) << x << " ";
                                cout << " cov=" << cur.max_cov << " rhs=" << cur.rhs << "\n";
                            }
                            break;
                        }
                    }
                }
            }
            if (best_n_psi < -1e-4) break;
        }
        cout << "n=" << n << " best_psi=" << best_n_psi << "\n";
    }
    return 0;
}
