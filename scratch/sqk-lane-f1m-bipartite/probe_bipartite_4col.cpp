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
        for (int j = 0; j < k; j++) {
            if (nb & (1u << verts[j])) adj[i] |= (1u << j);
        }
    }
    vector<uint32_t> suf(k + 1, 0);
    for (int i = k - 1; i >= 0; i--) suf[i] = suf[i + 1] | sub_out1[i];

    vector<uint32_t> res;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t cov, uint32_t forb) {
        if ((cov | suf[idx]) != sub) return;
        if (idx == k) {
            if (cov == sub) res.push_back(cur);
            return;
        }
        if (!(forb & (1u << idx))) {
            dfs(idx + 1, cur | (1u << verts[idx]), cov | sub_out1[idx], forb | adj[idx]);
        }
        dfs(idx + 1, cur, cov, forb);
    };
    dfs(0, 0, 0, 0);
    return res;
}

vector<uint32_t> enum_qks_subset(const Digraph& D, uint32_t allowed) {
    vector<int> verts;
    for (uint32_t m = allowed; m; m &= m - 1) verts.push_back(__builtin_ctz(m));
    int k = verts.size();
    vector<uint32_t> adj(k, 0), suf(k + 1, 0);
    for (int i = 0; i < k; i++) {
        int u = verts[i];
        uint32_t nb = (D.out[u] | D.in[u]) & allowed;
        for (int j = 0; j < k; j++) if (nb & (1u << verts[j])) adj[i] |= (1u << j);
    }
    for (int i = k - 1; i >= 0; i--) suf[i] = suf[i + 1] | D.out2[verts[i]];
    vector<uint32_t> res;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t cov, uint32_t forb) {
        if ((cov | suf[idx]) != D.all) return;
        if (idx == k) {
            if (cov == D.all) res.push_back(cur);
            return;
        }
        if (!(forb & (1u << idx))) {
            dfs(idx + 1, cur | (1u << verts[idx]), cov | D.out2[verts[idx]], forb | adj[idx]);
        }
        dfs(idx + 1, cur, cov, forb);
    };
    dfs(0, 0, 0, 0);
    return res;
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
        for (uint32_t q = fam[i]; q; q &= q - 1) c |= D.out[__builtin_ctz(q)];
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
        if (r == 0) fill(f.begin(), f.end(), 1.0 / n);
        else {
            double sum = 0;
            for (int i = 0; i < n; i++) { f[i] = -log(max(1e-12, U(rng))); sum += f[i]; }
            for (int i = 0; i < n; i++) f[i] /= sum;
        }
        auto [cur_psi, cur_phi, cur_cov, cur_rhs] = calc(f);
        if (cur_psi < best_psi) { best_psi = cur_psi; best_phi = cur_phi; best_cov = cur_cov; best_rhs = cur_rhs; best_f = f; }
        for (int it = 0; it < 180; it++) {
            double l2 = 0;
            for (double x : f) l2 += x * x;
            int argmax = 0; double mx = -1;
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

bool is_indom_free(const Digraph& D) {
    for (int w = 0; w < D.n; w++) {
        for (uint32_t m = D.out[w]; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[w] & ~D.in[v]) == 0) return false;
        }
    }
    return true;
}

vector<uint32_t> compute_bip_kp_special(const Digraph& D, int nS) {
    uint32_t Smask = (1u << nS) - 1;
    set<uint32_t> fam;
    // S-only QKs
    for (uint32_t q : enum_qks_subset(D, Smask)) fam.insert(q);
    // T-anchored {v} U A_v where A_v is 1-kernel of D[M(v)]
    for (int v = nS; v < D.n; v++) {
        uint32_t M = D.all & ~((1u << v) | D.out[v] | D.in[v]);
        auto ks = enum_kernels_induced(D, M);
        for (uint32_t k : ks) {
            uint32_t Q = (1u << v) | k;
            uint32_t cov = D.out2[v];
            for (uint32_t m = k; m; m &= m - 1) cov |= D.out2[__builtin_ctz(m)];
            if (cov == D.all) fam.insert(Q);
        }
    }
    return vector<uint32_t>(fam.begin(), fam.end());
}

bool is_bipartite_mask(const Digraph& D, uint32_t sub) {
    vector<int> col(D.n, -1);
    for (int s = 0; s < D.n; s++) {
        if (!((sub >> s) & 1u) || col[s] != -1) continue;
        queue<int> q;
        col[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint32_t nb = (D.out[u] | D.in[u]) & sub;
            for (uint32_t m = nb; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if (col[v] == -1) { col[v] = 1 - col[u]; q.push(v); }
                else if (col[v] == col[u]) return false;
            }
        }
    }
    return true;
}

vector<uint32_t> compute_Q_maxBip(const Digraph& D) {
    int n = D.n;
    // Enumerate all maximal induced bipartite subsets via DFS with 2-coloring
    vector<uint32_t> adj(n);
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i];

    set<uint32_t> max_bips;
    // To avoid duplicates, enumerate independent set pairs (A, B) with A < B? Better: just check all subsets for n<=12, or branch!
    // For n<=12, 2^n <= 4096! Super fast with DP on bipartite check!
    int N = 1 << n;
    vector<uint8_t> is_bip(N, 0);
    is_bip[0] = 1;
    for (int mask = 1; mask < N; mask++) {
        int lsb = __builtin_ctz(mask);
        int prev = mask ^ (1 << lsb);
        if (!is_bip[prev]) continue;
        // Check if adding lsb keeps it bipartite
        is_bip[mask] = is_bipartite_mask(D, mask) ? 1 : 0;
    }
    set<uint32_t> qfam;
    for (int mask = 1; mask < N; mask++) {
        if (!is_bip[mask]) continue;
        bool maximal = true;
        for (int v = 0; v < n; v++) {
            if (!((mask >> v) & 1) && is_bip[mask | (1 << v)]) { maximal = false; break; }
        }
        if (!maximal) continue;
        auto ks = enum_kernels_induced(D, mask);
        for (uint32_t k : ks) {
            uint32_t cov = 0;
            for (uint32_t m = k; m; m &= m - 1) cov |= D.out2[__builtin_ctz(m)];
            if (cov == D.all) qfam.insert(k);
        }
    }
    return vector<uint32_t>(qfam.begin(), qfam.end());
}

void print_digraph(const Digraph& D) {
    cout << "n=" << D.n << " arcs: ";
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if ((D.out[u] >> v) & 1u) cout << u << "->" << v << " ";
    cout << "\n";
}

int main() {
    mt19937_64 rng(12345);
    uniform_real_distribution<double> U(0.0, 1.0);

    cout << "=== Part 1: Bipartite KP-Break Special QKs SA (with C4/C6/C8 in S) ===\n";
    vector<pair<int,int>> configs = {{4,3}, {4,4}, {6,3}, {6,4}, {6,5}, {8,3}, {8,4}};
    for (auto [nS, nT] : configs) {
        int n = nS + nT;
        double best_psi = 1e9;
        int indom_free_cnt = 0;
        for (int run = 0; run < 15; run++) {
            bool allow_digon = (run % 3 == 0);
            Digraph D(n);
            // Plant a directed cycle C_{nS} in S (even cycle: 0->1->2->...->nS-1->0, bipartite: even vs odd!)
            for (int i = 0; i < nS; i++) D.add_arc(i, (i + 1) % nS);
            // Random extra bipartite arcs inside S (between even and odd)
            for (int i = 0; i < nS; i += 2) {
                for (int j = 1; j < nS; j += 2) {
                    if (j == (i + 1) % nS || i == (j + 1) % nS) continue;
                    double r = U(rng);
                    if (r < 0.25) D.add_arc(i, j);
                    else if (r < 0.5) D.add_arc(j, i);
                }
            }
            // Semicomplete T
            for (int i = nS; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if (U(rng) < 0.5) D.add_arc(i, j); else D.add_arc(j, i);
                    if (allow_digon && U(rng) < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                }
            // Random arcs between S and T
            for (int i = 0; i < nS; i++)
                for (int j = nS; j < n; j++) {
                    double r = U(rng);
                    if (r < 0.35) D.add_arc(i, j);
                    else if (r < 0.70) D.add_arc(j, i);
                }
            D.build_out2();
            auto fam = compute_bip_kp_special(D, nS);
            auto cur = eval_psi(D, fam, rng, 6);
            double cur_score = fam.empty() ? -100.0 : cur.min_psi;

            for (int step = 0; step < 300; step++) {
                Digraph D2 = D;
                // Pick a valid bipartite-KP-break edge to mutate
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (u < nS && v < nS && ((u ^ v) & 1) == 0) continue; // keep S bipartite
                if (u >= nS && v >= nS) {
                    // keep T semicomplete
                    int st = (((D2.out[u] >> v) & 1u) ? 1 : 0) | (((D2.out[v] >> u) & 1u) ? 2 : 0);
                    int nst = allow_digon ? (1 + (rng() % 3)) : (st == 1 ? 2 : 1);
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                    if (nst & 1) D2.add_arc(u, v);
                    if (nst & 2) D2.add_arc(v, u);
                } else {
                    if (allow_digon) {
                        D2.out[u] ^= (1u << v); D2.in[v] ^= (1u << u);
                    } else {
                        int st = (((D2.out[u] >> v) & 1u) ? 1 : (((D2.out[v] >> u) & 1u) ? 2 : 0));
                        int nst = (st + 1 + (rng() % 2)) % 3;
                        D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                        D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                        if (nst == 1) D2.add_arc(u, v);
                        else if (nst == 2) D2.add_arc(v, u);
                    }
                }
                D2.build_out2();
                auto fam2 = compute_bip_kp_special(D2, nS);
                PsiResult r2;
                double score2 = fam2.empty() ? -100.0 : (r2 = eval_psi(D2, fam2, rng, 5), r2.min_psi);
                double temp = 0.04 * pow(0.02, double(step) / 300.0);
                if (score2 < cur_score || U(rng) < exp((cur_score - score2) / temp)) {
                    D = D2; cur_score = score2; fam = fam2; cur = r2;
                    if (cur_score < best_psi) {
                        best_psi = cur_score;
                        if (cur_score < -1e-4) {
                            cout << "BIP-KP-BREAK HIT! nS=" << nS << " nT=" << nT
                                 << " indom_free=" << is_indom_free(D)
                                 << " |fam|=" << fam.size() << " psi=" << cur_score << "\n";
                            print_digraph(D);
                            if (!fam.empty()) {
                                cout << "f: ";
                                for (double x : cur.best_f) cout << fixed << setprecision(4) << x << " ";
                                cout << " cov=" << cur.max_cov << " rhs=" << cur.rhs << "\n";
                            }
                            break;
                        }
                    }
                }
            }
            if (is_indom_free(D)) indom_free_cnt++;
            if (best_psi < -1e-4) break;
        }
        cout << "nS=" << nS << " nT=" << nT << " best_psi=" << best_psi << " (indom_free_end=" << indom_free_cnt << ")\n";
    }

    cout << "\n=== Part 2: Off-coloring Q_maxBip(D) SA on 4-colorable digraphs (n=8..11) ===\n";
    for (int n = 8; n <= 11; n++) {
        double best_psi = 1e9;
        for (int run = 0; run < 12; run++) {
            bool allow_digon = (run % 3 == 0);
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = i % 4;
            Digraph D(n);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if (col[u] == col[v]) continue;
                    double r = U(rng);
                    if (allow_digon) {
                        if (U(rng) < 0.45) D.add_arc(u, v);
                        if (U(rng) < 0.45) D.add_arc(v, u);
                    } else {
                        if (r < 0.4) D.add_arc(u, v);
                        else if (r < 0.8) D.add_arc(v, u);
                    }
                }
            D.build_out2();
            auto fam = compute_Q_maxBip(D);
            auto cur = eval_psi(D, fam, rng, 6);
            double cur_score = fam.empty() ? -100.0 : cur.min_psi;
            int steps = (n <= 10) ? 250 : 120;
            for (int step = 0; step < steps; step++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                if (allow_digon) {
                    D2.out[u] ^= (1u << v); D2.in[v] ^= (1u << u);
                } else {
                    int st = (((D2.out[u] >> v) & 1u) ? 1 : (((D2.out[v] >> u) & 1u) ? 2 : 0));
                    int nst = (st + 1 + (rng() % 2)) % 3;
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                    if (nst == 1) D2.add_arc(u, v);
                    else if (nst == 2) D2.add_arc(v, u);
                }
                D2.build_out2();
                auto fam2 = compute_Q_maxBip(D2);
                PsiResult r2;
                double score2 = fam2.empty() ? -100.0 : (r2 = eval_psi(D2, fam2, rng, 5), r2.min_psi);
                double temp = 0.04 * pow(0.02, double(step) / steps);
                if (score2 < cur_score || U(rng) < exp((cur_score - score2) / temp)) {
                    D = D2; cur_score = score2; fam = fam2; cur = r2;
                    if (cur_score < best_psi) {
                        best_psi = cur_score;
                        if (cur_score < -1e-4) {
                            cout << "Q_maxBip 4-COL HIT! n=" << n << " digon=" << allow_digon
                                 << " |fam|=" << fam.size() << " psi=" << cur_score << "\n";
                            print_digraph(D);
                            if (!fam.empty()) {
                                cout << "f: ";
                                for (double x : cur.best_f) cout << fixed << setprecision(4) << x << " ";
                                cout << " cov=" << cur.max_cov << " rhs=" << cur.rhs << "\n";
                            }
                            break;
                        }
                    }
                }
            }
            if (best_psi < -1e-4) break;
        }
        cout << "4-col n=" << n << " best_psi=" << best_psi << "\n";
    }
    return 0;
}
