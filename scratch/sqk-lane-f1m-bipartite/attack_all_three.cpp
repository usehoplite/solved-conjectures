#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in, out2;
    uint32_t all;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0), out2(n_, 0), all((1u << n_) - 1) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void build_out2() {
        for (int v = 0; v < n; v++) {
            uint32_t c = (1u << v) | out[v];
            for (uint32_t m = out[v]; m; m &= m - 1) c |= out[__builtin_ctz(m)];
            out2[v] = c;
        }
    }
};

bool has_v_lift(const Digraph& D, int v) {
    uint32_t sub = D.all & ~((1u << v) | D.out[v] | D.in[v]);
    if (sub == 0) return D.out2[v] == D.all;
    vector<int> verts;
    for (uint32_t m = sub; m; m &= m - 1) verts.push_back(__builtin_ctz(m));
    int k = verts.size();
    vector<uint32_t> adj(k, 0), sub_out2(k, 0), full_out2(k, 0);
    for (int i = 0; i < k; i++) {
        int u = verts[i];
        full_out2[i] = D.out2[u];
        uint32_t o = D.out[u] & sub;
        uint32_t o2 = (1u << u) | o;
        for (uint32_t m = o; m; m &= m - 1) o2 |= (D.out[__builtin_ctz(m)] & sub);
        sub_out2[i] = o2;
        uint32_t nb = (D.out[u] | D.in[u]) & sub;
        for (int j = 0; j < k; j++) if (nb & (1u << verts[j])) adj[i] |= (1u << j);
    }
    vector<uint32_t> suf_sub(k + 1, 0), suf_full(k + 1, 0);
    for (int i = k - 1; i >= 0; i--) {
        suf_sub[i] = suf_sub[i + 1] | sub_out2[i];
        suf_full[i] = suf_full[i + 1] | full_out2[i];
    }
    bool found = false;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cs, uint32_t cf, uint32_t forb) {
        if (found) return;
        if ((cs | suf_sub[idx]) != sub) return;
        if ((cf | suf_full[idx]) != D.all) return;
        if (idx == k) { if (cs == sub && cf == D.all) found = true; return; }
        if (!(forb & (1u << idx))) dfs(idx + 1, cs | sub_out2[idx], cf | full_out2[idx], forb | adj[idx]);
        dfs(idx + 1, cs, cf, forb);
    };
    dfs(0, 0, D.out2[v], 0);
    return found;
}

int count_good_verts(const Digraph& D) {
    int c = 0;
    for (int v = 0; v < D.n; v++) if (has_v_lift(D, v)) c++;
    return c;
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
        if (idx == k) { if (cov == D.all) res.push_back(cur); return; }
        if (!(forb & (1u << idx))) dfs(idx + 1, cur | (1u << verts[idx]), cov | D.out2[verts[idx]], forb | adj[idx]);
        dfs(idx + 1, cur, cov, forb);
    };
    dfs(0, 0, 0, 0);
    return res;
}

struct EvalRes {
    double min_phi, min_psi, min_val, cov, rhs;
    vector<double> best_f;
};

EvalRes eval_family(const Digraph& D, const vector<uint32_t>& fam, mt19937_64& rng, int restarts = 10) {
    int n = D.n, m = fam.size();
    if (m == 0) return {-1e9, -1e9, 0.0, 0.0, 1.0, vector<double>(n, 1.0 / n)};
    vector<uint32_t> cov_mask(m);
    for (int i = 0; i < m; i++) {
        uint32_t c = fam[i];
        for (uint32_t q = fam[i]; q; q &= q - 1) c |= D.out[__builtin_ctz(q)];
        cov_mask[i] = c;
    }
    vector<double> w(n, 1.0 / n), avg_f(n, 0.0);
    int T = 150;
    for (int t = 0; t < T; t++) {
        for (int j = 0; j < n; j++) avg_f[j] += w[j];
        int best_i = 0; double best_s = -1;
        for (int i = 0; i < m; i++) {
            double s = 0;
            for (uint32_t c = cov_mask[i]; c; c &= c - 1) s += w[__builtin_ctz(c)];
            if (s > best_s) { best_s = s; best_i = i; }
        }
        double sum = 0;
        for (int j = 0; j < n; j++) { if ((cov_mask[best_i] >> j) & 1u) w[j] *= exp(-0.25); sum += w[j]; }
        for (int j = 0; j < n; j++) w[j] /= sum;
    }
    for (int j = 0; j < n; j++) avg_f[j] /= T;

    double best_phi = 1e9, best_psi = 1e9, min_val = 1e9, best_cov = 1.0, best_rhs = 0.5;
    vector<double> best_f = avg_f;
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
        for (int it = 0; it < 140; it++) {
            int argmax = 0; double mx = -1;
            for (int i = 0; i < m; i++) {
                double s = 0;
                for (uint32_t c = cov_mask[i]; c; c &= c - 1) s += f[__builtin_ctz(c)];
                if (s > mx) { mx = s; argmax = i; }
            }
            double l2 = 0;
            for (double x : f) l2 += x * x;
            double rhs = 0.5 + 0.5 * l2, phi = mx - rhs;
            double psi = (1.0 - l2 > 1e-8) ? (phi / (1.0 - l2)) : 1e9;
            if (mx < min_val) min_val = mx;
            if (phi < best_phi) { best_phi = phi; best_psi = psi; best_cov = mx; best_rhs = rhs; best_f = f; }
            double step = 0.25 / sqrt(it + 1.0);
            vector<double> nf(n);
            for (int j = 0; j < n; j++) {
                double ind = ((cov_mask[argmax] >> j) & 1u) ? 1.0 : 0.0;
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

bool is_indom_free(const Digraph& D) {
    for (int w = 0; w < D.n; w++)
        for (uint32_t m = D.out[w]; m; m &= m - 1)
            if ((D.in[w] & ~D.in[__builtin_ctz(m)]) == 0) return false;
    return true;
}

vector<uint32_t> compute_bip_kp_special(const Digraph& D, int nS) {
    uint32_t Smask = (1u << nS) - 1;
    set<uint32_t> fam;
    for (uint32_t q : enum_qks_subset(D, Smask)) fam.insert(q);
    for (int v = nS; v < D.n; v++) {
        uint32_t M = D.all & ~((1u << v) | D.out[v] | D.in[v]);
        for (uint32_t k : enum_kernels_induced(D, M)) {
            uint32_t cov = D.out2[v];
            for (uint32_t m = k; m; m &= m - 1) cov |= D.out2[__builtin_ctz(m)];
            if (cov == D.all) fam.insert((1u << v) | k);
        }
    }
    return vector<uint32_t>(fam.begin(), fam.end());
}

bool is_bipartite_mask(const Digraph& D, uint32_t sub) {
    vector<int> col(D.n, -1);
    for (int s = 0; s < D.n; s++) {
        if (!((sub >> s) & 1u) || col[s] != -1) continue;
        queue<int> q; col[s] = 0; q.push(s);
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
    int n = D.n, N = 1 << n;
    vector<uint8_t> is_bip(N, 0);
    is_bip[0] = 1;
    for (int mask = 1; mask < N; mask++) {
        int lsb = __builtin_ctz(mask);
        if (!is_bip[mask ^ (1 << lsb)]) continue;
        is_bip[mask] = is_bipartite_mask(D, mask) ? 1 : 0;
    }
    set<uint32_t> qfam;
    for (int mask = 1; mask < N; mask++) {
        if (!is_bip[mask]) continue;
        bool maximal = true;
        for (int v = 0; v < n; v++)
            if (!((mask >> v) & 1) && is_bip[mask | (1 << v)]) { maximal = false; break; }
        if (!maximal) continue;
        for (uint32_t k : enum_kernels_induced(D, mask)) {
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
    mt19937_64 rng(77777);
    uniform_real_distribution<double> U(0.0, 1.0);

    cout << "=== PART 1: Minimize num_good_verts(D) for F_1^M(D) with delta^- >= 2 (n=7..13) ===\n";
    for (int n = 7; n <= 13; n++) {
        int best_g = n;
        Digraph best_D(n);
        for (int run = 0; run < 24; run++) {
            bool digon = (run % 4 == 0);
            Digraph D(n);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    double r = U(rng);
                    if (digon) {
                        if (U(rng) < 0.32) D.add_arc(u, v);
                        if (U(rng) < 0.32) D.add_arc(v, u);
                    } else {
                        if (r < 0.30) D.add_arc(u, v);
                        else if (r < 0.60) D.add_arc(v, u);
                    }
                }
            D.build_out2();
            auto score_fn = [&](const Digraph& G) {
                int pen = 0;
                for (int v = 0; v < G.n; v++) if (__builtin_popcount(G.in[v]) < 2) pen += 3;
                return count_good_verts(G) + pen;
            };
            int cur_sc = score_fn(D);
            int steps = (n <= 10) ? 700 : 350;
            for (int st = 0; st < steps; st++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (digon) { D2.out[u] ^= (1u << v); D2.in[v] ^= (1u << u); }
                else {
                    int s = (((D2.out[u] >> v) & 1u) ? 1 : (((D2.out[v] >> u) & 1u) ? 2 : 0));
                    int ns = (s + 1 + (rng() % 2)) % 3;
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                    if (ns == 1) D2.add_arc(u, v);
                    else if (ns == 2) D2.add_arc(v, u);
                }
                D2.build_out2();
                int sc2 = score_fn(D2);
                double temp = 1.2 * pow(0.05, double(st) / steps);
                if (sc2 <= cur_sc || U(rng) < exp(double(cur_sc - sc2) / temp)) {
                    D = D2; cur_sc = sc2;
                    int g = count_good_verts(D);
                    if (g < best_g) { best_g = g; best_D = D; }
                    if (best_g == 0) break;
                }
            }
            if (best_g == 0) break;
        }
        cout << "n=" << n << " min good_verts=" << best_g << "\n";
        if (best_g == 0) {
            cout << "!!! EMPTY F_1^M(D) FOUND at n=" << n << " !!!\n";
            print_digraph(best_D);
            break;
        }
    }

    cout << "\n=== PART 2: Direct Min-Phi + Ratio-Guided SA for Bipartite KP-Break Special QKs ===\n";
    vector<pair<int,int>> bcfgs = {{4,3}, {4,4}, {6,3}, {6,4}, {6,5}, {8,3}, {8,4}};
    for (auto [nS, nT] : bcfgs) {
        int n = nS + nT;
        double best_phi = 1e9, best_val = 1e9;
        int indom_hits = 0;
        for (int run = 0; run < 20; run++) {
            bool digon = (run % 4 == 0);
            Digraph D(n);
            for (int i = 0; i < nS; i++) D.add_arc(i, (i + 1) % nS);
            for (int i = 0; i < nS; i += 2)
                for (int j = 1; j < nS; j += 2) {
                    if (j == (i + 1) % nS || i == (j + 1) % nS) continue;
                    double r = U(rng);
                    if (r < 0.25) D.add_arc(i, j); else if (r < 0.5) D.add_arc(j, i);
                }
            for (int i = nS; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if (U(rng) < 0.5) D.add_arc(i, j); else D.add_arc(j, i);
                    if (digon && U(rng) < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                }
            for (int i = 0; i < nS; i++)
                for (int j = nS; j < n; j++) {
                    double r = U(rng);
                    if (r < 0.35) D.add_arc(i, j); else if (r < 0.70) D.add_arc(j, i);
                }
            D.build_out2();
            auto fam = compute_bip_kp_special(D, nS);
            auto cur = eval_family(D, fam, rng, 8);
            double cur_obj = cur.min_phi + 0.02 * (cur.min_val - 0.5);
            int steps = 250;
            for (int st = 0; st < steps; st++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v || (u < nS && v < nS && ((u ^ v) & 1) == 0)) continue;
                if (u >= nS && v >= nS) {
                    int s = (((D2.out[u] >> v) & 1u) ? 1 : 0) | (((D2.out[v] >> u) & 1u) ? 2 : 0);
                    int ns = digon ? (1 + (rng() % 3)) : (s == 1 ? 2 : 1);
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                    if (ns & 1) D2.add_arc(u, v);
                    if (ns & 2) D2.add_arc(v, u);
                } else {
                    if (digon) { D2.out[u] ^= (1u << v); D2.in[v] ^= (1u << u); }
                    else {
                        int s = (((D2.out[u] >> v) & 1u) ? 1 : (((D2.out[v] >> u) & 1u) ? 2 : 0));
                        int ns = (s + 1 + (rng() % 2)) % 3;
                        D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                        D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                        if (ns == 1) D2.add_arc(u, v); else if (ns == 2) D2.add_arc(v, u);
                    }
                }
                D2.build_out2();
                auto fam2 = compute_bip_kp_special(D2, nS);
                auto r2 = eval_family(D2, fam2, rng, 8);
                if (is_indom_free(D2)) indom_hits++;
                if (r2.min_phi < best_phi) best_phi = r2.min_phi;
                if (r2.min_val < best_val) best_val = r2.min_val;
                if (r2.min_phi < -1e-4) {
                    cout << "BIP-KP-BREAK VIOLATION! nS=" << nS << " nT=" << nT
                         << " indom_free=" << is_indom_free(D2) << " |fam|=" << fam2.size()
                         << " phi=" << r2.min_phi << " val=" << r2.min_val
                         << " cov=" << r2.cov << " rhs=" << r2.rhs << "\n";
                    print_digraph(D2);
                    cout << "f: "; for (double x : r2.best_f) cout << fixed << setprecision(5) << x << " "; cout << "\n";
                    break;
                }
                double obj2 = r2.min_phi + 0.02 * (r2.min_val - 0.5);
                double temp = 0.02 * pow(0.02, double(st) / steps);
                if (obj2 < cur_obj || U(rng) < exp((cur_obj - obj2) / temp)) {
                    D = D2; cur_obj = obj2; fam = fam2; cur = r2;
                }
            }
            if (best_phi < -1e-4) break;
        }
        cout << "Bip-KP (" << nS << "," << nT << "): best_phi=" << best_phi << " best_val=" << best_val << " (indom_free seen=" << indom_hits << ")\n";
    }

    cout << "\n=== PART 3: Direct Min-Phi + Ratio-Guided SA for Q_maxBip(D) on 4-colorable (n=8..11) ===\n";
    for (int n = 8; n <= 11; n++) {
        double best_phi = 1e9, best_val = 1e9;
        for (int run = 0; run < 15; run++) {
            bool digon = (run % 4 == 0);
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = i % 4;
            Digraph D(n);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if (col[u] == col[v]) continue;
                    double r = U(rng);
                    if (digon) { if (U(rng) < 0.45) D.add_arc(u, v); if (U(rng) < 0.45) D.add_arc(v, u); }
                    else { if (r < 0.42) D.add_arc(u, v); else if (r < 0.84) D.add_arc(v, u); }
                }
            D.build_out2();
            auto fam = compute_Q_maxBip(D);
            auto cur = eval_family(D, fam, rng, 8);
            double cur_obj = cur.min_phi + 0.02 * (cur.min_val - 0.5);
            int steps = (n <= 10) ? 200 : 100;
            for (int st = 0; st < steps; st++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                if (digon) { D2.out[u] ^= (1u << v); D2.in[v] ^= (1u << u); }
                else {
                    int s = (((D2.out[u] >> v) & 1u) ? 1 : (((D2.out[v] >> u) & 1u) ? 2 : 0));
                    int ns = (s + 1 + (rng() % 2)) % 3;
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                    if (ns == 1) D2.add_arc(u, v); else if (ns == 2) D2.add_arc(v, u);
                }
                D2.build_out2();
                auto fam2 = compute_Q_maxBip(D2);
                auto r2 = eval_family(D2, fam2, rng, 8);
                if (r2.min_phi < best_phi) best_phi = r2.min_phi;
                if (r2.min_val < best_val) best_val = r2.min_val;
                if (r2.min_phi < -1e-4) {
                    cout << "Q_maxBip 4-COL VIOLATION! n=" << n << " digon=" << digon
                         << " |fam|=" << fam2.size() << " phi=" << r2.min_phi << " val=" << r2.min_val
                         << " cov=" << r2.cov << " rhs=" << r2.rhs << "\n";
                    print_digraph(D2);
                    cout << "f: "; for (double x : r2.best_f) cout << fixed << setprecision(5) << x << " "; cout << "\n";
                    break;
                }
                double obj2 = r2.min_phi + 0.02 * (r2.min_val - 0.5);
                double temp = 0.02 * pow(0.02, double(st) / steps);
                if (obj2 < cur_obj || U(rng) < exp((cur_obj - obj2) / temp)) {
                    D = D2; cur_obj = obj2; fam = fam2; cur = r2;
                }
            }
            if (best_phi < -1e-4) break;
        }
        cout << "4-col Q_maxBip n=" << n << ": best_phi=" << best_phi << " best_val=" << best_val << "\n";
    }
    return 0;
}
