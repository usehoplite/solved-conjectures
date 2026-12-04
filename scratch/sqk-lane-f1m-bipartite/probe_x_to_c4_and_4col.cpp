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

struct EvalRes { double min_phi, cov, rhs; vector<double> best_f; };

EvalRes eval_phi_strong(const Digraph& D, const vector<uint32_t>& fam, mt19937_64& rng, int restarts = 14) {
    int n = D.n, m = fam.size();
    if (m == 0) return {-1e9, 0.0, 1.0, vector<double>(n, 1.0/n)};
    vector<uint32_t> cov_mask(m);
    for (int i = 0; i < m; i++) {
        uint32_t c = fam[i];
        for (uint32_t q = fam[i]; q; q &= q - 1) c |= D.out[__builtin_ctz(q)];
        cov_mask[i] = c;
    }
    double best_phi = 1e9, best_cov = 1.0, best_rhs = 0.5;
    vector<double> best_f(n, 1.0/n);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int r = 0; r < restarts; r++) {
        vector<double> f(n, 0.0);
        if (r == 0) fill(f.begin(), f.end(), 1.0 / n);
        else {
            double s = 0;
            for (int j = 0; j < n; j++) {
                double x = -log(max(1e-12, U(rng)));
                if (r % 3 == 0 && U(rng) < 0.4) x = 0.0;
                f[j] = x; s += x;
            }
            if (s < 1e-12) { f[0] = 1.0; s = 1.0; }
            for (int j = 0; j < n; j++) f[j] /= s;
        }
        for (int it = 0; it < 160; it++) {
            int argmax = 0; double mx = -1;
            for (int i = 0; i < m; i++) {
                double s = 0;
                for (uint32_t c = cov_mask[i]; c; c &= c - 1) s += f[__builtin_ctz(c)];
                if (s > mx) { mx = s; argmax = i; }
            }
            double l2 = 0; for (double x : f) l2 += x * x;
            double rhs = 0.5 + 0.5 * l2, phi = mx - rhs;
            if (phi < best_phi) { best_phi = phi; best_cov = mx; best_rhs = rhs; best_f = f; }
            double step = 0.28 / sqrt(it + 1.0);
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
    return {best_phi, best_cov, best_rhs, best_f};
}

int main() {
    mt19937_64 rng(314159);
    uniform_real_distribution<double> U(0.0, 1.0);

    // PART 1: Fixed D[S] = (x -> C_4) [nS=5] and (x -> C_4, y -> C_4) [nS=6, sources on BOTH sides!]
    // Search over arcs between S and T and inside T (semicomplete) for ANY violation of Bip-KP Special QKs!
    cout << "=== PART 1: Fixed D[S] = source(s) -> C_4/C_6 (NO sink in D[S]!) ===\n";
    for (int cfg = 0; cfg < 3; cfg++) {
        int nS = (cfg == 0) ? 5 : ((cfg == 1) ? 6 : 7);
        int nT = 4;
        int n = nS + nT;
        double best_phi = 1e9;
        int indom_cnt = 0;
        for (int run = 0; run < 25; run++) {
            Digraph D(n);
            if (cfg == 0) { // 0->1->2->3->0, 4->0 (4 in odd side, 0 in even side)
                D.add_arc(0,1); D.add_arc(1,2); D.add_arc(2,3); D.add_arc(3,0); D.add_arc(4,0);
            } else if (cfg == 1) { // C_4 + 4->0 + 5->1 (sources on BOTH sides!)
                D.add_arc(0,1); D.add_arc(1,2); D.add_arc(2,3); D.add_arc(3,0);
                D.add_arc(4,0); D.add_arc(5,1);
            } else { // C_6 + 6->0
                for (int i = 0; i < 6; i++) D.add_arc(i, (i+1)%6);
                D.add_arc(6, 0);
            }
            for (int i = nS; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (U(rng) < 0.5) D.add_arc(i, j); else D.add_arc(j, i);
            for (int i = 0; i < nS; i++)
                for (int j = nS; j < n; j++) {
                    double r = U(rng);
                    if (r < 0.35) D.add_arc(i, j); else if (r < 0.70) D.add_arc(j, i);
                }
            D.build_out2();
            auto fam = compute_bip_kp_special(D, nS);
            auto cur = eval_phi_strong(D, fam, rng, 12);
            double cur_obj = cur.min_phi;
            for (int st = 0; st < 250; st++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v || (u < nS && v < nS)) continue; // keep fixed D[S]
                if (u >= nS && v >= nS) {
                    if ((D2.out[u] >> v) & 1u) { D2.out[u] &= ~(1u<<v); D2.in[v] &= ~(1u<<u); D2.add_arc(v, u); }
                    else { D2.out[v] &= ~(1u<<u); D2.in[u] &= ~(1u<<v); D2.add_arc(u, v); }
                } else {
                    int s = (((D2.out[u] >> v) & 1u) ? 1 : (((D2.out[v] >> u) & 1u) ? 2 : 0));
                    int ns = (s + 1 + (rng() % 2)) % 3;
                    D2.out[u] &= ~(1u<<v); D2.in[v] &= ~(1u<<u);
                    D2.out[v] &= ~(1u<<u); D2.in[u] &= ~(1u<<v);
                    if (ns == 1) D2.add_arc(u, v); else if (ns == 2) D2.add_arc(v, u);
                }
                D2.build_out2();
                if (is_indom_free(D2)) indom_cnt++;
                auto fam2 = compute_bip_kp_special(D2, nS);
                auto r2 = eval_phi_strong(D2, fam2, rng, 10);
                if (r2.min_phi < best_phi) best_phi = r2.min_phi;
                if (r2.min_phi < -1e-4) {
                    cout << "VIOLATION ON cfg=" << cfg << " indom_free=" << is_indom_free(D2)
                         << " |fam|=" << fam2.size() << " phi=" << r2.min_phi
                         << " cov=" << r2.cov << " rhs=" << r2.rhs << "\n";
                    for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) if ((D2.out[a] >> b) & 1u) cout << a << "->" << b << " ";
                    cout << "\nf: "; for (double x : r2.best_f) cout << x << " "; cout << "\n";
                    break;
                }
                double temp = 0.02 * pow(0.02, double(st) / 250.0);
                if (r2.min_phi < cur_obj || U(rng) < exp((cur_obj - r2.min_phi) / temp)) {
                    D = D2; cur_obj = r2.min_phi;
                }
            }
            if (best_phi < -1e-4) break;
        }
        cout << "cfg=" << cfg << " (nS=" << nS << ", nT=" << nT << "): best_phi=" << best_phi << " (indom_free seen=" << indom_cnt << ")\n";
    }

    // PART 2: Minimize |Q_maxBip(D)| on 4-colorable digraphs with delta^- >= 2 (n=8..11)
    cout << "\n=== PART 2: Minimize |Q_maxBip(D)| on 4-colorable with delta^- >= 2 (n=8..11) ===\n";
    for (int n = 8; n <= 11; n++) {
        int min_sz = 1e9;
        double best_phi = 1e9;
        for (int run = 0; run < 15; run++) {
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = i % 4;
            Digraph D(n);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if (col[u] == col[v]) continue;
                    double r = U(rng);
                    if (r < 0.45) D.add_arc(u, v); else if (r < 0.90) D.add_arc(v, u);
                }
            D.build_out2();
            auto score_fn = [&](const Digraph& G, int sz) {
                int pen = 0;
                for (int v = 0; v < G.n; v++) if (__builtin_popcount(G.in[v]) < 2) pen += 4;
                return sz + pen;
            };
            int cur_sz = compute_Q_maxBip(D).size();
            int cur_sc = score_fn(D, cur_sz);
            int steps = (n <= 10) ? 250 : 120;
            for (int st = 0; st < steps; st++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                int s = (((D2.out[u] >> v) & 1u) ? 1 : (((D2.out[v] >> u) & 1u) ? 2 : 0));
                int ns = (s + 1 + (rng() % 2)) % 3;
                D2.out[u] &= ~(1u<<v); D2.in[v] &= ~(1u<<u);
                D2.out[v] &= ~(1u<<u); D2.in[u] &= ~(1u<<v);
                if (ns == 1) D2.add_arc(u, v); else if (ns == 2) D2.add_arc(v, u);
                D2.build_out2();
                auto fam2 = compute_Q_maxBip(D2);
                int sz2 = fam2.size();
                bool d2 = true;
                for (int x = 0; x < n; x++) if (__builtin_popcount(D2.in[x]) < 2) { d2 = false; break; }
                if (d2 && sz2 < min_sz) min_sz = sz2;
                if (sz2 == 0) {
                    cout << "EMPTY Q_maxBip(D) FOUND on 4-colorable n=" << n << " (delta^- >= 2: " << d2 << ")!!\n";
                    for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) if ((D2.out[a] >> b) & 1u) cout << a << "->" << b << " ";
                    cout << "\n";
                    break;
                }
                if (d2 && sz2 <= 4) {
                    auto r2 = eval_phi_strong(D2, fam2, rng, 14);
                    if (r2.min_phi < best_phi) best_phi = r2.min_phi;
                    if (r2.min_phi < -1e-4) {
                        cout << "Q_maxBip VIOLATION (delta^->=2)! n=" << n << " |fam|=" << sz2
                             << " phi=" << r2.min_phi << " cov=" << r2.cov << " rhs=" << r2.rhs << "\n";
                        for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) if ((D2.out[a] >> b) & 1u) cout << a << "->" << b << " ";
                        cout << "\nf: "; for (double x : r2.best_f) cout << x << " "; cout << "\n";
                        break;
                    }
                }
                int sc2 = score_fn(D2, sz2);
                double temp = 1.0 * pow(0.05, double(st) / steps);
                if (sc2 <= cur_sc || U(rng) < exp(double(cur_sc - sc2) / temp)) {
                    D = D2; cur_sc = sc2;
                }
            }
            if (min_sz == 0 || best_phi < -1e-4) break;
        }
        cout << "4-col (delta^->=2) n=" << n << ": min |Q_maxBip|=" << min_sz << " best_phi=" << best_phi << "\n";
    }
    return 0;
}
