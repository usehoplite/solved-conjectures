#include <bits/stdc++.h>
using namespace std;

struct LPSolver {
    int m, n;
    vector<int> B, N;
    vector<vector<double>> D;

    LPSolver(const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c)
        : m((int)b.size()), n((int)c.size()), B(m), N(n + 1), D(m + 2, vector<double>(n + 2, 0.0)) {
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < n; j++) D[i][j] = A[i][j];
            B[i] = n + i;
            D[i][n] = -1.0;
            D[i][n + 1] = b[i];
        }
        for (int j = 0; j < n; j++) {
            N[j] = j;
            D[m][j] = -c[j];
        }
        N[n] = -1;
        D[m + 1][n] = 1.0;
    }

    void pivot(int r, int s) {
        double inv = 1.0 / D[r][s];
        for (int i = 0; i < m + 2; i++) if (i != r && fabs(D[i][s]) > 1e-12) {
            double factor = D[i][s] * inv;
            for (int j = 0; j < n + 2; j++) if (j != s)
                D[i][j] -= factor * D[r][j];
        }
        for (int j = 0; j < n + 2; j++) if (j != s) D[r][j] *= inv;
        for (int i = 0; i < m + 2; i++) if (i != r) D[i][s] *= -inv;
        D[r][s] = inv;
        swap(B[r], N[s]);
    }

    bool simplex(int phase) {
        int x = (phase == 1) ? m + 1 : m;
        while (true) {
            int s = -1;
            for (int j = 0; j <= n; j++) {
                if (phase == 2 && N[j] == -1) continue;
                if (s == -1 || D[x][j] < D[x][s] - 1e-11 || (fabs(D[x][j] - D[x][s]) <= 1e-11 && N[j] < N[s]))
                    s = j;
            }
            if (D[x][s] >= -1e-11) return true;
            int r = -1;
            for (int i = 0; i < m; i++) {
                if (D[i][s] <= 1e-11) continue;
                if (r == -1 || D[i][n + 1] / D[i][s] < D[r][n + 1] / D[r][s] - 1e-11 ||
                    (fabs(D[i][n + 1] / D[i][s] - D[r][n + 1] / D[r][s]) <= 1e-11 && B[i] < B[r]))
                    r = i;
            }
            if (r == -1) return false;
            pivot(r, s);
        }
    }

    double solve(vector<double>& x) {
        int r = 0;
        for (int i = 1; i < m; i++) if (D[i][n + 1] < D[r][n + 1]) r = i;
        if (D[r][n + 1] < -1e-11) {
            pivot(r, n);
            if (!simplex(1) || D[m + 1][n + 1] < -1e-9) return -1e18;
            for (int i = 0; i < m; i++) if (B[i] == -1) {
                int s = -1;
                for (int j = 0; j <= n; j++)
                    if (s == -1 || D[i][j] < D[i][s] - 1e-11 || (fabs(D[i][j] - D[i][s]) <= 1e-11 && N[j] < N[s]))
                        s = j;
                pivot(i, s);
            }
        }
        if (!simplex(2)) return 1e18;
        x.assign(n, 0.0);
        for (int i = 0; i < m; i++) if (B[i] < n) x[B[i]] = D[i][n + 1];
        return D[m][n + 1];
    }
};

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    uint32_t out_nb(uint32_t S) const {
        uint32_t res = 0, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); res |= out[u]; tmp &= tmp - 1; }
        return res;
    }
};

void enum_qks_rec(const Digraph& D, uint32_t Vmask, uint32_t avail, uint32_t curQ, uint32_t dom1, vector<uint32_t>& outQ) {
    uint32_t dom2 = dom1 | (D.out_nb(dom1) & Vmask);
    if (dom2 == Vmask) {
        outQ.push_back(curQ);
    }
    if (avail == 0) return;
    uint32_t uncov2 = Vmask & ~dom2;
    if (uncov2) {
        uint32_t reach1 = avail | (D.out_nb(avail) & Vmask);
        uint32_t reach2 = reach1 | (D.out_nb(reach1) & Vmask);
        if ((uncov2 & ~reach2) != 0) return;
    }
    int v = __builtin_ctz(avail);
    uint32_t next_avail = avail & ~(1u << v);
    uint32_t v_block = (1u << v) | D.out[v] | D.in[v];
    enum_qks_rec(D, Vmask, next_avail & ~v_block, curQ | (1u << v), dom1 | (1u << v) | (D.out[v] & Vmask), outQ);
    enum_qks_rec(D, Vmask, next_avail, curQ, dom1, outQ);
}

vector<uint32_t> get_all_qks(const Digraph& D, uint32_t Vmask) {
    vector<uint32_t> res;
    if (Vmask == 0) { res.push_back(0); return res; }
    enum_qks_rec(D, Vmask, Vmask, 0, 0, res);
    return res;
}

double val_of_family(const Digraph& D, const vector<uint32_t>& fam) {
    int n = D.n;
    vector<uint32_t> covs;
    covs.reserve(fam.size());
    for (uint32_t Q : fam) covs.push_back(Q | D.out_nb(Q));
    sort(covs.begin(), covs.end());
    covs.erase(unique(covs.begin(), covs.end()), covs.end());
    vector<uint32_t> mc;
    for (size_t i = 0; i < covs.size(); i++) {
        bool sub = false;
        for (size_t j = 0; j < covs.size(); j++) {
            if (i != j && (covs[i] & covs[j]) == covs[i]) { sub = true; break; }
        }
        if (!sub) mc.push_back(covs[i]);
    }
    int m = 2 + (int)mc.size();
    vector<vector<double>> A(m, vector<double>(n + 1, 0.0));
    vector<double> b(m, 0.0), c(n + 1, 0.0);
    c[n] = -1.0;
    for (int j = 0; j < n; j++) { A[0][j] = 1.0; A[1][j] = -1.0; }
    b[0] = 1.0; b[1] = -1.0;
    for (size_t idx = 0; idx < mc.size(); idx++) {
        for (int j = 0; j < n; j++) if ((mc[idx] >> j) & 1) A[2 + idx][j] = 1.0;
        A[2 + idx][n] = -1.0;
        b[2 + idx] = 0.0;
    }
    LPSolver lp(A, b, c);
    vector<double> x;
    double neg_v = lp.solve(x);
    return -neg_v;
}

vector<uint32_t> get_Q1(const Digraph& D) {
    uint32_t all = (1u << D.n) - 1;
    vector<uint32_t> q1;
    for (int v = 0; v < D.n; v++) {
        uint32_t H = all & ~((1u << v) | D.out[v]);
        auto qhs = get_all_qks(D, H);
        for (uint32_t qh : qhs) {
            if (D.out_nb(qh) & (1u << v)) q1.push_back(qh);
            else q1.push_back(qh | (1u << v));
        }
    }
    sort(q1.begin(), q1.end());
    q1.erase(unique(q1.begin(), q1.end()), q1.end());
    return q1;
}

pair<int, vector<pair<int,int>>> mycielski(int n, const vector<pair<int,int>>& edges) {
    vector<pair<int,int>> ne = edges;
    for (auto [u, v] : edges) {
        ne.push_back({u, n + v});
        ne.push_back({v, n + u});
    }
    int apex = 2 * n;
    for (int i = 0; i < n; i++) ne.push_back({apex, n + i});
    return {2 * n + 1, ne};
}

bool test_large_exp(const Digraph& D, mt19937& rng, double& out_eps_acyc, double& out_eps_bip) {
    int n = D.n;
    auto add_set = [&](vector<uint32_t>& active, vector<double>& f, bool bip_mode) -> pair<double, uint32_t> {
        double best_diff = 1e9;
        uint32_t best_S = 0;
        vector<int> order(n);
        iota(order.begin(), order.end(), 0);
        for (int trial = 0; trial < 80; trial++) {
            if (trial == 0) {
                sort(order.begin(), order.end(), [&](int a, int b) { return f[a] > f[b]; });
            } else {
                shuffle(order.begin(), order.end(), rng);
            }
            if (!bip_mode) {
                uint32_t S = 0;
                for (int u : order) {
                    uint32_t cand = S | (1u << u);
                    uint32_t rem = cand;
                    while (rem) {
                        uint32_t src = 0, tmp = rem;
                        while (tmp) { int w = __builtin_ctz(tmp); if ((D.in[w] & rem) == 0) src |= (1u << w); tmp &= tmp - 1; }
                        if (!src) break;
                        rem &= ~src;
                    }
                    if (rem == 0) S = cand;
                }
                uint32_t B = D.out_nb(S) & ~S;
                double diff = 0.0;
                for (int v = 0; v < n; v++) {
                    if ((B >> v) & 1) diff += f[v];
                    else if ((S >> v) & 1) diff -= f[v];
                }
                if (diff < best_diff) { best_diff = diff; best_S = S; }
            } else {
                uint32_t L = 0, R = 0;
                for (int u : order) {
                    uint32_t nb = D.out[u] | D.in[u];
                    bool okL = (nb & L) == 0;
                    bool okR = (nb & R) == 0;
                    if (okL && okR) {
                        if (rng() & 1) L |= (1u << u); else R |= (1u << u);
                    } else if (okL) L |= (1u << u);
                    else if (okR) R |= (1u << u);
                }
                uint32_t S = L | R;
                uint32_t B = D.out_nb(S) & ~S;
                double diff = 0.0;
                for (int v = 0; v < n; v++) {
                    if ((B >> v) & 1) diff += f[v];
                    else if ((S >> v) & 1) diff -= f[v];
                }
                if (diff < best_diff) { best_diff = diff; best_S = S; }
            }
        }
        return {best_diff, best_S};
    };

    auto run_cp = [&](bool bip_mode) -> double {
        vector<uint32_t> active;
        unordered_set<uint32_t> seen;
        for (int v = 0; v < n; v++) { active.push_back(1u << v); seen.insert(1u << v); }
        double eps = 1.0;
        vector<double> f(n, 1.0 / n);
        for (int iter = 0; iter < 120; iter++) {
            int m = 2 + (int)active.size();
            vector<vector<double>> A(m, vector<double>(n + 1, 0.0));
            vector<double> b(m, 0.0), c(n + 1, 0.0);
            c[n] = 1.0;
            for (int j = 0; j < n; j++) { A[0][j] = 1.0; A[1][j] = -1.0; }
            b[0] = 1.0; b[1] = -1.0;
            for (size_t idx = 0; idx < active.size(); idx++) {
                uint32_t S = active[idx], B = D.out_nb(S) & ~S;
                for (int v = 0; v < n; v++) {
                    if ((S >> v) & 1) A[2 + idx][v] = 1.0;
                    else if ((B >> v) & 1) A[2 + idx][v] = -1.0;
                }
                A[2 + idx][n] = 1.0; b[2 + idx] = 1.0;
            }
            LPSolver lp(A, b, c);
            vector<double> x;
            double val = lp.solve(x);
            eps = val - 1.0;
            if (eps <= 1e-6) return eps;
            for (int j = 0; j < n; j++) f[j] = x[j];
            auto [diff, S] = add_set(active, f, bip_mode);
            if (diff < eps - 1e-6 && !seen.count(S)) {
                active.push_back(S);
                seen.insert(S);
            } else break;
        }
        return eps;
    };

    out_eps_acyc = run_cp(false);
    out_eps_bip = run_cp(true);
    return true;
}

int main() {
    cout << fixed << setprecision(6);

    cout << "=== Testing Singleton-Reduction QK family Q_1(D) ===" << endl;
    auto paley = [](int p) {
        Digraph D(p);
        vector<bool> qr(p, false);
        for (int x = 1; x < p; x++) qr[(x * x) % p] = true;
        for (int i = 0; i < p; i++)
            for (int s = 1; s < p; s++)
                if (qr[s]) D.add_arc(i, (i + s) % p);
        return D;
    };
    auto circulant = [](int n, vector<int> S) {
        Digraph D(n);
        for (int i = 0; i < n; i++) for (int s : S) D.add_arc(i, (i + s) % n);
        return D;
    };

    vector<pair<string, Digraph>> tests = {
        {"C3", circulant(3, {1})},
        {"C5", circulant(5, {1})},
        {"CyclicT_5", circulant(5, {1, 2})},
        {"Paley_7", paley(7)},
        {"CyclicT_7", circulant(7, {1, 2, 3})},
        {"C7(1,2)", circulant(7, {1, 2})},
        {"C8(1,2,3)", circulant(8, {1, 2, 3})},
        {"C9(1,4)", circulant(9, {1, 4})},
        {"Paley_11", paley(11)},
    };
    for (auto& [name, D] : tests) {
        auto allq = get_all_qks(D, (1u << D.n) - 1);
        auto q1 = get_Q1(D);
        double v_all = val_of_family(D, allq);
        double v_q1 = val_of_family(D, q1);
        cout << setw(12) << name << " |Q|=" << setw(4) << allq.size() << " val(Q)=" << v_all
             << "  |Q1|=" << setw(4) << q1.size() << " val(Q1)=" << v_q1 << endl;
    }

    mt19937 rng(2026);
    for (int n = 6; n <= 8; n++) {
        double min_vq1 = 1.0;
        int fail = 0;
        int trials = (n <= 7) ? 1000 : 300;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            double p = 0.25 + 0.65 * (t % 10) / 10.0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (uniform_real_distribution<double>(0,1)(rng) < p) {
                        if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                    }
            auto q1 = get_Q1(D);
            double vq1 = val_of_family(D, q1);
            if (vq1 < min_vq1) min_vq1 = vq1;
            if (vq1 < 0.5 - 1e-6) fail++;
        }
        cout << "Random oriented n=" << n << " (" << trials << " trials): min val(Q1)=" << min_vq1
             << "  failures (<0.5)=" << fail << endl;
    }

    cout << "\n=== Testing chi=5 Triangle-Free Mycielskian of Grotzsch (n=23) ===" << endl;
    vector<pair<int,int>> c5 = {{0,1},{1,2},{2,3},{3,4},{4,0}};
    auto [ng, eg] = mycielski(5, c5);
    auto [nm, em] = mycielski(ng, eg);
    double max_ea = -1e9, max_eb = -1e9;
    int pos_a = 0, pos_b = 0;
    for (int t = 0; t < 100; t++) {
        Digraph D(nm);
        for (auto [u, v] : em) {
            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
        }
        double ea, eb;
        test_large_exp(D, rng, ea, eb);
        if (ea > max_ea) max_ea = ea;
        if (eb > max_eb) max_eb = eb;
        if (ea > 1e-6) pos_a++;
        if (eb > 1e-6) pos_b++;
    }
    cout << "M(Grotzsch) n=" << nm << " (100 random orientations): max eps_acyc=" << max_ea
         << " (pos=" << pos_a << "), max eps_bip=" << max_eb << " (pos=" << pos_b << ")" << endl;

    cout << "\n=== Testing Kneser Graph KG(7,2) (n=21, chi=5) ===" << endl;
    vector<pair<int,int>> verts;
    for (int i = 0; i < 7; i++) for (int j = i + 1; j < 7; j++) verts.push_back({i, j});
    vector<pair<int,int>> ekg;
    for (int a = 0; a < 21; a++)
        for (int b = a + 1; b < 21; b++)
            if (verts[a].first != verts[b].first && verts[a].first != verts[b].second &&
                verts[a].second != verts[b].first && verts[a].second != verts[b].second)
                ekg.push_back({a, b});
    max_ea = -1e9; max_eb = -1e9; pos_a = 0; pos_b = 0;
    for (int t = 0; t < 100; t++) {
        Digraph D(21);
        for (auto [u, v] : ekg) {
            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
        }
        double ea, eb;
        test_large_exp(D, rng, ea, eb);
        if (ea > max_ea) max_ea = ea;
        if (eb > max_eb) max_eb = eb;
        if (ea > 1e-6) pos_a++;
        if (eb > 1e-6) pos_b++;
    }
    cout << "KG(7,2) n=21 (100 random orientations): max eps_acyc=" << max_ea
         << " (pos=" << pos_a << "), max eps_bip=" << max_eb << " (pos=" << pos_b << ")" << endl;

    return 0;
}
