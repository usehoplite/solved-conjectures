#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    uint32_t nonadj(int v) const {
        uint32_t all = (1u << n) - 1;
        return all & ~(out[v] | in[v] | (1u << v));
    }
    bool is_alpha2() const {
        // No independent set of size 3: for every v, M(v) is semicomplete
        for (int v = 0; v < n; v++) {
            uint32_t m = nonadj(v);
            for (int u = 0; u < n; u++) if (m & (1u << u)) {
                uint32_t rest = m & ~(1u << u);
                if (rest & ~(out[u] | in[u])) return false;
            }
        }
        return true;
    }
    bool is_qk(uint32_t mask) const {
        // Check independent
        for (int u = 0; u < n; u++) if (mask & (1u << u)) {
            if (out[u] & mask) return false;
        }
        // Check 2-domination
        uint32_t d1 = mask;
        for (int u = 0; u < n; u++) if (mask & (1u << u)) d1 |= out[u];
        uint32_t d2 = d1;
        for (int u = 0; u < n; u++) if (d1 & (1u << u)) d2 |= out[u];
        return d2 == ((1u << n) - 1);
    }
    uint32_t nplus_closed(uint32_t mask) const {
        uint32_t res = mask;
        for (int u = 0; u < n; u++) if (mask & (1u << u)) res |= out[u];
        return res;
    }
    vector<uint32_t> all_qks_alpha2() const {
        vector<uint32_t> qks;
        // Size 1
        for (int v = 0; v < n; v++) {
            uint32_t m = 1u << v;
            if (is_qk(m)) qks.push_back(m);
        }
        // Size 2
        for (int u = 0; u < n; u++) {
            uint32_t mu = nonadj(u);
            for (int v = u + 1; v < n; v++) if (mu & (1u << v)) {
                uint32_t m = (1u << u) | (1u << v);
                if (is_qk(m)) qks.push_back(m);
            }
        }
        return qks;
    }
    vector<uint32_t> f1m_alpha2() const {
        // For alpha(D)<=2, D[M(v)] is semicomplete, so Q(D[M(v)]) = { {u} : u is a king of D[M(v)] } (or {empty} if M(v)=0)
        set<uint32_t> res;
        for (int v = 0; v < n; v++) {
            uint32_t mv = nonadj(v);
            if (mv == 0) {
                if (is_qk(1u << v)) res.insert(1u << v);
            } else {
                for (int u = 0; u < n; u++) if (mv & (1u << u)) {
                    // Check if u is king of D[mv]
                    uint32_t d1 = (1u << u) | (out[u] & mv);
                    uint32_t d2 = d1;
                    for (int x = 0; x < n; x++) if (d1 & (1u << x)) d2 |= (out[x] & mv);
                    if (d2 == mv) {
                        uint32_t q = (1u << v) | (1u << u);
                        if (is_qk(q)) res.insert(q);
                    }
                }
            }
        }
        return vector<uint32_t>(res.begin(), res.end());
    }
};

// Compute min Psi over f in Delta(V) via projected subgradient + restarts
pair<double, vector<double>> min_psi(int n, const vector<uint32_t>& covs, mt19937& rng, int restarts = 12, int iters = 250) {
    if (covs.empty()) return {-1e9, vector<double>(n, 1.0 / n)};
    double best_psi = 1e9;
    vector<double> best_f(n, 1.0 / n);

    auto project_simplex = [&](vector<double>& x) {
        vector<double> u = x;
        sort(u.rbegin(), u.rend());
        double cssv = 0, rho = -1;
        for (int i = 0; i < n; i++) {
            cssv += u[i];
            double t = (cssv - 1.0) / (i + 1);
            if (u[i] - t > 0) rho = t;
        }
        for (int i = 0; i < n; i++) x[i] = max(0.0, x[i] - rho);
    };

    for (int r = 0; r < restarts; r++) {
        vector<double> f(n);
        if (r == 0) {
            fill(f.begin(), f.end(), 1.0 / n);
        } else {
            exponential_distribution<double> expd(1.0);
            double s = 0;
            for (int i = 0; i < n; i++) { f[i] = expd(rng); s += f[i]; }
            for (int i = 0; i < n; i++) f[i] /= s;
        }
        for (int it = 0; it < iters; it++) {
            double l2 = 0;
            for (double v : f) l2 += v * v;
            if (1.0 - l2 < 1e-6) break;
            double mx = -1;
            uint32_t best_c = 0;
            for (uint32_t c : covs) {
                double s = 0;
                for (int i = 0; i < n; i++) if (c & (1u << i)) s += f[i];
                if (s > mx) { mx = s; best_c = c; }
            }
            double phi = mx - 0.5 - 0.5 * l2;
            double psi = phi / (1.0 - l2);
            if (psi < best_psi) {
                best_psi = psi;
                best_f = f;
            }
            // subgradient of phi w.r.t. f_i: 1_{i in best_c} - f_i
            double lr = 0.25 / sqrt(it + 1.0);
            for (int i = 0; i < n; i++) {
                double g = ((best_c & (1u << i)) ? 1.0 : 0.0) - f[i];
                f[i] -= lr * g;
            }
            project_simplex(f);
        }
    }
    return {best_psi, best_f};
}

Digraph random_alpha2(int n, bool allow_digons, mt19937& rng) {
    // Start with random complement graph having no triangle (triangle-free G_bar => alpha(G) <= 2)
    // Build maximal or random triangle-free non-edge set
    Digraph D(n);
    vector<vector<int>> nonedge(n, vector<int>(n, 0));
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    double p_non = uniform_real_distribution<double>(0.2, 0.9)(rng);
    for (auto [u, v] : pairs) {
        bool makes_tri = false;
        for (int w = 0; w < n; w++) if (nonedge[u][w] && nonedge[v][w]) { makes_tri = true; break; }
        if (!makes_tri && uniform_real_distribution<double>(0, 1)(rng) < p_non) {
            nonedge[u][v] = nonedge[v][u] = 1;
        }
    }
    double p_digon = allow_digons ? uniform_real_distribution<double>(0.0, 0.3)(rng) : 0.0;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (!nonedge[i][j]) {
        double r = uniform_real_distribution<double>(0, 1)(rng);
        if (r < p_digon) { D.add_arc(i, j); D.add_arc(j, i); }
        else if (uniform_int_distribution<int>(0, 1)(rng)) D.add_arc(i, j);
        else D.add_arc(j, i);
    }
    return D;
}

int main() {
    mt19937 rng(42);
    int total_tested = 0;
    int q_viol = 0, f1m_viol = 0, f1m_empty = 0, f1m_strict = 0;
    int lex_not_qk = 0, ind_exceeds_qk = 0;
    double min_q_psi = 1e9, min_f1m_psi = 1e9;

    for (int n : {6, 7, 8, 9, 10, 11, 12}) {
        int trials = (n <= 10) ? 400 : 200;
        for (int t = 0; t < trials; t++) {
            Digraph D = random_alpha2(n, (t % 3 == 0), rng);
            assert(D.is_alpha2());
            total_tested++;

            auto qks = D.all_qks_alpha2();
            auto f1m = D.f1m_alpha2();
            if (f1m.empty()) {
                f1m_empty++;
                cout << "FOUND EMPTY F1M ON ALPHA=2! n=" << n << "\n";
            }
            if (f1m.size() < qks.size()) f1m_strict++;

            vector<uint32_t> qcovs, fcovs;
            for (uint32_t q : qks) qcovs.push_back(D.nplus_closed(q));
            for (uint32_t q : f1m) fcovs.push_back(D.nplus_closed(q));

            auto [qpsi, qf] = min_psi(n, qcovs, rng, 8, 150);
            auto [fpsi, ff] = min_psi(n, fcovs, rng, 8, 150);
            if (qpsi < min_q_psi) min_q_psi = qpsi;
            if (fpsi < min_f1m_psi) min_f1m_psi = fpsi;
            if (qpsi < -1e-4) {
                q_viol++;
                cout << "Q(D) VIOLATION on alpha=2! n=" << n << " psi=" << qpsi << "\n";
            }
            if (fpsi < -1e-4) {
                f1m_viol++;
                cout << "F1M(D) VIOLATION on alpha=2! n=" << n << " psi=" << fpsi << "\n";
            }

            // Check if max_{I in I(D)} f(N^+[I]) > max_{Q in Q(D)} f(N^+[Q]) on uniform f and qf
            vector<uint32_t> inds;
            for (int v = 0; v < n; v++) inds.push_back(1u << v);
            for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++)
                if (D.nonadj(u) & (1u << v)) inds.push_back((1u << u) | (1u << v));
            double mx_ind = -1, mx_qk = -1;
            uint32_t best_i = 0;
            for (uint32_t m : inds) {
                uint32_t c = D.nplus_closed(m);
                double s = 0;
                for (int i = 0; i < n; i++) if (c & (1u << i)) s += qf[i];
                if (s > mx_ind + 1e-12) { mx_ind = s; best_i = m; }
            }
            for (uint32_t c : qcovs) {
                double s = 0;
                for (int i = 0; i < n; i++) if (c & (1u << i)) s += qf[i];
                if (s > mx_qk) mx_qk = s;
            }
            if (mx_ind > mx_qk + 1e-6) ind_exceeds_qk++;
            if (!D.is_qk(best_i)) lex_not_qk++;
        }
    }

    cout << "=== Random alpha(D)<=2 sweep (n=6..12) ===\n";
    cout << "total_tested=" << total_tested << "\n";
    cout << "q_viol=" << q_viol << " min_q_psi=" << min_q_psi << "\n";
    cout << "f1m_viol=" << f1m_viol << " min_f1m_psi=" << min_f1m_psi << "\n";
    cout << "f1m_empty=" << f1m_empty << " f1m_strict=" << f1m_strict << "\n";
    cout << "lex_not_qk=" << lex_not_qk << " ind_exceeds_qk=" << ind_exceeds_qk << "\n";

    // Targeted SA on alpha(D)<=2 to minimize Psi for Q(D) and F1M(D)
    cout << "\n=== Targeted SA on alpha(D)<=2 (n=8..13) ===\n";
    for (int n : {8, 9, 10, 11, 12, 13}) {
        double best_q = 1e9, best_f1m = 1e9;
        int min_f1m_sz = 1e9;
        for (int rep = 0; rep < 15; rep++) {
            Digraph D = random_alpha2(n, false, rng);
            auto eval = [&](const Digraph& G) -> tuple<double, double, int> {
                auto qks = G.all_qks_alpha2();
                auto f1m = G.f1m_alpha2();
                vector<uint32_t> qcovs, fcovs;
                for (uint32_t q : qks) qcovs.push_back(G.nplus_closed(q));
                for (uint32_t q : f1m) fcovs.push_back(G.nplus_closed(q));
                double qp = min_psi(n, qcovs, rng, 5, 100).first;
                double fp = min_psi(n, fcovs, rng, 5, 100).first;
                return {qp, fp, (int)f1m.size()};
            };
            auto [cur_q, cur_f, cur_sz] = eval(D);
            for (int step = 0; step < 120; step++) {
                Digraph E = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int act = rng() % 3;
                if (act == 0) { // flip arc direction if adjacent
                    if (E.out[u] & (1u << v)) { E.rem_arc(u, v); E.add_arc(v, u); }
                    else if (E.out[v] & (1u << u)) { E.rem_arc(v, u); E.add_arc(u, v); }
                    else E.add_arc(u, v);
                } else if (act == 1) { // remove arc (check alpha<=2)
                    E.rem_arc(u, v); E.rem_arc(v, u);
                    if (!E.is_alpha2()) continue;
                } else { // add arc
                    E.rem_arc(v, u); E.add_arc(u, v);
                }
                auto [nq, nf, nsz] = eval(E);
                double cur_obj = (rep % 2 == 0) ? cur_f : cur_q;
                double new_obj = (rep % 2 == 0) ? nf : nq;
                double T = 0.02 * (1.0 - (double)step / 120.0) + 1e-4;
                if (new_obj < cur_obj || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_obj - new_obj) / T)) {
                    D = E; cur_q = nq; cur_f = nf; cur_sz = nsz;
                }
                best_q = min(best_q, cur_q);
                best_f1m = min(best_f1m, cur_f);
                min_f1m_sz = min(min_f1m_sz, cur_sz);
                if (cur_f < -1e-4) {
                    cout << "SA FOUND F1M VIOLATION on alpha=2! n=" << n << " fpsi=" << cur_f << " qpsi=" << cur_q << "\n";
                    for (int i = 0; i < n; i++) {
                        cout << "  " << i << ":";
                        for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                        cout << "\n";
                    }
                    return 0;
                }
            }
        }
        cout << "n=" << n << " best_q_psi=" << best_q << " best_f1m_psi=" << best_f1m << " min_f1m_sz=" << min_f1m_sz << "\n";
    }
    return 0;
}
