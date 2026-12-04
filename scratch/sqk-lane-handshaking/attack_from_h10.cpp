#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_edge(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem_edge(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_edge(int u, int v) const { return (out[u] >> v) & 1u; }
    u32 closed_out(u32 mask) const {
        u32 res = mask, m = mask;
        while (m) { int u = __builtin_ctz(m); res |= out[u]; m &= m - 1; }
        return res;
    }
    vector<pair<u32, u32>> maximal_qks() const {
        u32 all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        vector<u32> adj(n);
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i];
        vector<pair<u32, u32>> raw;
        function<void(int, u32, u32, u32)> dfs = [&](int start, u32 Q, u32 forbid, u32 N1) {
            if (Q != 0 && closed_out(N1) == all_mask) raw.push_back({N1, Q});
            for (int v = start; v < n; ++v) {
                if ((forbid >> v) & 1u) continue;
                dfs(v + 1, Q | (1u << v), forbid | adj[v] | (1u << v), N1 | (1u << v) | out[v]);
            }
        };
        dfs(0, 0, 0, 0);
        sort(raw.begin(), raw.end(), [](const auto& a, const auto& b) {
            int pa = __builtin_popcount(a.first), pb = __builtin_popcount(b.first);
            if (pa != pb) return pa > pb;
            return a.first > b.first;
        });
        vector<pair<u32, u32>> res;
        for (auto& p : raw) {
            bool dom = false;
            for (auto& q : res) if ((p.first & q.first) == p.first) { dom = true; break; }
            if (!dom) res.push_back(p);
        }
        return res;
    }
};

bool solve_dh(int n, const vector<pair<u32, u32>>& qks, vector<int>& assign) {
    int m = (int)qks.size();
    vector<vector<int>> dom(n);
    for (int x = 0; x < n; ++x) {
        for (int i = 0; i < m; ++i) if ((qks[i].first >> x) & 1u) dom[x].push_back(i);
        if (dom[x].empty()) return false;
    }
    assign.assign(n, -1);
    vector<int> assigned(n, 0);
    function<bool(int, vector<vector<int>>&)> bt = [&](int depth, vector<vector<int>>& cur) -> bool {
        if (depth == n) return true;
        int bx = -1; size_t bsz = 1e9;
        for (int x = 0; x < n; ++x) if (!assigned[x]) {
            if (cur[x].empty()) return false;
            if (cur[x].size() < bsz) { bsz = cur[x].size(); bx = x; }
        }
        assigned[bx] = 1;
        for (int qi : cur[bx]) {
            assign[bx] = qi;
            u32 cov = qks[qi].first;
            vector<vector<int>> nxt = cur;
            bool ok = true;
            for (int y = 0; y < n; ++y) {
                if (assigned[y] || ((cov >> y) & 1u)) continue;
                vector<int> f;
                for (int qj : nxt[y]) if ((qks[qj].first >> bx) & 1u) f.push_back(qj);
                if (f.empty()) { ok = false; break; }
                nxt[y] = move(f);
            }
            if (ok && bt(depth + 1, nxt)) return true;
        }
        assigned[bx] = 0; assign[bx] = -1;
        return false;
    };
    return bt(0, dom);
}

pair<double, double> solve_fh_mwu(int n, const vector<pair<u32, u32>>& qks, int T = 600) {
    int m = (int)qks.size();
    vector<vector<int>> C(n);
    for (int x = 0; x < n; ++x) {
        for (int i = 0; i < m; ++i) if ((qks[i].first >> x) & 1u) C[x].push_back(i);
        if (C[x].empty()) return {0.0, 0.0};
    }
    int P = n * (n - 1) / 2;
    vector<pair<int,int>> pairs;
    pairs.reserve(P);
    vector<vector<int>> pid(n, vector<int>(n, -1));
    for (int x = 0; x < n; ++x)
        for (int y = x + 1; y < n; ++y) {
            pid[x][y] = pid[y][x] = (int)pairs.size();
            pairs.push_back({x, y});
        }
    vector<double> W(P, 1.0 / P), avg_cov(P, 0.0);
    double best_ub = 1e9;
    double eta = sqrt(2.0 * log((double)P + 1.0) / T);
    for (int it = 0; it < T; ++it) {
        vector<int> br(n);
        double dual_val = 0.0;
        for (int x = 0; x < n; ++x) {
            int bq = C[x][0]; double bs = -1.0;
            for (int qi : C[x]) {
                u32 mask = qks[qi].first;
                double s = 0.0;
                for (int y = 0; y < n; ++y)
                    if (y != x && ((mask >> y) & 1u)) s += W[pid[x][y]];
                if (s > bs) { bs = s; bq = qi; }
            }
            br[x] = bq;
            dual_val += bs;
        }
        if (dual_val < best_ub) best_ub = dual_val;
        double sumW = 0.0;
        for (int p = 0; p < P; ++p) {
            auto [x, y] = pairs[p];
            int c = ((qks[br[x]].first >> y) & 1u) + ((qks[br[y]].first >> x) & 1u);
            avg_cov[p] += c;
            W[p] *= exp(-eta * c);
            sumW += W[p];
        }
        for (int p = 0; p < P; ++p) W[p] /= sumW;
    }
    double lb = 1e9;
    for (int p = 0; p < P; ++p) lb = min(lb, avg_cov[p] / T);
    return {lb, best_ub};
}

Digraph make_H10_plus_E(int k_E, bool E_to_A, bool C_to_E, bool E_to_C, bool E_to_B, bool B_to_E) {
    int n = 10 + k_E;
    Digraph D(n);
    for (int b : {1,2,3}) D.add_edge(0, b);
    D.add_edge(1,2); D.add_edge(2,3); D.add_edge(3,1);
    for (int a : {4,5,6}) D.add_edge(a, 0);
    D.add_edge(4,5); D.add_edge(5,6); D.add_edge(6,4);
    D.add_edge(7,8); D.add_edge(8,9); D.add_edge(9,7);
    for (int b : {1,2,3}) for (int c : {7,8,9}) D.add_edge(b, c);
    D.add_edge(7,4); D.add_edge(8,5); D.add_edge(9,6);
    // E = 10..10+k_E-1 as a directed cycle
    for (int i = 0; i < k_E; ++i) D.add_edge(10 + i, 10 + (i + 1) % k_E);
    for (int i = 0; i < k_E; ++i) {
        int e = 10 + i;
        if (E_to_A) for (int a : {4,5,6}) D.add_edge(e, a);
        if (C_to_E) for (int c : {7,8,9}) D.add_edge(c, e);
        if (E_to_C) for (int c : {7,8,9}) D.add_edge(e, c);
        if (E_to_B) for (int b : {1,2,3}) D.add_edge(e, b);
        if (B_to_E) for (int b : {1,2,3}) D.add_edge(b, e);
    }
    return D;
}

// Also build a symmetric 12-vertex / 15-vertex gadget: 3 or 4 C3 layers in a cycle!
// Layer i (size 3, C3) -> Layer i+1 (complete or matching)
Digraph make_layered_c3(int L, int pattern) {
    int n = 3 * L;
    Digraph D(n);
    for (int l = 0; l < L; ++l) {
        int b = 3 * l;
        D.add_edge(b, b+1); D.add_edge(b+1, b+2); D.add_edge(b+2, b);
        int nb = 3 * ((l + 1) % L);
        if (pattern == 0) {
            // complete forward
            for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) D.add_edge(b+i, nb+j);
        } else if (pattern == 1) {
            // alternating complete and matching
            if (l % 2 == 0) {
                for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) D.add_edge(b+i, nb+j);
            } else {
                for (int i = 0; i < 3; ++i) D.add_edge(b+i, nb+i);
            }
        } else {
            // matching forward
            for (int i = 0; i < 3; ++i) D.add_edge(b+i, nb+i);
        }
    }
    return D;
}

void print_digraph(const Digraph& D, const string& name) {
    cout << "Digraph " << name << " (n=" << D.n << "): edges = [";
    bool first = true;
    for (int u = 0; u < D.n; ++u) for (int v = 0; v < D.n; ++v)
        if (D.has_edge(u, v)) { if (!first) cout << ","; cout << "(" << u << "," << v << ")"; first = false; }
    cout << "]\n";
}

int main() {
    cout << "=== 1. H10 + E-gadget variants ===\n";
    for (int k_E : {0, 3}) {
        for (int mask = 0; mask < (k_E == 0 ? 1 : 32); ++mask) {
            Digraph D = make_H10_plus_E(k_E, mask&1, (mask>>1)&1, (mask>>2)&1, (mask>>3)&1, (mask>>4)&1);
            auto qks = D.maximal_qks();
            vector<int> assign;
            bool dh = solve_dh(D.n, qks, assign);
            auto [lb, ub] = solve_fh_mwu(D.n, qks, 1500);
            if (!dh || ub < 1.05) {
                cout << "H10+E(k=" << k_E << ", mask=" << mask << "): |Q_max|=" << qks.size()
                     << " DH=" << (dh ? "PASS" : "FAIL") << " FH=[" << fixed << setprecision(4)
                     << lb << ", " << ub << "]\n";
            }
        }
    }

    cout << "\n=== 2. Layered C3 gadgets (L=4,5,6) ===\n";
    for (int L : {4, 5, 6}) {
        for (int pat = 0; pat < 3; ++pat) {
            Digraph D = make_layered_c3(L, pat);
            auto qks = D.maximal_qks();
            vector<int> assign;
            bool dh = solve_dh(D.n, qks, assign);
            auto [lb, ub] = solve_fh_mwu(D.n, qks, 1500);
            cout << "LayeredC3(L=" << L << ", pat=" << pat << ", n=" << D.n << "): |Q_max|=" << qks.size()
                 << " DH=" << (dh ? "PASS" : "FAIL") << " FH=[" << fixed << setprecision(4)
                 << lb << ", " << ub << "]\n";
        }
    }

    cout << "\n=== 3. SA starting from H10+E (n=13) minimizing val_FH & hunting DH-fail ===\n";
    mt19937 rng(31415926);
    int dh_fails = 0, fh_fails = 0;
    double min_ub = 2.0;
    for (int r = 0; r < 15; ++r) {
        Digraph D = make_H10_plus_E(3, true, false, false, false, false);
        // Randomly perturb a bit
        for (int k = 0; k < 10; ++k) {
            int u = rng() % 13, v = rng() % 13;
            if (u != v) {
                D.rem_edge(u, v); D.rem_edge(v, u);
                int s = rng() % 3;
                if (s == 1) D.add_edge(u, v); else if (s == 2) D.add_edge(v, u);
            }
        }
        auto qks = D.maximal_qks();
        double cur_ub = solve_fh_mwu(13, qks, 120).second;
        for (int s = 0; s < 250; ++s) {
            int u = rng() % 13, v = rng() % 13;
            if (u == v) continue;
            Digraph D2 = D;
            int cur_s = D2.has_edge(u, v) ? 1 : (D2.has_edge(v, u) ? 2 : 0);
            int nxt_s = (cur_s + 1 + (rng() & 1)) % 3;
            D2.rem_edge(u, v); D2.rem_edge(v, u);
            if (nxt_s == 1) D2.add_edge(u, v); else if (nxt_s == 2) D2.add_edge(v, u);
            auto qks2 = D2.maximal_qks();
            vector<int> assign;
            bool dh = solve_dh(13, qks2, assign);
            auto [lb2, ub2] = solve_fh_mwu(13, qks2, 120);
            if (!dh) {
                dh_fails++;
                auto [lhi, uhi] = solve_fh_mwu(13, qks2, 4000);
                if (uhi < 0.999) fh_fails++;
                if (dh_fails <= 3) {
                    print_digraph(D2, "H10+E SA DH-FAIL!");
                    cout << "  FH=[" << lhi << ", " << uhi << "]\n";
                }
            }
            if (ub2 < min_ub) {
                auto [lhi, uhi] = solve_fh_mwu(13, qks2, 2000);
                if (uhi < min_ub) min_ub = uhi;
            }
            double temp = 0.03 * pow(0.05, (double)s / 250);
            if (ub2 < cur_ub || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_ub - ub2) / temp)) {
                D = move(D2); cur_ub = ub2;
            }
        }
    }
    cout << "SA from H10+E (n=13): DH_fails=" << dh_fails << ", FH_fails=" << fh_fails
         << ", min_FH_ub=" << fixed << setprecision(5) << min_ub << "\n";
    return 0;
}
