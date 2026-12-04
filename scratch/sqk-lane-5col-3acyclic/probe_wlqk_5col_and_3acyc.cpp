#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24];
    int col[24];
    uint32_t full;
    Digraph(int n_ = 0) : n(n_), full((1u << n_) - 1u) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(col, 0, sizeof(col));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline uint32_t closed_out(uint32_t S) const {
        uint32_t r = S, m = S;
        while (m) { int v = __builtin_ctz(m); r |= out[v]; m &= m - 1; }
        return r;
    }
};

void enum_out_kernels(const Digraph& D, uint32_t mask, vector<uint32_t>& out_ks, int cap = 2000) {
    out_ks.clear();
    vector<int> verts;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1u) verts.push_back(i);
    int k = (int)verts.size();
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
        if ((int)out_ks.size() >= cap) return;
        if (idx == k) {
            if ((D.closed_out(cur) & mask) == mask) out_ks.push_back(cur);
            return;
        }
        int v = verts[idx];
        self(self, idx + 1, cur, forbid);
        if (!((forbid >> v) & 1u))
            self(self, idx + 1, cur | (1u << v), forbid | D.out[v] | D.in[v] | (1u << v));
    };
    dfs(dfs, 0, 0, 0);
}

void enum_sub_qks(const Digraph& D, uint32_t mask, vector<uint32_t>& qks, int cap = 5000) {
    qks.clear();
    vector<int> verts;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1u) verts.push_back(i);
    int k = (int)verts.size();
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
        if ((int)qks.size() >= cap) return;
        if (idx == k) {
            uint32_t n1 = D.closed_out(cur) & mask;
            uint32_t n2 = D.closed_out(n1) & mask;
            if (n2 == mask) qks.push_back(cur);
            return;
        }
        int v = verts[idx];
        self(self, idx + 1, cur, forbid);
        if (!((forbid >> v) & 1u))
            self(self, idx + 1, cur | (1u << v), forbid | D.out[v] | D.in[v] | (1u << v));
    };
    dfs(dfs, 0, 0, 0);
}

pair<double, vector<double>> minimax_cover(int n, const vector<uint32_t>& covs, int iters = 400) {
    vector<uint32_t> uniq = covs;
    sort(uniq.begin(), uniq.end());
    uniq.erase(unique(uniq.begin(), uniq.end()), uniq.end());
    int m = (int)uniq.size();
    vector<double> w(n, 1.0 / n), best_w = w;
    double best_val = 1.0;
    for (int t = 1; t <= iters; t++) {
        double mx = -1.0; int best_j = 0;
        for (int j = 0; j < m; j++) {
            double s = 0.0; uint32_t mask = uniq[j];
            while (mask) { int v = __builtin_ctz(mask); s += w[v]; mask &= mask - 1; }
            if (s > mx) { mx = s; best_j = j; }
        }
        if (mx < best_val) { best_val = mx; best_w = w; }
        double eta = 2.0 / sqrt((double)t);
        uint32_t mask = uniq[best_j];
        double sum_w = 0.0;
        for (int i = 0; i < n; i++) {
            if ((mask >> i) & 1u) w[i] *= exp(-eta);
            sum_w += w[i];
        }
        for (int i = 0; i < n; i++) w[i] /= sum_w;
    }
    return {best_val, best_w};
}

int main() {
    mt19937 rng(2026);

    // 1. Inspect the exact n=9 3-acyclic failure of 3-OKP Thm 2.3 family!
    cout << "=== 1. Finding & inspecting minimal 3-acyclic failure of 3-OKP Thm 2.3 family ===\n";
    for (int n : {6, 7, 8, 9}) {
        bool found = false;
        for (int t = 0; t < 2000 && !found; t++) {
            Digraph D(n);
            uint32_t A[3] = {0, 0, 0};
            for (int i = 0; i < n; i++) { D.col[i] = i % 3; A[D.col[i]] |= (1u << i); }
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if (D.col[u] == D.col[v]) { if (rng() % 2) D.add_arc(u, v); }
                    else { int r = rng() % 3; if (r == 0) D.add_arc(u, v); else if (r == 1) D.add_arc(v, u); }
                }
            vector<uint32_t> cov23;
            for (int i = 0; i < 3; i++) {
                uint32_t W = D.full & ~D.closed_out(A[i]);
                vector<uint32_t> qws; enum_sub_qks(D, W, qws, 2000);
                for (uint32_t qw : qws) {
                    uint32_t remA = A[i] & ~D.closed_out(qw);
                    vector<uint32_t> ks; enum_out_kernels(D, remA, ks, 500);
                    for (uint32_t k : ks) cov23.push_back(D.closed_out(qw | k));
                }
            }
            auto [v23, w23] = minimax_cover(n, cov23, 300);
            if (v23 < 0.49) {
                found = true;
                cout << "Found 3-acyclic n=" << n << " v23=" << v23 << "\nArcs:";
                for (int u = 0; u < n; u++)
                    for (int v = 0; v < n; v++)
                        if ((D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
                cout << "\nw:";
                for (int i = 0; i < n; i++) cout << " " << fixed << setprecision(3) << w23[i];
                cout << "\n";
            }
        }
        if (!found) cout << "n=" << n << ": 0 fails in 2000 random\n";
    }

    // 2. SA attacking 5-col Optimal-Thm-2.3 Family Plain WLQK with unbalanced colorings & digons, n=8..14!
    cout << "\n=== 2. SA attacking 5-col Optimal-Thm-2.3 Family Plain WLQK ===\n";
    for (int digons : {0, 1}) {
        for (int n : {8, 10, 12, 14}) {
            double best_wlqk = 1.0;
            Digraph best_D(n);
            for (int trial = 0; trial < 20; trial++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) D.col[i] = (i < 5 ? i : rng() % 5);
                for (int u = 0; u < n; u++)
                    for (int v = u + 1; v < n; v++) {
                        if (D.col[u] == D.col[v]) continue;
                        int r = rng() % (digons ? 4 : 3);
                        if (r == 0) D.add_arc(u, v);
                        else if (r == 1) D.add_arc(v, u);
                        else if (digons && r == 2) { D.add_arc(u, v); D.add_arc(v, u); }
                    }
                auto eval = [&](const Digraph& G) -> double {
                    uint32_t C[5] = {0,0,0,0,0};
                    for (int i = 0; i < n; i++) C[G.col[i]] |= (1u << i);
                    vector<uint32_t> covs;
                    for (int i = 0; i < 5; i++)
                        for (int j = i + 1; j < 5; j++) {
                            uint32_t A = C[i] | C[j];
                            uint32_t W = G.full & ~G.closed_out(A);
                            vector<uint32_t> qws; enum_sub_qks(G, W, qws, 1000);
                            for (uint32_t qw : qws) {
                                uint32_t remA = A & ~G.closed_out(qw);
                                vector<uint32_t> ks; enum_out_kernels(G, remA, ks, 300);
                                for (uint32_t k : ks) covs.push_back(G.closed_out(qw | k));
                            }
                        }
                    if (covs.empty()) return 0.0;
                    return minimax_cover(n, covs, 200).first;
                };
                double cur = eval(D);
                for (int s = 0; s < 300; s++) {
                    Digraph cand = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v || cand.col[u] == cand.col[v]) continue;
                    cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                    cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                    int op = rng() % (digons ? 4 : 3);
                    if (op == 0) cand.add_arc(u, v);
                    else if (op == 1) cand.add_arc(v, u);
                    else if (digons && op == 2) { cand.add_arc(u, v); cand.add_arc(v, u); }
                    double nv = eval(cand);
                    double temp = 0.04 * (1.0 - (double)s / 300.0) + 0.002;
                    if (nv <= cur || exp((cur - nv) / temp) > (double)rng() / rng.max()) {
                        D = cand; cur = nv;
                        if (cur < best_wlqk) { best_wlqk = cur; best_D = D; }
                    }
                }
            }
            cout << "5-col Opt-Thm23 WLQK n=" << n << " digons=" << digons
                 << " min_WLQK=" << fixed << setprecision(4) << best_wlqk << "\n" << flush;
            if (best_wlqk < 0.495) {
                cout << "  !!! FAIL WITNESS !!! cols:";
                for (int i = 0; i < n; i++) cout << " " << best_D.col[i];
                cout << "\n  arcs:";
                for (int u = 0; u < n; u++)
                    for (int v = 0; v < n; v++)
                        if ((best_D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
                cout << "\n" << flush;
            }
        }
    }
    return 0;
}
