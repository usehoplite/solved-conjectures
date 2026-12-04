#include <bits/stdc++.h>
using namespace std;
using Mask = uint32_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    Mask Nplus_closed(Mask S) const {
        Mask res = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[u]; }
        return res;
    }
    bool is_strongly_connected() const {
        auto reach = [&](const vector<Mask>& adj) {
            Mask vis = 1u, q = 1u;
            while (q) {
                int u = __builtin_ctz(q); q &= q - 1;
                Mask nxt = adj[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            return vis == ((1u << n) - 1);
        };
        return reach(out) && reach(in);
    }
};

vector<Mask> all_qks(const Digraph& D) {
    int n = D.n;
    Mask full = (1u << n) - 1;
    vector<Mask> res, adj(n, 0);
    for (int i = 0; i < n; ++i) adj[i] = D.out[i] | D.in[i];
    auto dfs = [&](auto&& self, int idx, Mask cur, Mask banned, Mask n2) -> void {
        if (n2 == full) res.push_back(cur);
        if (idx == n) return;
        for (int v = idx; v < n; ++v) {
            if ((banned >> v) & 1u) continue;
            Mask nn2 = n2 | (1u << v) | D.out[v];
            Mask outv = D.out[v];
            while (outv) { int w = __builtin_ctz(outv); outv &= outv - 1; nn2 |= D.out[w]; }
            self(self, v + 1, cur | (1u << v), banned | (1u << v) | adj[v], nn2);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    return res;
}

Mask bipartite_out_kernel(const Digraph& D, Mask A, Mask B) {
    Mask K = 0, remA = A, remB = B;
    while (remA | remB) {
        Mask rem = remA | remB, sources = 0, tmp = rem;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((D.in[u] & rem) == 0) sources |= (1u << u);
        }
        if (sources == 0) { K |= remA; break; }
        K |= sources;
        Mask cov = D.Nplus_closed(sources) & rem;
        remA &= ~cov; remB &= ~cov;
    }
    return K;
}

vector<Mask> thm3_3col_dh(const Digraph& D, Mask R, Mask C1, Mask C2, Mask C3) {
    int n = D.n;
    vector<Mask> qr(n, 0);
    Mask rem = R;
    vector<Mask> src_layers;
    while (rem) {
        Mask srcs = 0, tmp = rem;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if ((D.in[u] & rem) == 0) srcs |= (1u << u);
        }
        if (!srcs) break;
        src_layers.push_back(srcs);
        rem &= ~(D.Nplus_closed(srcs) & rem);
    }
    Mask c1 = C1 & rem, c2 = C2 & rem, c3 = C3 & rem;
    Mask K12 = bipartite_out_kernel(D, c1, c2);
    Mask K23 = bipartite_out_kernel(D, c2, c3);
    Mask K31 = bipartite_out_kernel(D, c3, c1);
    auto lift = [&](Mask Q) {
        for (int i = (int)src_layers.size() - 1; i >= 0; --i) Q |= src_layers[i];
        return Q;
    };
    Mask Q12 = lift(K12), Q23 = lift(K23), Q31 = lift(K31);
    Mask tmp = R;
    while (tmp) {
        int r = __builtin_ctz(tmp); tmp &= tmp - 1;
        if ((c1 >> r) & 1u) qr[r] = Q12;
        else if ((c2 >> r) & 1u) qr[r] = Q23;
        else if ((c3 >> r) & 1u) qr[r] = Q31;
        else qr[r] = Q12;
    }
    return qr;
}

vector<vector<Mask>> build_cov_options(const Digraph& D, const vector<Mask>& qks) {
    int n = D.n;
    vector<Mask> covs;
    for (Mask Q : qks) covs.push_back(D.Nplus_closed(Q));
    sort(covs.begin(), covs.end());
    covs.erase(unique(covs.begin(), covs.end()), covs.end());
    vector<Mask> max_covs;
    for (size_t i = 0; i < covs.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < covs.size(); ++j)
            if (i != j && (covs[i] & covs[j]) == covs[i]) { dom = true; break; }
        if (!dom) max_covs.push_back(covs[i]);
    }
    vector<vector<Mask>> opts(n);
    for (Mask M : max_covs) {
        Mask tmp = M;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; opts[v].push_back(M); }
    }
    return opts;
}

bool solve_dh_ext(int n, const vector<vector<Mask>>& opts, Mask fixed_mask, const vector<Mask>& fixed_cov) {
    vector<Mask> assign = fixed_cov;
    vector<int> unass;
    for (int v = 0; v < n; ++v) if (!((fixed_mask >> v) & 1u)) unass.push_back(v);
    vector<vector<Mask>> dom(n);
    for (int v : unass) {
        for (Mask M : opts[v]) {
            bool ok = true;
            Mask f = fixed_mask;
            while (f) {
                int r = __builtin_ctz(f); f &= f - 1;
                if (!((M >> r) & 1u) && !((fixed_cov[r] >> v) & 1u)) { ok = false; break; }
            }
            if (ok) dom[v].push_back(M);
        }
        if (dom[v].empty()) return false;
    }
    vector<int> assigned(n, 0);
    for (int v = 0; v < n; ++v) if ((fixed_mask >> v) & 1u) assigned[v] = 1;
    bool found = false;
    auto dfs = [&](auto&& self, int rem) -> void {
        if (found) return;
        if (rem == 0) { found = true; return; }
        int best_v = -1, best_cnt = 1e9;
        vector<Mask> best_cands;
        for (int v : unass) {
            if (assigned[v]) continue;
            vector<Mask> cands;
            for (Mask M : dom[v]) {
                bool ok = true;
                for (int u : unass) if (assigned[u]) {
                    if (!((M >> u) & 1u) && !((assign[u] >> v) & 1u)) { ok = false; break; }
                }
                if (ok) cands.push_back(M);
            }
            if (cands.empty()) return;
            if ((int)cands.size() < best_cnt) { best_cnt = cands.size(); best_v = v; best_cands = move(cands); if (best_cnt == 1) break; }
        }
        assigned[best_v] = 1;
        for (Mask M : best_cands) { assign[best_v] = M; self(self, rem - 1); if (found) break; }
        assigned[best_v] = 0;
    };
    dfs(dfs, (int)unass.size());
    return found;
}

int count_good(const Digraph& D, const array<Mask, 4>& C) {
    int n = D.n;
    Mask full = (1u << n) - 1;
    auto qks = all_qks(D);
    auto opts = build_cov_options(D, qks);
    int good = 0;
    for (int c = 0; c < 4; ++c) {
        Mask A = D.Nplus_closed(C[c]);
        Mask R = full & ~A;
        if (R == 0) { good++; continue; }
        array<Mask, 3> remC;
        int idx = 0;
        for (int j = 0; j < 4; ++j) if (j != c) remC[idx++] = C[j] & R;
        auto qr = thm3_3col_dh(D, R, remC[0], remC[1], remC[2]);
        vector<Mask> fixed_cov(n, 0);
        Mask tmp = R;
        while (tmp) {
            int r = __builtin_ctz(tmp); tmp &= tmp - 1;
            Mask Qr = qr[r];
            Mask Qtilde = Qr | (C[c] & ~D.Nplus_closed(Qr));
            fixed_cov[r] = D.Nplus_closed(Qtilde);
        }
        if (solve_dh_ext(n, opts, R, fixed_cov)) good++;
    }
    return good;
}

int main() {
    // Test 4-colorable circulants C_n(S) with 4 | n (automatically color-symmetric: if 1 color fails, ALL 4 fail!)
    cout << "=== Checking 4-colorable color-symmetric circulants C_12(S) and C_16(S) ===\n";
    for (int n : {8, 12}) {
        array<Mask, 4> C = {0, 0, 0, 0};
        for (int i = 0; i < n; ++i) C[i % 4] |= (1u << i);
        // Valid step shifts: s in 1..n-1 with s % 4 != 0
        vector<int> shifts;
        for (int s = 1; s < n; ++s) if (s % 4 != 0) shifts.push_back(s);
        int m = shifts.size();
        int found_zero = 0;
        for (int mask = 1; mask < (1 << m); ++mask) {
            // Oriented: skip if both s and n-s are in mask
            bool oriented = true;
            for (int i = 0; i < m; ++i) if ((mask >> i) & 1) {
                int s = shifts[i];
                for (int j = 0; j < m; ++j) if (((mask >> j) & 1) && shifts[j] == n - s) oriented = false;
            }
            if (!oriented) continue;
            Digraph D(n);
            for (int i = 0; i < m; ++i) if ((mask >> i) & 1) {
                int s = shifts[i];
                for (int v = 0; v < n; ++v) D.add_arc(v, (v + s) % n);
            }
            if (!D.is_strongly_connected()) continue;
            int g = count_good(D, C);
            if (g == 0) {
                found_zero++;
                cout << "FOUND STRONG 0/4 4-COL CIRCULANT! n=" << n << " shifts=[";
                bool f = true;
                for (int i = 0; i < m; ++i) if ((mask >> i) & 1) { if (!f) cout << ","; cout << shifts[i]; f = false; }
                cout << "]\n";
                if (found_zero >= 3) break;
            }
        }
        if (found_zero == 0) cout << "n=" << n << ": no strong 0/4 oriented circulants.\n";
    }
    return 0;
}
