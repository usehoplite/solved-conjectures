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

pair<int, int> eval_4col_rl(const Digraph& D, const array<Mask, 4>& C, const vector<vector<Mask>>& opts, int* per_color_ok = nullptr) {
    int n = D.n;
    Mask full = (1u << n) - 1;
    int good = 0;
    int dom_sum = 0;
    for (int c = 0; c < 4; ++c) {
        Mask A = D.Nplus_closed(C[c]);
        Mask R = full & ~A;
        if (R == 0) { good++; if (per_color_ok) per_color_ok[c] = 1; continue; }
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
        for (int v = 0; v < n; ++v) if (!((R >> v) & 1u) && !((C[c] >> v) & 1u)) {
            for (Mask M : opts[v]) {
                bool ok = true;
                Mask f = R;
                while (f) {
                    int r = __builtin_ctz(f); f &= f - 1;
                    if (!((M >> r) & 1u) && !((fixed_cov[r] >> v) & 1u)) { ok = false; break; }
                }
                if (ok) dom_sum++;
            }
        }
        bool ok = solve_dh_ext(n, opts, R, fixed_cov);
        if (per_color_ok) per_color_ok[c] = ok ? 1 : 0;
        if (ok) good++;
    }
    return {good, dom_sum};
}

int main() {
    mt19937 rng(777777);
    cout << "=== Deep Sparse/Adversarial 4-Colorable Color-Class RL SA (n=8,9,10,11,12) ===\n";
    Digraph best_ex;
    array<Mask, 4> best_C;
    int best_g = 5;

    for (int n : {8, 9, 10, 11, 12}) {
        array<Mask, 4> C = {0, 0, 0, 0};
        vector<int> col(n);
        for (int i = 0; i < n; ++i) { col[i] = i % 4; C[i % 4] |= (1u << i); }

        int total = 0, min_g = 4, hist[5] = {0,0,0,0,0};
        int restarts = (n <= 10) ? 80 : 40;
        int steps = (n <= 10) ? 200 : 120;

        for (int rep = 0; rep < restarts; ++rep) {
            int density = 30 + (rep % 5) * 15;
            bool digons = (rep % 4 == 0);
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (col[u] == col[v]) continue;
                    int r = rng() % 100;
                    if (!digons) {
                        if (r < density / 2) D.add_arc(u, v);
                        else if (r < density) D.add_arc(v, u);
                    } else {
                        if (r < density * 4 / 10) D.add_arc(u, v);
                        else if (r < density * 8 / 10) D.add_arc(v, u);
                        else if (r < density) { D.add_arc(u, v); D.add_arc(v, u); }
                    }
                }
            for (int v = 0; v < n; ++v) if (D.in[v] == 0) D.add_arc((v + 1) % n, v);

            auto qks = all_qks(D);
            auto opts = build_cov_options(D, qks);
            auto cur = eval_4col_rl(D, C, opts);
            total++;
            hist[cur.first]++;
            min_g = min(min_g, cur.first);
            if (cur.first < best_g) { best_g = cur.first; best_ex = D; best_C = C; }

            for (int st = 0; st < steps; ++st) {
                int u = rng() % n, v = rng() % n;
                if (col[u] == col[v]) continue;
                Digraph D2 = D;
                D2.del_arc(u, v); D2.del_arc(v, u);
                int m = rng() % (digons ? 4 : 3);
                if (!digons) { if (m == 0) D2.add_arc(u, v); else if (m == 1) D2.add_arc(v, u); }
                else { if (m & 1) D2.add_arc(u, v); if (m & 2) D2.add_arc(v, u); }
                bool sf = true;
                for (int i = 0; i < n; ++i) if (D2.in[i] == 0) { sf = false; break; }
                if (!sf) continue;
                auto qks2 = all_qks(D2);
                auto opts2 = build_cov_options(D2, qks2);
                auto sc2 = eval_4col_rl(D2, C, opts2);
                total++;
                hist[sc2.first]++;
                min_g = min(min_g, sc2.first);
                if (sc2.first < best_g) { best_g = sc2.first; best_ex = D2; best_C = C; }
                if (sc2 <= cur || (rng() % 20 == 0)) { D = D2; cur = sc2; }
            }
        }
        cout << "n=" << n << " tested=" << total << " min_good=" << min_g
             << " hist=[0:" << hist[0] << ",1:" << hist[1] << ",2:" << hist[2]
             << ",3:" << hist[3] << ",4:" << hist[4] << "]\n";
    }

    cout << "\n=== Lowest good_colors example found: good_colors=" << best_g << " (n=" << best_ex.n << ") ===\n";
    int n = best_ex.n;
    int per_ok[4] = {0,0,0,0};
    auto qks = all_qks(best_ex);
    auto opts = build_cov_options(best_ex, qks);
    eval_4col_rl(best_ex, best_C, opts, per_ok);
    cout << "per_color_ok=[" << per_ok[0] << "," << per_ok[1] << "," << per_ok[2] << "," << per_ok[3] << "] |Q|=" << qks.size() << "\n";
    for (int i = 0; i < n; ++i) {
        cout << "  " << i << "(c" << (i%4) << ")->[";
        bool f = true;
        for (int j = 0; j < n; ++j) if (best_ex.has_arc(i, j)) { if (!f) cout << ","; cout << j; f = false; }
        cout << "]\n";
    }
    return 0;
}
