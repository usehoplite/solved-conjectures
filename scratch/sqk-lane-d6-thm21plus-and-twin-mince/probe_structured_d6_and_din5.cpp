#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out0, out1, in0, in1;
    vector<int> dout, din;

    Digraph(int n_ = 0) : n(n_), out0(n_, 0), out1(n_, 0), in0(n_, 0), in1(n_, 0), dout(n_, 0), din(n_, 0) {}

    inline bool has_arc(int u, int v) const {
        return (v < 64) ? ((out0[u] >> v) & 1ULL) : ((out1[u] >> (v - 64)) & 1ULL);
    }
    inline void add_arc(int u, int v) {
        if (u == v || has_arc(u, v)) return;
        if (v < 64) out0[u] |= (1ULL << v); else out1[u] |= (1ULL << (v - 64));
        if (u < 64) in0[v] |= (1ULL << u); else in1[v] |= (1ULL << (u - 64));
        dout[u]++; din[v]++;
    }
    inline void del_arc(int u, int v) {
        if (!has_arc(u, v)) return;
        if (v < 64) out0[u] &= ~(1ULL << v); else out1[u] &= ~(1ULL << (v - 64));
        if (u < 64) in0[v] &= ~(1ULL << u); else in1[v] &= ~(1ULL << (u - 64));
        dout[u]--; din[v]--;
    }

    int eval_M(int v) const {
        if (dout[v] == 0) return 999;
        uint64_t rem0 = (n >= 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        uint64_t rem1 = (n > 64) ? ((n == 128) ? ~0ULL : ((1ULL << (n - 64)) - 1ULL)) : 0ULL;
        uint64_t del0 = out0[v], del1 = out1[v];
        if (v < 64) del0 |= (1ULL << v); else del1 |= (1ULL << (v - 64));
        rem0 &= ~del0; rem1 &= ~del1;

        uint64_t sv0 = 0, sv1 = 0;
        uint64_t x = rem0;
        while (x) {
            int u = __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) sv0 |= (1ULL << u);
        }
        x = rem1;
        while (x) {
            int u = 64 + __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) sv1 |= (1ULL << (u - 64));
        }

        int q0_cnt = 0, p0_cnt = 0;
        while (true) {
            int pick = -1;
            x = rem0;
            while (x) {
                int u = __builtin_ctzll(x); x &= x - 1;
                if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                    if ((out0[u] & rem0) != 0 || (out1[u] & rem1) != 0) { pick = u; break; }
                }
            }
            if (pick == -1) {
                x = rem1;
                while (x) {
                    int u = 64 + __builtin_ctzll(x); x &= x - 1;
                    if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                        if ((out0[u] & rem0) != 0 || (out1[u] & rem1) != 0) { pick = u; break; }
                    }
                }
            }
            if (pick == -1) break;
            q0_cnt++;
            uint64_t o0 = out0[pick] & rem0;
            uint64_t o1 = out1[pick] & rem1;
            p0_cnt += __builtin_popcountll(o0) + __builtin_popcountll(o1);
            rem0 &= ~o0; rem1 &= ~o1;
            if (pick < 64) rem0 &= ~(1ULL << pick); else rem1 &= ~(1ULL << (pick - 64));
        }

        int s_iso = 0, i_cov = 0;
        x = rem0;
        while (x) {
            int u = __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                if ((sv0 >> u) & 1ULL) s_iso++; else i_cov++;
            }
        }
        x = rem1;
        while (x) {
            int u = 64 + __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) {
                if ((sv1 >> (u - 64)) & 1ULL) s_iso++; else i_cov++;
            }
        }
        return s_iso - dout[v] - (p0_cnt - q0_cnt) - i_cov;
    }

    int eval_weak(int v) const {
        if (dout[v] == 0) return 999;
        uint64_t rem0 = (n >= 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        uint64_t rem1 = (n > 64) ? ((n == 128) ? ~0ULL : ((1ULL << (n - 64)) - 1ULL)) : 0ULL;
        uint64_t del0 = out0[v], del1 = out1[v];
        if (v < 64) del0 |= (1ULL << v); else del1 |= (1ULL << (v - 64));
        rem0 &= ~del0; rem1 &= ~del1;
        int sv = 0;
        uint64_t x = rem0;
        while (x) {
            int u = __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) sv++;
        }
        x = rem1;
        while (x) {
            int u = 64 + __builtin_ctzll(x); x &= x - 1;
            if ((in0[u] & rem0) == 0 && (in1[u] & rem1) == 0) sv++;
        }
        return sv - dout[v];
    }

    pair<int,int> score(bool weak_only, int req_override = -1) const {
        int req = (req_override >= 0) ? req_override : (2 + (n % 2 == 0 ? 1 : 0));
        int deficit = 0, min_margin = 999;
        for (int v = 0; v < n; v++) {
            int m = (weak_only ? eval_weak(v) : eval_M(v)) - req;
            if (m < min_margin) min_margin = m;
            if (m < 0) deficit += -m;
        }
        return {deficit, min_margin};
    }
};

Digraph build_gen_G(const vector<vector<int>>& L_per_layer) {
    int k = L_per_layer.size();
    vector<vector<int>> hub_id(k);
    vector<vector<vector<int>>> leaf_id(k);
    int n = 0;
    for (int c = 0; c < k; c++) {
        int m = L_per_layer[c].size();
        hub_id[c].resize(m);
        leaf_id[c].resize(m);
        for (int j = 0; j < m; j++) hub_id[c][j] = n++;
        for (int j = 0; j < m; j++) {
            leaf_id[c][j].resize(L_per_layer[c][j]);
            for (int t = 0; t < L_per_layer[c][j]; t++) leaf_id[c][j][t] = n++;
        }
    }
    Digraph D(n);
    for (int c = 0; c < k; c++) {
        int c2 = (c + 1) % k;
        int m = L_per_layer[c].size();
        int m2 = L_per_layer[c2].size();
        for (int j = 0; j < m; j++) {
            int h = hub_id[c][j];
            for (int j2 = 0; j2 < m2; j2++) D.add_arc(h, hub_id[c2][j2]);
            for (int t = 0; t < L_per_layer[c][j]; t++) {
                int lf = leaf_id[c][j][t];
                D.add_arc(h, lf);
                for (int j2 = 0; j2 < m; j2++) if (j2 != j) D.add_arc(lf, hub_id[c][j2]);
            }
        }
    }
    return D;
}

Digraph build_din5_4k(int k, int extra_leaf_hub = -1) {
    int n = 4 * k + (extra_leaf_hub >= 0 ? 1 : 0);
    Digraph D(n);
    for (int i = 0; i < k; i++) {
        D.add_arc(i, (i + 1) % k);
        D.add_arc(i, (i + 2) % k);
        for (int t = 0; t < 3; t++) {
            int lf = k + 3 * i + t;
            D.add_arc(i, lf);
            D.add_arc(lf, (i + 3) % k);
        }
    }
    if (extra_leaf_hub >= 0) {
        int lf = 4 * k;
        D.add_arc(extra_leaf_hub, lf);
        D.add_arc(lf, (extra_leaf_hub + 3) % k);
    }
    return D;
}

void run_seeded_sa(const string& label, Digraph seed_D, int max_dout, int max_din, bool allow_digons, bool weak_only, int restarts, int steps, uint64_t rng_seed) {
    mt19937_64 rng(rng_seed);
    int n = seed_D.n;
    int best_def = 1e9, best_minm = -999;
    Digraph best_D = seed_D;

    for (int r = 0; r < restarts; r++) {
        Digraph D = seed_D;
        if (r > 0) {
            for (int p = 0; p < 10; p++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (D.has_arc(u, v) && D.dout[u] > 1 && D.din[v] > 1) D.del_arc(u, v);
                else if (!D.has_arc(u, v) && (allow_digons || !D.has_arc(v, u)) && D.dout[u] < max_dout && D.din[v] < max_din) D.add_arc(u, v);
            }
        }
        auto cur = D.score(weak_only);
        if (cur.first < best_def || (cur.first == best_def && cur.second > best_minm)) {
            best_def = cur.first; best_minm = cur.second; best_D = D;
        }
        if (best_def == 0) break;

        double T0 = 2.0, T1 = 0.02;
        for (int s = 0; s < steps; s++) {
            double T = T0 * pow(T1 / T0, (double)s / steps);
            int move = rng() % 3;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (move == 0) {
                if (D.has_arc(u, v)) {
                    if (D.dout[u] <= 1 || D.din[v] <= 1) continue;
                    D.del_arc(u, v);
                    auto nxt = D.score(weak_only);
                    int diff = nxt.first - cur.first;
                    if (diff <= 0 || exp(-diff / T) > (double)(rng() % 1000000) / 1000000.0) cur = nxt;
                    else D.add_arc(u, v);
                } else {
                    if (!allow_digons && D.has_arc(v, u)) continue;
                    if (D.dout[u] >= max_dout || D.din[v] >= max_din) continue;
                    D.add_arc(u, v);
                    auto nxt = D.score(weak_only);
                    int diff = nxt.first - cur.first;
                    if (diff <= 0 || exp(-diff / T) > (double)(rng() % 1000000) / 1000000.0) cur = nxt;
                    else D.del_arc(u, v);
                }
            } else if (move == 1) {
                if (!D.has_arc(u, v) || D.din[v] <= 1) continue;
                int w = rng() % n;
                if (w == u || w == v || D.has_arc(u, w)) continue;
                if (!allow_digons && D.has_arc(w, u)) continue;
                if (D.din[w] >= max_din) continue;
                D.del_arc(u, v); D.add_arc(u, w);
                auto nxt = D.score(weak_only);
                int diff = nxt.first - cur.first;
                if (diff <= 0 || exp(-diff / T) > (double)(rng() % 1000000) / 1000000.0) cur = nxt;
                else { D.del_arc(u, w); D.add_arc(u, v); }
            } else {
                if (!D.has_arc(u, v) || D.has_arc(v, u)) continue;
                if (D.dout[u] <= 1 || D.din[v] <= 1) continue;
                if (D.dout[v] >= max_dout || D.din[u] >= max_din) continue;
                D.del_arc(u, v); D.add_arc(v, u);
                auto nxt = D.score(weak_only);
                int diff = nxt.first - cur.first;
                if (diff <= 0 || exp(-diff / T) > (double)(rng() % 1000000) / 1000000.0) cur = nxt;
                else { D.del_arc(v, u); D.add_arc(u, v); }
            }
            if (cur.first < best_def || (cur.first == best_def && cur.second > best_minm)) {
                best_def = cur.first; best_minm = cur.second; best_D = D;
                if (best_def == 0) break;
            }
        }
        if (best_def == 0) break;
    }
    cout << "[" << label << "] n=" << n << " => best_def=" << best_def << " best_minM_margin=" << best_minm << "\n";
    if (best_def == 0) {
        cout << "  FOUND WITNESS! n=" << n << " arcs:";
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (best_D.has_arc(u, v)) cout << " (" << u << "," << v << ")";
        cout << "\n";
    }
}

int main() {
    cout << "=== 1. Asymmetric G-variants with Delta+ <= 6 ===\n";
    vector<vector<vector<int>>> configs = {
        {{3,3,3}, {3,3,3}, {3,3,3}},
        {{3,3,3}, {3,3,3}, {3,3,2}},
        {{3,3,3}, {3,3,2}, {3,3,2}},
        {{3,3}, {3,3,3}, {4,4,4}},
        {{3,3}, {3,3,3}, {3,3,3}, {4,4,4}},
        {{4,4,4,4}, {3,3}, {2,2,2}},
        {{4,4,4}, {3,3}, {3,3,3}},
        {{3,3,3,3}, {3,3,3}, {2,2,2}},
        {{2,2,2,2}, {4,4}, {4,4}},
    };
    for (size_t idx = 0; idx < configs.size(); idx++) {
        auto D = build_gen_G(configs[idx]);
        int max_do = *max_element(D.dout.begin(), D.dout.end());
        auto [def, mm] = D.score(false);
        auto [def2, mm2] = D.score(false, 2);
        cout << "Config " << idx << " n=" << D.n << " D+=" << max_do
             << " Thm21+_def=" << def << " minM=" << mm << " (vs req=2: def=" << def2 << " minM=" << mm2 << ")\n";
    }

    cout << "\n=== 2. Check 4k Delta-=5 Weak-2.1 construction ===\n";
    for (int k : {4, 5, 6}) {
        auto D = build_din5_4k(k);
        int max_di = *max_element(D.din.begin(), D.din.end());
        auto [def_w2, mm_w2] = D.score(true, 2);
        auto [def_21, mm_21] = D.score(false, 2);
        cout << "Din5_4k(k=" << k << ") n=" << D.n << " D-=" << max_di
             << " Weak(req=2): def=" << def_w2 << " minM=" << mm_w2
             << " Thm21+(req=2): def=" << def_21 << " minM=" << mm_21 << "\n";
    }

    cout << "\n=== 3. Seeded SA from asymmetric G (n=35, 43) for OriSF D+<=6 Thm 2.1+ ===\n";
    {
        auto D35 = build_gen_G({{3,3,3}, {3,3,3}, {3,3,2}});
        run_seeded_sa("Seed_G35", D35, 6, 35, false, false, 12, 15000, 5001);
        auto D43 = build_gen_G({{4,4,4}, {3,3}, {3,3,3}, {3,3,3}});
        run_seeded_sa("Seed_G43", D43, 6, 43, false, false, 12, 15000, 5002);
    }

    cout << "\n=== 4. Seeded SA for Odd SF Delta-<=5 Weak 2.1 (n=17, 21, 25) ===\n";
    for (int k : {4, 5, 6}) {
        auto D = build_din5_4k(k, 0);
        D.del_arc(1, 3 % k);
        run_seeded_sa("Seed_Din5_Weak_Ori", D, D.n, 5, false, true, 16, 20000, 6000 + k);
        run_seeded_sa("Seed_Din5_Weak_Dig", D, D.n, 5, true, true, 16, 20000, 7000 + k);
    }
    return 0;
}
