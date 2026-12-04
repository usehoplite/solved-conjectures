#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0): n(n), out(n,0), in(n,0) {}
    void add(int u, int v) { out[u] |= (1u<<v); in[v] |= (1u<<u); }
    void rem(int u, int v) { out[u] &= ~(1u<<v); in[v] &= ~(1u<<u); }
    bool has(int u, int v) const { return (out[u]>>v)&1u; }
    int dp(int u) const { return __builtin_popcount(out[u]); }
    int dm(int u) const { return __builtin_popcount(in[u]); }
};

struct VInfo {
    uint32_t S, T;
    int ssz, tsz, dp, delta;
    bool v_in_NS;
    int margin_t1_exact; // |U| - 2|K0| = tsz - delta - 1 + 2*(v_in_NS)
    int margin_strict;   // tsz - delta - 1
};

VInfo eval_v(const Digraph& g, int v) {
    uint32_t Np = g.out[v];
    uint32_t Npc = Np | (1u<<v);
    uint32_t S = 0;
    for (int u = 0; u < g.n; u++) {
        if (Npc & (1u<<u)) continue;
        if (g.in[u] != 0 && (g.in[u] & ~Np) == 0) S |= (1u<<u);
    }
    uint32_t NS = 0;
    uint32_t tmp = S;
    while (tmp) {
        int s = __builtin_ctz(tmp); tmp &= tmp - 1;
        NS |= g.out[s];
    }
    uint32_t T = NS & ~(Npc | S);
    bool v_in_NS = (NS >> v) & 1u;
    int ssz = __builtin_popcount(S);
    int tsz = __builtin_popcount(T);
    int dp = g.dp(v);
    int delta = ssz - dp;
    int m_str = tsz - delta - 1;
    int m_t1 = m_str + (v_in_NS ? 2 : 0);
    return {S, T, ssz, tsz, dp, delta, v_in_NS, m_t1, m_str};
}

bool valid_sf_d23(const Digraph& g, bool oriented) {
    for (int v = 0; v < g.n; v++) {
        int dp = g.dp(v);
        if (dp < 2 || dp > 3) return false;
        if (g.in[v] == 0) return false;
        if (oriented && (g.out[v] & g.in[v])) return false;
    }
    return true;
}

Digraph random_d23(int n, bool oriented, mt19937& rng) {
    for (int tries = 0; tries < 5000; tries++) {
        Digraph g(n);
        for (int u = 0; u < n; u++) {
            int target = 2 + (rng() % 2);
            vector<int> cand;
            for (int v = 0; v < n; v++) if (v != u) {
                if (oriented && g.has(v, u)) continue;
                cand.push_back(v);
            }
            if ((int)cand.size() < target) goto fail;
            shuffle(cand.begin(), cand.end(), rng);
            for (int i = 0; i < target; i++) g.add(u, cand[i]);
        }
        if (valid_sf_d23(g, oriented)) return g;
        fail:;
    }
    return Digraph(0);
}

void sa_target1(int n, bool oriented, int target_delta, int restarts, int steps, uint32_t seed) {
    mt19937 rng(seed);
    int best_m = 999;
    int best_max_m = 999;
    int hit_target = 0;
    Digraph best_g;
    for (int r = 0; r < restarts; r++) {
        Digraph g = random_d23(n, oriented, rng);
        if (g.n == 0) continue;
        auto score = [&](const Digraph& h) -> pair<int, int> {
            int min_d = 999;
            vector<VInfo> vi(h.n);
            for (int v = 0; v < h.n; v++) { vi[v] = eval_v(h, v); min_d = min(min_d, vi[v].delta); }
            int min_m_at_argmin = 999;
            int max_m_all = -999;
            for (int v = 0; v < h.n; v++) {
                max_m_all = max(max_m_all, vi[v].margin_t1_exact);
                if (vi[v].delta == min_d) min_m_at_argmin = min(min_m_at_argmin, vi[v].margin_t1_exact);
            }
            int pen = abs(min_d - target_delta) * 100 + min_m_at_argmin * 10 + max_m_all;
            return {pen, min_m_at_argmin};
        };
        auto cur = score(g);
        for (int st = 0; st < steps; st++) {
            int u = rng() % n;
            int op = rng() % 3;
            Digraph h = g;
            int dp = h.dp(u);
            if (op == 0) {
                vector<int> outs, nonouts;
                for (int v = 0; v < n; v++) if (v != u) {
                    if (h.has(u, v)) outs.push_back(v);
                    else if (!oriented || !h.has(v, u)) nonouts.push_back(v);
                }
                if (outs.empty() || nonouts.empty()) continue;
                int a = outs[rng() % outs.size()];
                int b = nonouts[rng() % nonouts.size()];
                h.rem(u, a); h.add(u, b);
            } else if (op == 1 && dp == 2) {
                vector<int> nonouts;
                for (int v = 0; v < n; v++) if (v != u && !h.has(u, v)) {
                    if (!oriented || !h.has(v, u)) nonouts.push_back(v);
                }
                if (nonouts.empty()) continue;
                h.add(u, nonouts[rng() % nonouts.size()]);
            } else if (op == 2 && dp == 3) {
                vector<int> outs;
                for (int v = 0; v < n; v++) if (h.has(u, v)) outs.push_back(v);
                h.rem(u, outs[rng() % outs.size()]);
            } else continue;
            if (!valid_sf_d23(h, oriented)) continue;
            auto nxt = score(h);
            double T = max(0.2, 5.0 * (1.0 - (double)st / steps));
            if (nxt.first <= cur.first || uniform_real_distribution<>(0,1)(rng) < exp((cur.first - nxt.first)/T)) {
                g = h; cur = nxt;
                int min_d = 999, min_m = 999, max_m = -999;
                for (int v = 0; v < n; v++) {
                    auto vi = eval_v(g, v);
                    min_d = min(min_d, vi.delta);
                    max_m = max(max_m, vi.margin_t1_exact);
                }
                if (min_d == target_delta) {
                    hit_target++;
                    for (int v = 0; v < n; v++) {
                        auto vi = eval_v(g, v);
                        if (vi.delta == min_d) min_m = min(min_m, vi.margin_t1_exact);
                    }
                    if (min_m < best_m || (min_m == best_m && max_m < best_max_m)) {
                        best_m = min_m; best_max_m = max_m; best_g = g;
                    }
                }
            }
        }
    }
    cout << (oriented ? "ORI" : "DIG") << " n=" << n << " target_D*=" << target_delta
         << " hits=" << hit_target << " best_argmin_m_t1=" << best_m
         << " best_max_m=" << best_max_m << "\n";
    if (best_m < 0 && best_g.n > 0) {
        cout << "  !!! COUNTEREXAMPLE TO ARGMIN FOUND !!!\n";
        for (int v = 0; v < best_g.n; v++) {
            auto vi = eval_v(best_g, v);
            cout << "    v=" << v << " dp=" << vi.dp << " S=" << vi.ssz << " T=" << vi.tsz
                 << " D=" << vi.delta << " v_in_NS=" << vi.v_in_NS << " m_t1=" << vi.margin_t1_exact << " out:";
            for (int u = 0; u < best_g.n; u++) if (best_g.has(v, u)) cout << " " << u;
            cout << "\n";
        }
    }
}

vector<uint32_t> all_qks(const Digraph& g) {
    int n = g.n;
    uint32_t all = (1u<<n) - 1;
    vector<uint32_t> qks;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t banned) {
        if (idx == n) {
            if (Q == 0) return;
            uint32_t cov1 = Q;
            uint32_t t = Q;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; cov1 |= g.out[u]; }
            uint32_t cov2 = cov1;
            t = cov1;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; cov2 |= g.out[u]; }
            if (cov2 == all) qks.push_back(Q);
            return;
        }
        dfs(idx + 1, Q, banned);
        if (!(banned & (1u<<idx))) {
            dfs(idx + 1, Q | (1u<<idx), banned | g.out[idx] | g.in[idx] | (1u<<idx));
        }
    };
    dfs(0, 0, 0);
    return qks;
}

void test_2okp_cover(int n, int trials, bool allow_digons, uint32_t seed) {
    mt19937 rng(seed);
    int tested = 0, fail_disjoint_cover = 0, fail_any_cover = 0;
    for (int tr = 0; tr < trials; tr++) {
        Digraph g(n);
        int k = 1 + rng() % (n - 1);
        bool use_bip = (tr % 2 == 0);
        auto fill_okp = [&](int L, int R) {
            if (!use_bip) {
                for (int u = L; u < R; u++)
                    for (int v = u + 1; v < R; v++)
                        if (rng() % 2) g.add(u, v);
            } else {
                int mid = L + (R - L) / 2;
                for (int u = L; u < mid; u++)
                    for (int v = mid; v < R; v++) {
                        int r = rng() % (allow_digons ? 4 : 3);
                        if (r == 1) g.add(u, v);
                        else if (r == 2) g.add(v, u);
                        else if (r == 3) { g.add(u, v); g.add(v, u); }
                    }
            }
        };
        fill_okp(0, k);
        fill_okp(k, n);
        for (int u = 0; u < k; u++)
            for (int v = k; v < n; v++) {
                int r = rng() % (allow_digons ? 4 : 3);
                if (r == 1) g.add(u, v);
                else if (r == 2) g.add(v, u);
                else if (r == 3) { g.add(u, v); g.add(v, u); }
            }
        bool sf = true;
        for (int v = 0; v < n; v++) if (g.in[v] == 0) { sf = false; break; }
        if (!sf) continue;
        tested++;
        auto qks = all_qks(g);
        uint32_t all = (1u<<n) - 1;
        vector<uint32_t> np(qks.size());
        for (size_t i = 0; i < qks.size(); i++) {
            uint32_t c = qks[i], t = qks[i];
            while (t) { int u = __builtin_ctz(t); t &= t - 1; c |= g.out[u]; }
            np[i] = c;
        }
        bool ok_disj = false, ok_any = false;
        for (size_t i = 0; i < qks.size() && !ok_disj; i++) {
            for (size_t j = i; j < qks.size(); j++) {
                if ((np[i] | np[j]) == all) {
                    ok_any = true;
                    if ((qks[i] & qks[j]) == 0) { ok_disj = true; break; }
                }
            }
        }
        if (!ok_disj) {
            fail_disjoint_cover++;
            if (fail_disjoint_cover == 1) {
                cout << "  FIRST 2-OKP FAIL DISJOINT COVER (n=" << n << ", dig=" << allow_digons << ", k=" << k << ", ok_any=" << ok_any << ", #QKs=" << qks.size() << "):\n";
                for (int u = 0; u < n; u++) {
                    cout << "    " << u << ":";
                    for (int v = 0; v < n; v++) if (g.has(u, v)) cout << " " << v;
                    cout << "\n";
                }
            }
        }
        if (!ok_any) fail_any_cover++;
    }
    cout << "2-OKP n=" << n << " dig=" << allow_digons << " tested=" << tested
         << " fail_disj=" << fail_disjoint_cover << " fail_any=" << fail_any_cover << "\n";
}

int main() {
    cout << "=== PART A: Target 1 Delta* in {0, 1} ===\n";
    for (int n : {7, 8, 9, 10, 12}) {
        sa_target1(n, false, 0, 20, 3000, 100 + n);
        sa_target1(n, true,  1, 20, 3000, 200 + n);
        sa_target1(n, false, 1, 20, 3000, 300 + n);
    }
    cout << "=== PART B: Target 2 2-OKP 2-disjoint-QK N+-cover ===\n";
    for (int n : {5, 6, 7, 8, 9, 10}) {
        test_2okp_cover(n, 3000, false, 400 + n);
        test_2okp_cover(n, 3000, true,  500 + n);
    }
    return 0;
}
