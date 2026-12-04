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

vector<uint32_t> all_qks(const Digraph& g) {
    int n = g.n;
    uint32_t all = (1u<<n) - 1;
    vector<uint32_t> qks;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t banned) {
        if (idx == n) {
            if (Q == 0) return;
            uint32_t cov1 = Q, t = Q;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; cov1 |= g.out[u]; }
            uint32_t cov2 = cov1; t = cov1;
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

// Part 1: SA trying to break 2-disjoint-QK N+-cover on 2-acyclic (2-OKP) digraphs!
void sa_2okp_disjoint_cover(int n, int k, bool allow_digons, int restarts, int steps, uint32_t seed) {
    mt19937 rng(seed);
    int best_pairs = 999999;
    Digraph best_g;
    for (int r = 0; r < restarts; r++) {
        Digraph g(n);
        for (int tries = 0; tries < 200; tries++) {
            g = Digraph(n);
            for (int u = 0; u < k; u++)
                for (int v = u + 1; v < k; v++) if (rng() % 2) g.add(u, v);
            for (int u = k; u < n; u++)
                for (int v = u + 1; v < n; v++) if (rng() % 2) g.add(u, v);
            for (int u = 0; u < k; u++)
                for (int v = k; v < n; v++) {
                    int rv = rng() % (allow_digons ? 4 : 3);
                    if (rv == 1) g.add(u, v);
                    else if (rv == 2) g.add(v, u);
                    else if (rv == 3) { g.add(u, v); g.add(v, u); }
                }
            bool sf = true;
            for (int v = 0; v < n; v++) if (g.in[v] == 0) sf = false;
            if (sf) break;
        }
        bool sf = true;
        for (int v = 0; v < n; v++) if (g.in[v] == 0) sf = false;
        if (!sf) continue;

        auto count_pairs = [&](const Digraph& h) -> int {
            auto qks = all_qks(h);
            uint32_t all = (1u<<n) - 1;
            vector<uint32_t> np(qks.size());
            for (size_t i = 0; i < qks.size(); i++) {
                uint32_t c = qks[i], t = qks[i];
                while (t) { int u = __builtin_ctz(t); t &= t - 1; c |= h.out[u]; }
                np[i] = c;
            }
            int cnt = 0;
            for (size_t i = 0; i < qks.size(); i++)
                for (size_t j = i + 1; j < qks.size(); j++)
                    if ((qks[i] & qks[j]) == 0 && (np[i] | np[j]) == all) cnt++;
            return cnt;
        };

        int cur = count_pairs(g);
        if (cur < best_pairs) { best_pairs = cur; best_g = g; }
        for (int st = 0; st < steps && best_pairs > 0; st++) {
            Digraph h = g;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool same_part = (u < k && v < k) || (u >= k && v >= k);
            if (same_part) {
                if (u > v) swap(u, v); // keep acyclic inside A1, A2
                if (h.has(u, v)) h.rem(u, v); else h.add(u, v);
            } else {
                if (!allow_digons) {
                    int rv = rng() % 3;
                    h.rem(u, v); h.rem(v, u);
                    if (rv == 1) h.add(u, v);
                    else if (rv == 2) h.add(v, u);
                } else {
                    if (h.has(u, v)) h.rem(u, v); else h.add(u, v);
                }
            }
            bool ok = true;
            for (int w = 0; w < n; w++) if (h.in[w] == 0) { ok = false; break; }
            if (!ok) continue;
            int nxt = count_pairs(h);
            double T = max(0.3, 3.0 * (1.0 - (double)st / steps));
            if (nxt <= cur || uniform_real_distribution<>(0,1)(rng) < exp((cur - nxt)/T)) {
                g = h; cur = nxt;
                if (cur < best_pairs) { best_pairs = cur; best_g = g; }
            }
        }
    }
    cout << "SA 2-ACYCLIC n=" << n << " k=" << k << " dig=" << allow_digons
         << " min_disj_cover_pairs=" << best_pairs << "\n";
    if (best_pairs == 0 && best_g.n > 0) {
        cout << "  !!! COUNTEREXAMPLE TO 2-DISJOINT-QK N+-COVER ON 2-ACYCLIC !!!\n";
        for (int u = 0; u < best_g.n; u++) {
            cout << "    " << u << ":";
            for (int v = 0; v < best_g.n; v++) if (best_g.has(u, v)) cout << " " << v;
            cout << "\n";
        }
    }
}

// Part 2: Check Delta^-(D)<=3 sink-defect sum for:
// (a) d^-(z)=1, b_max=1 (each non-sink has at most 1 sink out-neighbor)
// (b) d^-(z)>=2, b_max>=2
void test_delta_in_3_sinks(int nw, int nz, int mode, int trials, uint32_t seed) {
    // mode 0: d^-(z)=1, b_max=1; mode 1: d^-(z)=2, b_max arbitrary
    mt19937 rng(seed);
    int n = nw + nz;
    int tested = 0, fail_sum = 0, fail_exists = 0;
    int worst_sum = -999;
    for (int tr = 0; tr < trials; tr++) {
        Digraph g(n);
        // Build sink-free source-free D' on [0..nw-1] with Delta^-(D')<=3
        for (int v = 0; v < nw; v++) {
            int dm = 1 + rng() % 3;
            vector<int> cand;
            for (int u = 0; u < nw; u++) if (u != v) cand.push_back(u);
            shuffle(cand.begin(), cand.end(), rng);
            for (int i = 0; i < dm && i < (int)cand.size(); i++) g.add(cand[i], v);
        }
        bool ok = true;
        for (int v = 0; v < nw; v++) if (g.out[v] == 0) ok = false;
        if (!ok) continue;
        if (mode == 0) {
            // attach nz sinks with d-(z)=1 to distinct parents (b_max=1)
            if (nz > nw) continue;
            vector<int> p(nw); iota(p.begin(), p.end(), 0);
            shuffle(p.begin(), p.end(), rng);
            for (int i = 0; i < nz; i++) g.add(p[i], nw + i);
        } else {
            // attach nz sinks with d-(z)=2 (b_max arbitrary)
            for (int i = 0; i < nz; i++) {
                int a = rng() % nw, b = rng() % nw;
                while (b == a) b = rng() % nw;
                g.add(a, nw + i); g.add(b, nw + i);
            }
        }
        tested++;
        int sum_val = 0, min_val = 999;
        for (int r = 0; r < nw; r++) {
            uint32_t Np = g.out[r], Npc = Np | (1u<<r);
            int ssz = 0;
            for (int u = 0; u < n; u++) {
                if (Npc & (1u<<u)) continue;
                if (g.in[u] != 0 && (g.in[u] & ~Np) == 0) ssz++;
            }
            int val = ssz - g.dp(r) - 1;
            sum_val += val;
            min_val = min(min_val, ssz - g.dp(r));
        }
        if (sum_val >= 0) fail_sum++;
        if (min_val > 0) fail_exists++;
        worst_sum = max(worst_sum, sum_val);
    }
    cout << "Delta-<=3 mode=" << mode << " nw=" << nw << " nz=" << nz
         << " tested=" << tested << " fail_sum(>=0)=" << fail_sum
         << " fail_exists(|S|<=d+)=" << fail_exists << " worst_sum=" << worst_sum << "\n";
}

// Part 3: Test argmin_{v in W} (|S(v)| - d^+(v)) on b_max=1, Delta^+(D)<=3, a(v)>=2!
void test_bmax1_delta_plus_3(int nw, int nz, bool oriented, int trials, uint32_t seed) {
    mt19937 rng(seed);
    int n = nw + nz;
    int tested = 0, fail_argmin_t1 = 0, fail_any_t1 = 0;
    for (int tr = 0; tr < trials; tr++) {
        Digraph g(n);
        // Non-sinks [0..nw-1], sinks [nw..n-1]
        // Each v in W has a(v) in {2,3}, b(v) in {0,1}, a(v)+b(v)<=3
        for (int u = 0; u < nw; u++) {
            int a = 2 + (rng() % 2);
            int b = (a == 2 && nz > 0) ? (rng() % 2) : 0;
            vector<int> cand;
            for (int v = 0; v < nw; v++) if (v != u && (!oriented || !g.has(v, u))) cand.push_back(v);
            if ((int)cand.size() < a) goto nxt;
            shuffle(cand.begin(), cand.end(), rng);
            for (int i = 0; i < a; i++) g.add(u, cand[i]);
            if (b == 1) g.add(u, nw + (rng() % nz));
        }
        for (int v = 0; v < n; v++) if (g.in[v] == 0) goto nxt;
        tested++;
        {
            int min_d = 999, max_m = -999;
            vector<int> ds(nw), ms(nw);
            for (int v = 0; v < nw; v++) {
                uint32_t Np = g.out[v], Npc = Np | (1u<<v), S = 0;
                for (int u = 0; u < n; u++) {
                    if (Npc & (1u<<u)) continue;
                    if (g.in[u] != 0 && (g.in[u] & ~Np) == 0) S |= (1u<<u);
                }
                uint32_t NS = 0, tmp = S;
                while (tmp) { int s = __builtin_ctz(tmp); tmp &= tmp - 1; NS |= g.out[s]; }
                uint32_t T = NS & ~(Npc | S);
                bool vin = (NS >> v) & 1u;
                int d = __builtin_popcount(S) - g.dp(v);
                int m = __builtin_popcount(T) - d - 1 + (vin ? 2 : 0);
                ds[v] = d; ms[v] = m;
                min_d = min(min_d, d);
                max_m = max(max_m, m);
            }
            int best_m_at_min = -999;
            for (int v = 0; v < nw; v++) if (ds[v] == min_d) best_m_at_min = max(best_m_at_min, ms[v]);
            if (best_m_at_min < 0) fail_argmin_t1++;
            if (max_m < 0) fail_any_t1++;
        }
        nxt:;
    }
    cout << "b_max=1 Delta+<=3 " << (oriented?"ORI":"DIG") << " nw=" << nw << " nz=" << nz
         << " tested=" << tested << " fail_argmin_t1=" << fail_argmin_t1
         << " fail_any_t1=" << fail_any_t1 << "\n";
}

int main() {
    cout << "=== PART 1: SA 2-ACYCLIC 2-disjoint-QK N+-cover ===\n";
    for (int n : {6, 7, 8, 9, 10}) {
        sa_2okp_disjoint_cover(n, n/2, false, 15, 2000, 1000 + n);
        sa_2okp_disjoint_cover(n, n/2, true,  15, 2000, 2000 + n);
    }
    cout << "=== PART 2: Delta^-<=3 sink-defect sum ===\n";
    for (int nw : {6, 8, 10}) {
        test_delta_in_3_sinks(nw, nw, 0, 5000, 3000 + nw);
        test_delta_in_3_sinks(nw, nw, 1, 5000, 4000 + nw);
        test_delta_in_3_sinks(nw, 2*nw, 1, 5000, 5000 + nw);
    }
    cout << "=== PART 3: b_max=1 Delta^+<=3 argmin_W (|S|-d+) ===\n";
    for (int nw : {6, 8, 10}) {
        test_bmax1_delta_plus_3(nw, 2, true,  5000, 6000 + nw);
        test_bmax1_delta_plus_3(nw, 2, false, 5000, 7000 + nw);
    }
    return 0;
}
