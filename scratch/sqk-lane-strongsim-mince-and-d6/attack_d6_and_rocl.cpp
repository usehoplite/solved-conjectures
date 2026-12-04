#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<vector<int>> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_), in(n_) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        for (int x : out[u]) if (x == v) return;
        out[u].push_back(v);
        in[v].push_back(u);
    }
    void del_arc(int u, int v) {
        auto& o = out[u];
        o.erase(remove(o.begin(), o.end(), v), o.end());
        auto& iv = in[v];
        iv.erase(remove(iv.begin(), iv.end(), u), iv.end());
    }
    bool has_arc(int u, int v) const {
        for (int x : out[u]) if (x == v) return true;
        return false;
    }
    int max_out() const {
        int m = 0;
        for (int v = 0; v < n; ++v) m = max(m, (int)out[v].size());
        return m;
    }
    bool source_free() const {
        for (int v = 0; v < n; ++v) if (in[v].empty()) return false;
        return true;
    }
    bool sink_free() const {
        for (int v = 0; v < n; ++v) if (out[v].empty()) return false;
        return true;
    }
};

struct UInfo {
    vector<int> S, T;
    int uplus_margin, a1;
};

UInfo compute_uinfo(const Digraph& D, int v) {
    int n = D.n;
    vector<char> in_Np(n, 0);
    in_Np[v] = 1;
    for (int x : D.out[v]) in_Np[x] = 1;
    vector<int> S;
    vector<char> in_S(n, 0);
    for (int x = 0; x < n; ++x) {
        if (in_Np[x]) continue;
        bool ok = true;
        for (int u : D.in[x]) if (!in_Np[u]) { ok = false; break; }
        if (ok) { S.push_back(x); in_S[x] = 1; }
    }
    vector<int> T;
    vector<char> in_T(n, 0);
    int a1 = 1;
    for (int s : S) {
        for (int y : D.out[s]) {
            if (y == v) a1 = 0;
            if (!in_Np[y] && !in_S[y] && !in_T[y]) { in_T[y] = 1; T.push_back(y); }
        }
    }
    int d = (int)D.out[v].size();
    return {S, T, 1 - ((int)S.size() - d - (int)T.size()), a1};
}

int compute_upp_margin(const Digraph& D, int v, const UInfo& info) {
    int k = (int)info.S.size();
    int d = (int)D.out[v].size();
    int t = (int)info.T.size();
    if (k == 0) return 1 - (0 - d - t);
    vector<int> targets;
    for (int x : info.T) targets.push_back(x);
    for (int x : info.S) targets.push_back(x);
    if (info.a1 == 0) {
        targets.push_back(v);
        for (int x : D.out[v]) targets.push_back(x);
    }
    int M = (int)targets.size();
    if (M > 64) return info.uplus_margin;
    vector<int> tidx(D.n, -1);
    for (int i = 0; i < M; ++i) tidx[targets[i]] = i;
    vector<uint64_t> cov(k, 0);
    vector<char> in_T(D.n, 0);
    for (int x : info.T) in_T[x] = 1;
    for (int i = 0; i < k; ++i) {
        int s = info.S[i];
        cov[i] |= (1ULL << (t + i));
        for (int x : D.out[s]) {
            if (in_T[x]) cov[i] |= (1ULL << tidx[x]);
            if (info.a1 == 0 && tidx[x] >= t + k) cov[i] |= (1ULL << tidx[x]);
            for (int y : D.out[x]) {
                int id = tidx[y];
                if (id >= t) cov[i] |= (1ULL << id);
            }
        }
    }
    uint64_t full = (M == 64) ? ~0ULL : ((1ULL << M) - 1ULL);
    uint64_t cur_cov = 0;
    int forced = 0;
    vector<char> is_forced(k, 0);
    for (int bit = 0; bit < M; ++bit) {
        int cnt = 0, last = -1;
        for (int i = 0; i < k; ++i) if ((cov[i] >> bit) & 1ULL) { cnt++; last = i; }
        if (cnt == 1 && !is_forced[last]) { is_forced[last] = 1; forced++; cur_cov |= cov[last]; }
    }
    vector<int> rem;
    for (int i = 0; i < k; ++i) if (!is_forced[i] && (cov[i] & ~cur_cov)) rem.push_back(i);
    int best = k;
    auto dfs = [&](auto& self, int idx, int used, uint64_t mask) -> void {
        if (used >= best) return;
        if (mask == full) { best = used; return; }
        if (idx == (int)rem.size()) return;
        uint64_t suf = mask;
        for (int j = idx; j < (int)rem.size(); ++j) suf |= cov[rem[j]];
        if (suf != full) return;
        int i = rem[idx];
        if (cov[i] & ~mask) self(self, idx + 1, used + 1, mask | cov[i]);
        self(self, idx + 1, used, mask);
    };
    dfs(dfs, 0, forced, cur_cov);
    return 1 - (best - d - t);
}

pair<int, int> eval_upp_score(const Digraph& D) {
    int mx = -1e9, cnt_nonneg = 0;
    for (int v = 0; v < D.n; ++v) {
        auto info = compute_uinfo(D, v);
        int m = compute_upp_margin(D, v, info);
        if (m > mx) mx = m;
        if (m >= 0) cnt_nonneg++;
    }
    return {mx, cnt_nonneg};
}

Digraph make_cay12_parity(int num_targets) {
    int m = 12, q = 3;
    Digraph D(m * (1 + q));
    int gens[3] = {1, 3, 7};
    for (int h = 0; h < m; ++h) {
        for (int g : gens) D.add_arc(h, (h + g) % m);
        for (int j = 0; j < q; ++j) {
            int p = m + h * q + j;
            D.add_arc(h, p);
            int par = h % 2;
            for (int t = 0; t < num_targets; ++t) {
                int tgt = (1 - par) + 2 * t;
                D.add_arc(p, tgt % m);
            }
        }
    }
    return D;
}

void test_rocl_fsqk() {
    cout << "=== Part 2: Testing Uniform RO-CL FSQK (E[|Q|]/n) on Oriented SC C_3 + k partners ===\n";
    mt19937 rng(99);
    for (int k : {2, 3, 4, 5, 6, 8}) {
        int n = 3 + k;
        Digraph D(n);
        D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
        for (int j = 0; j < k; ++j) {
            int p = 3 + j;
            D.add_arc(0, p);
            D.add_arc(p, 1);
        }
        int samples = 20000;
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        long long sum_sz = 0;
        vector<long long> inc(n, 0), cov(n, 0);
        for (int s = 0; s < samples; ++s) {
            shuffle(perm.begin(), perm.end(), rng);
            vector<char> rem(n, 1);
            vector<int> chosen;
            for (int v : perm) {
                if (rem[v]) {
                    chosen.push_back(v);
                    rem[v] = 0;
                    for (int u : D.out[v]) rem[u] = 0;
                }
            }
            vector<char> inQ(n, 0);
            for (int i = (int)chosen.size() - 1; i >= 0; --i) {
                int v = chosen[i];
                bool blocked = false;
                for (int u : D.in[v]) if (inQ[u]) { blocked = true; break; }
                if (!blocked) inQ[v] = 1;
            }
            vector<char> inNp = inQ;
            int sz = 0;
            for (int v = 0; v < n; ++v) {
                if (inQ[v]) {
                    sz++; inc[v]++;
                    for (int u : D.out[v]) inNp[u] = 1;
                }
            }
            for (int v = 0; v < n; ++v) if (inNp[v]) cov[v]++;
            sum_sz += sz;
        }
        double avg_r = (double)sum_sz / ((double)samples * n);
        double max_inc = 0, min_cov = 1;
        for (int v = 0; v < n; ++v) {
            max_inc = max(max_inc, (double)inc[v] / samples);
            min_cov = min(min_cov, (double)cov[v] / samples);
        }
        cout << "C_3 + " << k << "p (n=" << n << "): E[|Q|]/n = " << fixed << setprecision(5)
             << avg_r << " max_inc=" << max_inc << " min_cov=" << min_cov << "\n";
    }
}

int main() {
    cout << "=== Part 1: Targeted Sink-Free Delta^+ <= 6 U++ Seeds + SA ===\n";
    for (int nt : {1, 2, 3}) {
        Digraph D = make_cay12_parity(nt);
        auto [mx, cnt] = eval_upp_score(D);
        int hub_mx = -1e9, part_mx = -1e9;
        for (int v = 0; v < 12; ++v) hub_mx = max(hub_mx, compute_upp_margin(D, v, compute_uinfo(D, v)));
        for (int v = 12; v < D.n; ++v) part_mx = max(part_mx, compute_upp_margin(D, v, compute_uinfo(D, v)));
        cout << "Cay(Z_12,{1,3,7})+3p(parity-" << nt << "): max_U++=" << mx
             << " (hub_max=" << hub_mx << ", part_max=" << part_mx
             << ", #nonneg=" << cnt << "/" << D.n << ")\n";
    }

    mt19937 rng(2026);
    for (int seed_nt : {1, 2}) {
        Digraph D = make_cay12_parity(seed_nt);
        auto best_sc = eval_upp_score(D);
        auto cur_sc = best_sc;
        int steps = 100000;
        for (int st = 0; st < steps; ++st) {
            int u = rng() % D.n;
            int mode = rng() % 3;
            int old_v = -1, new_v = -1;
            if (mode == 0 && (int)D.out[u].size() < 6) {
                new_v = rng() % D.n;
                if (new_v == u || D.has_arc(u, new_v)) continue;
                D.add_arc(u, new_v);
            } else if (mode == 1 && (int)D.out[u].size() >= 2) {
                old_v = D.out[u][rng() % D.out[u].size()];
                if ((int)D.in[old_v].size() <= 1) continue;
                D.del_arc(u, old_v);
            } else {
                old_v = D.out[u][rng() % D.out[u].size()];
                if ((int)D.in[old_v].size() <= 1) continue;
                new_v = rng() % D.n;
                if (new_v == u || new_v == old_v || D.has_arc(u, new_v)) continue;
                D.del_arc(u, old_v);
                D.add_arc(u, new_v);
            }
            auto sc = eval_upp_score(D);
            bool accept = (sc < cur_sc) || (sc == cur_sc && (rng() % 2 == 0))
                          || (sc.first == cur_sc.first && sc.second <= cur_sc.second + 2 && (rng() % 50 == 0));
            if (accept) {
                cur_sc = sc;
                if (sc < best_sc) {
                    best_sc = sc;
                    if (best_sc.first < 0) {
                        cout << "  *** FOUND COUNTEREXAMPLE FROM parity-" << seed_nt
                             << " AT STEP " << st << ": max_U++=" << best_sc.first << " ***\n";
                        break;
                    }
                }
            } else {
                if (new_v != -1) D.del_arc(u, new_v);
                if (old_v != -1) D.add_arc(u, old_v);
            }
        }
        cout << "SA from parity-" << seed_nt << " (" << steps << " steps): best=(max_U++="
             << best_sc.first << ", #nonneg=" << best_sc.second << ")\n";
    }

    cout << "\n";
    test_rocl_fsqk();
    return 0;
}
