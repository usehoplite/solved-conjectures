#include <algorithm>
#include <cstdint>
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
    bool has_arc(int u, int v) const {
        for (int x : out[u]) if (x == v) return true;
        return false;
    }
    bool source_free() const {
        for (int v = 0; v < n; ++v) if (in[v].empty()) return false;
        return true;
    }
    bool sink_free() const {
        for (int v = 0; v < n; ++v) if (out[v].empty()) return false;
        return true;
    }
    int max_in() const {
        int m = 0;
        for (int v = 0; v < n; ++v) m = max(m, (int)in[v].size());
        return m;
    }
    int max_out() const {
        int m = 0;
        for (int v = 0; v < n; ++v) m = max(m, (int)out[v].size());
        return m;
    }
};

struct UInfo {
    vector<int> S, T;
    int delta;
    int uplus_margin; // 1 - (|S| - d+(v) - |T|)
    int a1;           // 1 iff v not in N+(S)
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
        for (int u : D.in[x]) {
            if (!in_Np[u]) { ok = false; break; }
        }
        if (ok) {
            S.push_back(x);
            in_S[x] = 1;
        }
    }

    vector<int> T;
    vector<char> in_T(n, 0);
    int a1 = 1;
    for (int s : S) {
        for (int y : D.out[s]) {
            if (y == v) a1 = 0;
            if (!in_Np[y] && !in_S[y] && !in_T[y]) {
                in_T[y] = 1;
                T.push_back(y);
            }
        }
    }
    int d = (int)D.out[v].size();
    int delta = (int)S.size() - d;
    int margin = 1 - (delta - (int)T.size());
    return {S, T, delta, margin, a1};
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
    if (M > 64) return info.uplus_margin; // fallback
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
    uint64_t all_cov = 0;
    for (int i = 0; i < k; ++i) all_cov |= cov[i];
    if (all_cov != full) return -999;

    uint64_t cur_cov = 0;
    int forced = 0;
    vector<char> is_forced(k, 0);
    for (int bit = 0; bit < M; ++bit) {
        int cnt = 0, last = -1;
        for (int i = 0; i < k; ++i) {
            if ((cov[i] >> bit) & 1ULL) { cnt++; last = i; }
        }
        if (cnt == 1 && !is_forced[last]) {
            is_forced[last] = 1;
            forced++;
            cur_cov |= cov[last];
        }
    }
    vector<int> rem;
    for (int i = 0; i < k; ++i) {
        if (!is_forced[i] && (cov[i] & ~cur_cov) != 0) rem.push_back(i);
    }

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

bool verify_din5_discharging(const Digraph& D) {
    int n = D.n;
    vector<UInfo> infos(n);
    vector<int> A_cnt(n, 0);
    bool all_fail_uplus = true;
    for (int v = 0; v < n; ++v) {
        infos[v] = compute_uinfo(D, v);
        if (infos[v].uplus_margin >= 0) all_fail_uplus = false;
        for (int s : infos[v].S) A_cnt[s]++;
    }
    if (all_fail_uplus) {
        cerr << "COUNTEREXAMPLE TO DIGON DELTA^-<=5 U+ FOUND!\n";
        return false;
    }
    for (int x = 0; x < n; ++x) {
        int mn = 1e9;
        for (int u : D.in[x]) mn = min(mn, (int)D.in[u].size());
        if (A_cnt[x] > mn) {
            cerr << "LEMMA 1 VIOLATION!\n";
            return false;
        }
    }
    return true;
}

int main() {
    mt19937 rng(12345);

    cout << "=== 1. Stress-Testing Theorem 2.1 (Digon-Bearing Sink-Free Delta^- <= 5) ===\n";
    int tested = 0, min_max_uplus = 1e9;
    for (int t = 0; t < 20000; ++t) {
        int n = 6 + (t % 25);
        Digraph D(n);
        if (t % 3 == 0) {
            int hubs = max(2, n / 4);
            for (int i = 0; i < hubs; ++i) {
                D.add_arc(i, (i + 1) % hubs);
                if (hubs >= 3 && (rng() % 2)) D.add_arc(i, (i + 2) % hubs);
            }
            for (int v = hubs; v < n; ++v) {
                int h = rng() % hubs;
                D.add_arc(h, v);
                if ((int)D.in[h].size() < 5 && (rng() % 10 < 8)) {
                    D.add_arc(v, h);
                } else {
                    int h2 = rng() % hubs;
                    if ((int)D.in[h2].size() < 5) D.add_arc(v, h2);
                    else D.add_arc(v, (v == hubs ? (hubs + 1 < n ? hubs + 1 : h) : hubs));
                }
            }
            for (int v = 0; v < n; ++v) {
                if (D.out[v].empty()) {
                    for (int u = 0; u < n; ++u) {
                        if (u != v && (int)D.in[u].size() < 5) { D.add_arc(v, u); break; }
                    }
                }
            }
        } else {
            for (int v = 0; v < n; ++v) {
                int deg = 1 + (rng() % 5);
                for (int k = 0; k < deg; ++k) {
                    int u = rng() % n;
                    if (u != v) D.add_arc(u, v);
                }
            }
            for (int v = 0; v < n; ++v) {
                if (D.out[v].empty()) {
                    for (int tries = 0; tries < 20; ++tries) {
                        int u = rng() % n;
                        if (u != v && (int)D.in[u].size() < 5) { D.add_arc(v, u); break; }
                    }
                }
            }
        }
        if (!D.source_free() || !D.sink_free() || D.max_in() > 5) continue;
        if (!verify_din5_discharging(D)) return 1;
        int mx = -1e9;
        for (int v = 0; v < n; ++v) mx = max(mx, compute_uinfo(D, v).uplus_margin);
        min_max_uplus = min(min_max_uplus, mx);
        tested++;
    }
    cout << "Tested " << tested << " digon-bearing sink-free Delta^- <= 5 digraphs: 0 failures, min max_U+ = "
         << min_max_uplus << "\n";

    cout << "\n=== 2. Probing Sink-Free Delta^+ <= 6 Tight Families under Airtight U++ ===\n";
    for (int k : {3, 4, 5}) {
        for (int r = 1; r <= 5; ++r) {
            int q = 6 - r;
            int n = k * r * (1 + q);
            Digraph D(n);
            auto hub = [&](int lay, int idx) { return lay * r + idx; };
            auto part = [&](int lay, int idx, int j) { return k * r + (lay * r + idx) * q + j; };
            for (int lay = 0; lay < k; ++lay) {
                int nxt = (lay + 1) % k;
                int prv = (lay + k - 1) % k;
                for (int i = 0; i < r; ++i) {
                    int h = hub(lay, i);
                    for (int i2 = 0; i2 < r; ++i2) D.add_arc(h, hub(nxt, i2));
                    for (int j = 0; j < q; ++j) {
                        int p = part(lay, i, j);
                        D.add_arc(h, p);
                        for (int i2 = 0; i2 < r; ++i2) D.add_arc(p, hub(prv, i2));
                    }
                }
            }
            int mx_uplus = -1e9, mx_upp = -1e9;
            for (int v = 0; v < n; ++v) {
                auto info = compute_uinfo(D, v);
                mx_uplus = max(mx_uplus, info.uplus_margin);
                mx_upp = max(mx_upp, compute_upp_margin(D, v, info));
            }
            cout << "C_" << k << "[I_" << r << "]+" << q << "p(prev-all) n=" << n
                 << " D+=" << D.max_out() << " max_U+=" << mx_uplus << " max_U++=" << mx_upp << "\n";
        }
    }
    return 0;
}
