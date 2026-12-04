#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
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

int eval_graph(const Digraph& D, int* worst_v = nullptr) {
    int mx = -1e9, arg = -1;
    for (int v = 0; v < D.n; ++v) {
        auto info = compute_uinfo(D, v);
        int m = compute_upp_margin(D, v, info);
        if (m > mx) { mx = m; arg = v; }
    }
    if (worst_v) *worst_v = arg;
    return mx;
}

int main() {
    cout << "=== 1. C_3[I_r] + q*p(prev-t) ===\n";
    for (int r = 2; r <= 4; ++r) {
        int q = 6 - r;
        for (int t = 1; t <= r; ++t) {
            int k = 3;
            int n = k * r * (1 + q);
            Digraph D(n);
            auto hub = [&](int lay, int i) { return lay * r + i; };
            auto part = [&](int lay, int i, int j) { return k * r + (lay * r + i) * q + j; };
            for (int lay = 0; lay < k; ++lay) {
                int nxt = (lay + 1) % k, prv = (lay + k - 1) % k;
                for (int i = 0; i < r; ++i) {
                    int h = hub(lay, i);
                    for (int i2 = 0; i2 < r; ++i2) D.add_arc(h, hub(nxt, i2));
                    for (int j = 0; j < q; ++j) {
                        int p = part(lay, i, j);
                        D.add_arc(h, p);
                        for (int i2 = 0; i2 < t; ++i2) D.add_arc(p, hub(prv, i2));
                    }
                }
            }
            int arg = -1;
            int mx = eval_graph(D, &arg);
            cout << "C_3[I_" << r << "]+" << q << "p(prev-" << t << "): max_U++=" << mx
                 << " at v=" << arg << (arg < k * r ? " (hub)" : " (part)") << "\n";
        }
    }

    cout << "\n=== 2. Random Search Over Mixed-Profile Layered Digraphs (Delta^+ <= 6) ===\n";
    mt19937 rng(777);
    int best_overall = 1e9;
    int valid_cnt = 0;
    for (int trial = 0; trial < 30000; ++trial) {
        int k = 3 + (trial % 2);
        int H = 2 + (rng() % 5);
        vector<int> q(H);
        vector<vector<int>> hub_out(H);
        int tot_p_per_layer = 0;
        for (int i = 0; i < H; ++i) {
            q[i] = 2 + (rng() % 3);
            int dh = min(H, 6 - q[i]);
            q[i] = 6 - dh;
            tot_p_per_layer += q[i];
            vector<int> cand(H);
            iota(cand.begin(), cand.end(), 0);
            shuffle(cand.begin(), cand.end(), rng);
            cand.resize(dh);
            hub_out[i] = cand;
        }
        int pt_mode = rng() % 3;
        int t_sz = 1 + (rng() % min(H, 3));
        int n = k * (H + tot_p_per_layer);
        Digraph D(n);
        vector<vector<int>> p_start(k, vector<int>(H));
        int cur = k * H;
        for (int lay = 0; lay < k; ++lay)
            for (int i = 0; i < H; ++i) { p_start[lay][i] = cur; cur += q[i]; }

        for (int lay = 0; lay < k; ++lay) {
            int nxt = (lay + 1) % k, prv = (lay + k - 1) % k;
            for (int i = 0; i < H; ++i) {
                int h = lay * H + i;
                for (int j : hub_out[i]) D.add_arc(h, nxt * H + j);
                for (int p_off = 0; p_off < q[i]; ++p_off) {
                    int p = p_start[lay][i] + p_off;
                    D.add_arc(h, p);
                    if (pt_mode == 0) {
                        for (int j = 0; j < t_sz; ++j) D.add_arc(p, prv * H + j);
                    } else if (pt_mode == 1) {
                        D.add_arc(p, prv * H + (i % t_sz));
                    } else {
                        D.add_arc(p, prv * H + 0);
                        if (H >= 2 && (p_off % 2 == 1)) D.add_arc(p, prv * H + 1);
                    }
                }
            }
        }
        if (!D.source_free() || !D.sink_free() || D.max_out() > 6) continue;
        valid_cnt++;
        int mx = -1e9;
        for (int i = 0; i < H; ++i) {
            auto info = compute_uinfo(D, i);
            mx = max(mx, compute_upp_margin(D, i, info));
            if (mx >= best_overall) break;
            for (int p_off = 0; p_off < q[i]; ++p_off) {
                int p = p_start[0][i] + p_off;
                auto pinfo = compute_uinfo(D, p);
                mx = max(mx, compute_upp_margin(D, p, pinfo));
                if (mx >= best_overall) break;
            }
            if (mx >= best_overall) break;
        }
        if (mx < best_overall) {
            best_overall = mx;
            cout << "New best max_U++ = " << mx << " (k=" << k << " H=" << H << " n=" << n
                 << " pt_mode=" << pt_mode << " t_sz=" << t_sz << " q=[";
            for (int i = 0; i < H; ++i) cout << (i ? "," : "") << q[i];
            cout << "])\n";
            if (mx < 0) {
                int full_mx = eval_graph(D);
                cout << "  FULL GRAPH CHECK max_U++ = " << full_mx << " !!\n";
                if (full_mx < 0) {
                    cout << "  *** GENUINE SINK-FREE DELTA^+ <= 6 U++ COUNTEREXAMPLE FOUND!! ***\n";
                    for (int i = 0; i < H; ++i) {
                        cout << "  hub " << i << " (q=" << q[i] << ") -> {";
                        for (int j : hub_out[i]) cout << j << " ";
                        cout << "}\n";
                    }
                    break;
                }
            }
        }
    }
    cout << "Valid mixed layered trials: " << valid_cnt << ", best max_U++ = " << best_overall << "\n";
    return 0;
}
