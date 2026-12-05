#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n_=0): n(n_) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add(int u, int v) { out[u] |= (1u<<v); in[v] |= (1u<<u); }
};

bool is_sc(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u<<n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != all) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == all;
}

bool has_strong_p(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u<<n) - 1;
    vector<pair<uint32_t, uint32_t>> qks;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t mask, uint32_t forb) {
        if (idx == n) {
            if (!mask) return;
            uint32_t n1 = mask, m = mask;
            while (m) { int u = __builtin_ctz(m); m &= m-1; n1 |= D.out[u]; }
            uint32_t n2 = n1, m1 = n1;
            while (m1) { int u = __builtin_ctz(m1); m1 &= m1-1; n2 |= D.out[u]; }
            if (n2 == all) qks.push_back({mask, n1});
            return;
        }
        dfs(idx + 1, mask, forb);
        if (!(forb & (1u << idx))) {
            dfs(idx + 1, mask | (1u << idx), forb | D.out[idx] | D.in[idx]);
        }
    };
    dfs(0, 0, 0);
    int sz = (int)qks.size();
    for (int i = 0; i < sz; ++i)
        for (int j = i + 1; j < sz; ++j)
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == all)
                return true;
    return false;
}

void print_digraph(const Digraph& D) {
    cout << "n=" << D.n << " arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v) if (D.out[u] & (1u<<v)) {
            if (!first) cout << ",";
            cout << "(" << u << "," << v << ")";
            first = false;
        }
    cout << "]\n";
}

int main() {
    cout << "=== Target 3: Exhaustive Delta^+ <= 2 Strong P Check ===\n";
    for (int n = 2; n <= 5; ++n) {
        vector<vector<uint32_t>> opts(n);
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) if (v != u) {
                opts[u].push_back(1u << v);
                for (int w = v + 1; w < n; ++w) if (w != u)
                    opts[u].push_back((1u << v) | (1u << w));
            }
        }
        long long sc_cnt = 0, fail_cnt = 0, ori_sc_cnt = 0, ori_fail_cnt = 0;
        bool printed_gen = false, printed_ori = false;
        Digraph D(n);
        function<void(int)> rec = [&](int u) {
            if (u == n) {
                if (!is_sc(D)) return;
                sc_cnt++;
                bool ori = true;
                for (int i = 0; i < n && ori; ++i) if (D.out[i] & D.in[i]) ori = false;
                if (ori) ori_sc_cnt++;
                if (!has_strong_p(D)) {
                    fail_cnt++;
                    if (!printed_gen) { cout << "  [GEN FAIL n=" << n << "] "; print_digraph(D); printed_gen = true; }
                    if (ori) {
                        ori_fail_cnt++;
                        if (!printed_ori) { cout << "  [ORI FAIL n=" << n << "] "; print_digraph(D); printed_ori = true; }
                    }
                }
                return;
            }
            for (uint32_t m : opts[u]) {
                D.out[u] = m;
                uint32_t mm = m;
                while (mm) { int v = __builtin_ctz(mm); mm &= mm-1; D.in[v] |= (1u<<u); }
                rec(u + 1);
                mm = m;
                while (mm) { int v = __builtin_ctz(mm); mm &= mm-1; D.in[v] &= ~(1u<<u); }
            }
            D.out[u] = 0;
        };
        rec(0);
        cout << "n=" << n << ": gen_SC=" << sc_cnt << " fails=" << fail_cnt
             << " | ori_SC=" << ori_sc_cnt << " ori_fails=" << ori_fail_cnt << "\n";
    }
    // Exhaustive n=6 oriented SC Delta^+ <= 2
    {
        int n = 6;
        vector<vector<uint32_t>> opts(n);
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v) if (v != u) {
                opts[u].push_back(1u << v);
                for (int w = v + 1; w < n; ++w) if (w != u)
                    opts[u].push_back((1u << v) | (1u << w));
            }
        long long ori_sc_cnt = 0, ori_fail_cnt = 0;
        bool printed_ori = false;
        Digraph D(n);
        function<void(int)> rec = [&](int u) {
            if (u == n) {
                if (!is_sc(D)) return;
                ori_sc_cnt++;
                if (!has_strong_p(D)) {
                    ori_fail_cnt++;
                    if (!printed_ori) { cout << "  [ORI FAIL n=6] "; print_digraph(D); printed_ori = true; }
                }
                return;
            }
            for (uint32_t m : opts[u]) {
                if (m & D.in[u]) continue;
                D.out[u] = m;
                uint32_t mm = m;
                while (mm) { int v = __builtin_ctz(mm); mm &= mm-1; D.in[v] |= (1u<<u); }
                rec(u + 1);
                mm = m;
                while (mm) { int v = __builtin_ctz(mm); mm &= mm-1; D.in[v] &= ~(1u<<u); }
            }
            D.out[u] = 0;
        };
        rec(0);
        cout << "n=6 (exhaustive ori SC Delta^+<=2): ori_SC=" << ori_sc_cnt << " ori_fails=" << ori_fail_cnt << "\n";
    }
    // Random sampling for n=7..12
    mt19937 rng(215001);
    for (int n = 7; n <= 12; ++n) {
        int trials = (n <= 10 ? 4000 : 1500);
        int gen_sc = 0, gen_fail = 0, ori_sc = 0, ori_fail = 0;
        bool pgen = false, pori = false;
        for (int mode = 0; mode < 2; ++mode) {
            int found = 0, attempts = 0;
            while (found < trials && attempts < trials * 50) {
                attempts++;
                Digraph D(n);
                vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
                shuffle(perm.begin(), perm.end(), rng);
                for (int i = 0; i < n; ++i) D.add(perm[i], perm[(i+1)%n]);
                double p = (rng() % 3 == 0) ? 0.35 : ((rng() % 2 == 0) ? 0.65 : 0.95);
                for (int u = 0; u < n; ++u) {
                    if ((double)(rng() % 1000) / 1000.0 < p) {
                        vector<int> cand;
                        for (int v = 0; v < n; ++v) {
                            if (v == u || (D.out[u] & (1u<<v))) continue;
                            if (mode == 0 && (D.out[v] & (1u<<u))) continue;
                            cand.push_back(v);
                        }
                        if (!cand.empty()) D.add(u, cand[rng() % cand.size()]);
                    }
                }
                if (!is_sc(D)) continue;
                found++;
                bool ok = has_strong_p(D);
                if (mode == 0) {
                    ori_sc++;
                    if (!ok) { ori_fail++; if (!pori) { cout << "  [ORI FAIL n=" << n << "] "; print_digraph(D); pori = true; } }
                } else {
                    gen_sc++;
                    if (!ok) { gen_fail++; if (!pgen) { cout << "  [GEN FAIL n=" << n << "] "; print_digraph(D); pgen = true; } }
                }
            }
        }
        cout << "n=" << n << " (sampled): ori_SC=" << ori_sc << " ori_fails=" << ori_fail
             << " | gen_SC=" << gen_sc << " gen_fails=" << gen_fail << "\n";
    }
    return 0;
}
