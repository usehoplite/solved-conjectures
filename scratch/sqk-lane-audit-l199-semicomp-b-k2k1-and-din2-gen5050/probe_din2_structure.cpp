#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    uint32_t undir[20];
};

void rebuild(Digraph &D) {
    int n = D.n;
    for (int i = 0; i < n; ++i) D.out[i] = D.undir[i] = 0;
    for (int i = 0; i < n; ++i) {
        uint32_t m = D.in[i];
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            D.out[u] |= (1u << i);
            D.undir[u] |= (1u << i);
            D.undir[i] |= (1u << u);
        }
    }
}

vector<pair<uint32_t, uint32_t>> get_qks(const Digraph &D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    vector<pair<uint32_t, uint32_t>> qks;
    function<void(int, uint32_t, uint32_t)> gen = [&](int idx, uint32_t cur, uint32_t forbid) {
        if (cur) {
            uint32_t Np = cur, m = cur;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; Np |= D.out[u]; }
            uint32_t r2 = Np; m = Np & ~cur;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; r2 |= D.out[u]; }
            if (r2 == full) qks.push_back({cur, Np});
        }
        for (int v = idx; v < n; ++v) {
            if ((forbid >> v) & 1) continue;
            gen(v + 1, cur | (1u << v), forbid | (1u << v) | D.undir[v]);
        }
    };
    gen(0, 0, 0);
    return qks;
}

int main() {
    for (int n = 3; n <= 5; ++n) {
        vector<vector<uint32_t>> choices(n);
        for (int v = 0; v < n; ++v) {
            for (int u = 0; u < n; ++u) if (u != v) choices[v].push_back(1u << u);
            for (int u = 0; u < n; ++u) if (u != v)
                for (int w = u + 1; w < n; ++w) if (w != v)
                    choices[v].push_back((1u << u) | (1u << w));
        }
        long long total = 0, sp_esc = 0, every_qk_fail = 0;
        Digraph D; D.n = n;
        uint32_t full = (1u << n) - 1;
        function<void(int)> dfs = [&](int v) {
            if (v == n) {
                rebuild(D);
                total++;
                auto qks = get_qks(D);
                int m = qks.size();
                bool any_sp = false;
                bool all_have_partner = true;
                for (int i = 0; i < m; ++i) {
                    bool has_p = false;
                    for (int j = 0; j < m; ++j) {
                        if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full) {
                            has_p = true;
                            any_sp = true;
                            break;
                        }
                    }
                    if (!has_p) all_have_partner = false;
                }
                if (!any_sp) sp_esc++;
                if (!all_have_partner) every_qk_fail++;
                return;
            }
            for (uint32_t mask : choices[v]) { D.in[v] = mask; dfs(v + 1); }
        };
        dfs(0);
        cout << "EXHAUSTIVE ALL SF n=" << n << " Delta^-<=2: total=" << total
             << " StrongP_esc=" << sp_esc
             << " EveryQK_has_partner_fail=" << every_qk_fail << "\n";
    }

    mt19937 rng(99);
    for (int n = 6; n <= 10; ++n) {
        int trials = (n <= 8 ? 3000 : 1000);
        int sp_esc = 0, eqk_fail = 0;
        uint32_t full = (1u << n) - 1;
        for (int t = 0; t < trials; ++t) {
            Digraph D; D.n = n;
            for (int v = 0; v < n; ++v) {
                int d = (t % 2 == 0) ? 2 : (1 + rng() % 2);
                vector<int> c;
                for (int u = 0; u < n; ++u) if (u != v) c.push_back(u);
                shuffle(c.begin(), c.end(), rng);
                D.in[v] = 0;
                for (int k = 0; k < d; ++k) D.in[v] |= (1u << c[k]);
            }
            rebuild(D);
            auto qks = get_qks(D);
            int m = qks.size();
            bool any_sp = false, all_p = true;
            for (int i = 0; i < m; ++i) {
                bool hp = false;
                for (int j = 0; j < m; ++j) {
                    if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full) {
                        hp = true; any_sp = true; break;
                    }
                }
                if (!hp) all_p = false;
            }
            if (!any_sp) sp_esc++;
            if (!all_p) eqk_fail++;
        }
        cout << "RANDOM ALL SF n=" << n << ": trials=" << trials
             << " StrongP_esc=" << sp_esc << " EveryQK_fail=" << eqk_fail << "\n";
    }
    return 0;
}
