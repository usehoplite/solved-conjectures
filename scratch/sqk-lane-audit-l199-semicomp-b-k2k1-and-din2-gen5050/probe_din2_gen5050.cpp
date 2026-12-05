#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    uint32_t undir[20];
};

bool is_sc(const Digraph &D) {
    int n = D.n;
    uint32_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != ((1u << n) - 1)) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == ((1u << n) - 1);
}

uint32_t max_sf(const Digraph &D, uint32_t S) {
    while (true) {
        uint32_t nextS = S;
        uint32_t m = S;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if ((D.in[u] & S) == 0) nextS &= ~(1u << u);
        }
        if (nextS == S) return S;
        S = nextS;
    }
}

struct Branch {
    uint32_t A;
    uint32_t Nplus;
    uint32_t reach2;
    uint32_t Hmax;
};

bool check_gen5050(const Digraph &D, int max_A_size, bool &hit_pair) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    vector<Branch> branches;
    vector<uint32_t> isets;
    function<void(int, uint32_t, uint32_t, int)> gen = [&](int idx, uint32_t cur, uint32_t forbid, int sz) {
        if (sz > 0) isets.push_back(cur);
        if (sz == max_A_size) return;
        for (int v = idx; v < n; ++v) {
            if ((forbid >> v) & 1) continue;
            gen(v + 1, cur | (1u << v), forbid | (1u << v) | D.undir[v], sz + 1);
        }
    };
    gen(0, 0, 0, 0);

    for (uint32_t A : isets) {
        uint32_t Nund = A, Np = A;
        uint32_t m = A;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            Nund |= D.undir[u];
            Np |= D.out[u];
        }
        uint32_t r2 = Np;
        m = Np & ~A;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            r2 |= D.out[u];
        }
        uint32_t Hmax = max_sf(D, full & ~Nund);
        if ((full & ~Hmax) & ~r2) continue;
        branches.push_back({A, Np, r2, Hmax});
    }

    int Bsz = branches.size();
    for (int i = 0; i < Bsz; ++i) {
        const auto &b1 = branches[i];
        for (int j = i + 1; j < Bsz; ++j) {
            const auto &b2 = branches[j];
            if (b1.A & b2.A) continue;
            uint32_t H1 = (b1.Hmax & b2.A) ? max_sf(D, b1.Hmax & ~b2.A) : b1.Hmax;
            if ((full & ~H1) & ~b1.reach2) continue;
            uint32_t H2 = (b2.Hmax & b1.A) ? max_sf(D, b2.Hmax & ~b1.A) : b2.Hmax;
            if ((full & ~H2) & ~b2.reach2) continue;
            if ((b1.Nplus | b2.Nplus | (H1 & H2)) == full) {
                if (__builtin_popcount(b1.A) <= 2 && __builtin_popcount(b2.A) <= 2) hit_pair = true;
                return true;
            }
        }
    }
    return false;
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
        long long total_sc = 0, pair_esc = 0, gen_esc = 0;
        Digraph D; D.n = n;
        function<void(int)> dfs = [&](int v) {
            if (v == n) {
                for (int i = 0; i < n; ++i) { D.out[i] = 0; D.undir[i] = 0; }
                for (int i = 0; i < n; ++i) {
                    uint32_t m = D.in[i];
                    while (m) {
                        int u = __builtin_ctz(m); m &= m - 1;
                        D.out[u] |= (1u << i);
                        D.undir[u] |= (1u << i);
                        D.undir[i] |= (1u << u);
                    }
                }
                if (!is_sc(D)) return;
                total_sc++;
                bool hp = false;
                if (!check_gen5050(D, 2, hp)) {
                    pair_esc++;
                    if (!check_gen5050(D, n, hp)) {
                        gen_esc++;
                    }
                }
                return;
            }
            for (uint32_t mask : choices[v]) {
                D.in[v] = mask;
                dfs(v + 1);
            }
        };
        dfs(0);
        cout << "EXHAUSTIVE n=" << n << " Delta^-<=2 SC: total=" << total_sc
             << " Pair5050_esc=" << pair_esc << " Gen5050_esc=" << gen_esc << "\n";
    }

    mt19937 rng(42);
    for (int n = 6; n <= 12; ++n) {
        int trials = (n <= 8 ? 5000 : (n <= 10 ? 2000 : 500));
        int sc_cnt = 0, pair_esc = 0, gen_esc = 0, s1_esc = 0;
        for (int t = 0; t < trials; ++t) {
            Digraph D; D.n = n;
            bool force_2reg = (t % 2 == 0);
            bool forbid_digons = (t % 3 == 0);
            for (int i = 0; i < n; ++i) { D.in[i] = D.out[i] = D.undir[i] = 0; }
            for (int v = 0; v < n; ++v) {
                int d = force_2reg ? 2 : (1 + (rng() % 2));
                vector<int> cand;
                for (int u = 0; u < n; ++u) {
                    if (u == v) continue;
                    if (forbid_digons && ((D.in[u] >> v) & 1)) continue;
                    cand.push_back(u);
                }
                shuffle(cand.begin(), cand.end(), rng);
                for (int k = 0; k < min(d, (int)cand.size()); ++k) {
                    int u = cand[k];
                    D.in[v] |= (1u << u);
                    D.out[u] |= (1u << v);
                    D.undir[u] |= (1u << v);
                    D.undir[v] |= (1u << u);
                }
            }
            if (!is_sc(D)) continue;
            sc_cnt++;
            bool hp = false;
            if (!check_gen5050(D, 1, hp)) {
                s1_esc++;
                if (!check_gen5050(D, 2, hp)) {
                    pair_esc++;
                    if (!check_gen5050(D, n, hp)) {
                        gen_esc++;
                        cout << "  FOUND GEN5050 ESCAPER at n=" << n << "!\n";
                    }
                }
            }
        }
        cout << "SAMPLED n=" << n << " Delta^-<=2 SC: sc=" << sc_cnt
             << " Single5050_esc=" << s1_esc
             << " Pair5050_esc=" << pair_esc
             << " Gen5050_esc=" << gen_esc << "\n";
    }
    return 0;
}
