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

bool check_strong_p(const Digraph &D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    vector<pair<uint32_t, uint32_t>> qks;
    function<void(int, uint32_t, uint32_t)> gen = [&](int idx, uint32_t cur, uint32_t forbid) {
        if (cur) {
            uint32_t Np = cur;
            uint32_t m = cur;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; Np |= D.out[u]; }
            uint32_t r2 = Np;
            m = Np & ~cur;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; r2 |= D.out[u]; }
            if (r2 == full) qks.push_back({cur, Np});
        }
        for (int v = idx; v < n; ++v) {
            if ((forbid >> v) & 1) continue;
            gen(v + 1, cur | (1u << v), forbid | (1u << v) | D.undir[v]);
        }
    };
    gen(0, 0, 0);
    int m = qks.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full)
                return true;
    return false;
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

bool check_gen5050(const Digraph &D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    struct Branch { uint32_t A, Np, r2, Hmax; };
    vector<Branch> branches;
    function<void(int, uint32_t, uint32_t)> gen = [&](int idx, uint32_t cur, uint32_t forbid) {
        if (cur) {
            uint32_t Nund = cur, Np = cur;
            uint32_t m = cur;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; Nund |= D.undir[u]; Np |= D.out[u]; }
            uint32_t r2 = Np;
            m = Np & ~cur;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; r2 |= D.out[u]; }
            uint32_t Hmax = max_sf(D, full & ~Nund);
            if (((full & ~Hmax) & ~r2) == 0) branches.push_back({cur, Np, r2, Hmax});
        }
        for (int v = idx; v < n; ++v) {
            if ((forbid >> v) & 1) continue;
            gen(v + 1, cur | (1u << v), forbid | (1u << v) | D.undir[v]);
        }
    };
    gen(0, 0, 0);
    int Bsz = branches.size();
    for (int i = 0; i < Bsz; ++i) {
        const auto &b1 = branches[i];
        for (int j = i + 1; j < Bsz; ++j) {
            const auto &b2 = branches[j];
            if (b1.A & b2.A) continue;
            uint32_t H1 = (b1.Hmax & b2.A) ? max_sf(D, b1.Hmax & ~b2.A) : b1.Hmax;
            if ((full & ~H1) & ~b1.r2) continue;
            uint32_t H2 = (b2.Hmax & b1.A) ? max_sf(D, b2.Hmax & ~b1.A) : b2.Hmax;
            if ((full & ~H2) & ~b2.r2) continue;
            if ((b1.Np | b2.Np | (H1 & H2)) == full) return true;
        }
    }
    return false;
}

int main() {
    mt19937 rng(123);
    for (int n = 4; n <= 12; ++n) {
        int trials = (n <= 8 ? 3000 : (n <= 10 ? 1500 : 400));
        int sc = 0, sp_esc = 0, gen_esc = 0;
        for (int t = 0; t < trials; ++t) {
            Digraph D; D.n = n;
            bool force_2reg = (t % 2 == 0);
            bool forbid_digons = (t % 3 == 0);
            for (int i = 0; i < n; ++i) D.in[i] = D.out[i] = D.undir[i] = 0;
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
            sc++;
            if (!check_strong_p(D)) {
                sp_esc++;
                if (!check_gen5050(D)) {
                    gen_esc++;
                    cout << "  FOUND GEN5050 ESCAPER at n=" << n << "!\n";
                }
            }
        }
        cout << "n=" << n << " sc=" << sc << " StrongP_esc=" << sp_esc << " Gen5050_esc=" << gen_esc << "\n";
    }
    return 0;
}
