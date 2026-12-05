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

bool is_sc(const Digraph &D) {
    int n = D.n;
    uint32_t vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != ((1u << n) - 1)) return false;
    vis = 1; q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.in[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == ((1u << n) - 1);
}

int count_strong_p(const Digraph &D) {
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
    int m = qks.size(), cnt = 0;
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full) {
                if (++cnt >= 1000) return cnt;
            }
    return cnt;
}

uint32_t max_sf(const Digraph &D, uint32_t S) {
    while (true) {
        uint32_t nextS = S, m = S;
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
            uint32_t Nund = cur, Np = cur, m = cur;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; Nund |= D.undir[u]; Np |= D.out[u]; }
            uint32_t r2 = Np; m = Np & ~cur;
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

void print_graph(const Digraph &D) {
    cout << "n=" << D.n << " arcs: ";
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if ((D.out[u] >> v) & 1) cout << "(" << u << "," << v << ") ";
    cout << "\n";
}

int main() {
    int circ_tot = 0, circ_sp_esc = 0, circ_gen_esc = 0;
    for (int n = 4; n <= 14; ++n) {
        for (int a = 1; a < n; ++a) {
            for (int b = a + 1; b < n; ++b) {
                Digraph D; D.n = n;
                for (int i = 0; i < n; ++i) D.in[i] = (1u << ((i + n - a) % n)) | (1u << ((i + n - b) % n));
                rebuild(D);
                if (!is_sc(D)) continue;
                circ_tot++;
                if (count_strong_p(D) == 0) {
                    circ_sp_esc++;
                    bool g = check_gen5050(D);
                    if (!g) circ_gen_esc++;
                    cout << "CIRCULANT StrongP_esc: C_" << n << "(" << a << "," << b << ") Gen5050=" << g << "\n";
                }
            }
        }
    }
    cout << "Circulants n=4..14: total=" << circ_tot << " StrongP_esc=" << circ_sp_esc << " Gen5050_esc=" << circ_gen_esc << "\n";

    mt19937 rng(777);
    for (int n = 6; n <= 12; ++n) {
        int restarts = (n <= 9 ? 40 : 15);
        int steps = (n <= 9 ? 300 : 120);
        int min_sp = 1000000;
        int sp_esc = 0, gen_esc = 0;
        for (int r = 0; r < restarts; ++r) {
            Digraph D; D.n = n;
            bool ori = (r % 2 == 0);
            while (true) {
                for (int i = 0; i < n; ++i) D.in[i] = 0;
                for (int v = 0; v < n; ++v) {
                    vector<int> c;
                    for (int u = 0; u < n; ++u) if (u != v && (!ori || !((D.in[u] >> v) & 1))) c.push_back(u);
                    if ((int)c.size() < 2) break;
                    shuffle(c.begin(), c.end(), rng);
                    D.in[v] = (1u << c[0]) | (1u << c[1]);
                }
                rebuild(D);
                if (is_sc(D)) break;
            }
            int cur_sp = count_strong_p(D);
            for (int s = 0; s < steps && cur_sp > 0; ++s) {
                Digraph E = D;
                int v = rng() % n;
                vector<int> ins;
                for (int u = 0; u < n; ++u) if ((E.in[v] >> u) & 1) ins.push_back(u);
                int drop = ins[rng() % ins.size()];
                vector<int> cand;
                for (int u = 0; u < n; ++u) {
                    if (u == v || ((E.in[v] >> u) & 1)) continue;
                    if (ori && ((E.in[u] >> v) & 1)) continue;
                    cand.push_back(u);
                }
                if (cand.empty()) continue;
                int add = cand[rng() % cand.size()];
                E.in[v] = (E.in[v] & ~(1u << drop)) | (1u << add);
                rebuild(E);
                if (!is_sc(E)) continue;
                int nxt_sp = count_strong_p(E);
                if (nxt_sp <= cur_sp || (rng() % 20 == 0)) {
                    D = E;
                    cur_sp = nxt_sp;
                }
            }
            min_sp = min(min_sp, cur_sp);
            if (cur_sp == 0) {
                sp_esc++;
                bool g = check_gen5050(D);
                if (!g) gen_esc++;
                cout << "SA StrongP_esc n=" << n << " ori=" << ori << " Gen5050=" << g << " ";
                print_graph(D);
                break;
            }
        }
        cout << "SA n=" << n << ": min_StrongP_pairs=" << min_sp << " StrongP_esc=" << sp_esc << " Gen5050_esc=" << gen_esc << "\n";
    }
    return 0;
}
