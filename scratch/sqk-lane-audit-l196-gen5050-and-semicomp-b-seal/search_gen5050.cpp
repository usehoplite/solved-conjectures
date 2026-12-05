#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16];
    uint32_t in[16];
};

inline bool is_sc(const Digraph &D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    // Forward BFS from 0
    uint32_t vis = 1u, q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.out[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != all) return false;
    // Backward BFS from 0
    vis = 1u; q = 1u;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint32_t nxt = D.in[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == all;
}

inline bool is_sf(const Digraph &D) {
    for (int i = 0; i < D.n; i++) if (!D.in[i]) return false;
    return true;
}

inline uint32_t max_sf(const Digraph &D, uint32_t S) {
    while (true) {
        uint32_t drop = 0;
        uint32_t tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((D.in[u] & S) == 0) drop |= (1u << u);
        }
        if (!drop) break;
        S &= ~drop;
    }
    return S;
}

struct BranchCand {
    uint32_t A;
    uint32_t N_A;      // N[A] = A | N+(A) | N-(A)
    uint32_t Np_A;     // N+[A] = A | N+(A)
    uint32_t req_H;    // V \ N^{<=2}[A]
    uint32_t Hmax;     // max_sf(V \ N[A])
};

bool has_gen5050(const Digraph &D, int max_A_size = 16, pair<uint32_t,uint32_t>* witness = nullptr) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    // Enumerate all non-empty independent sets A (size <= max_A_size)
    vector<BranchCand> cands;
    cands.reserve(256);

    // DFS over independent sets
    uint32_t adj_undir[16];
    for (int i = 0; i < n; i++) adj_undir[i] = D.out[i] | D.in[i] | (1u << i);

    function<void(int, uint32_t, uint32_t, int)> dfs = [&](int idx, uint32_t A, uint32_t forb, int sz) {
        if (A != 0) {
            uint32_t Np = A, Nm = 0;
            uint32_t tmp = A;
            while (tmp) {
                int u = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                Np |= D.out[u];
                Nm |= D.in[u];
            }
            uint32_t N2 = Np;
            tmp = Np & ~A;
            while (tmp) {
                int u = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                N2 |= D.out[u];
            }
            uint32_t N_A = Np | Nm;
            uint32_t req = all & ~N2;
            uint32_t allowed = all & ~N_A;
            if ((req & allowed) == req) {
                uint32_t Hmax = max_sf(D, allowed);
                if ((req & Hmax) == req) {
                    cands.push_back({A, N_A, Np, req, Hmax});
                }
            }
        }
        if (sz >= max_A_size) return;
        for (int v = idx; v < n; v++) {
            if (!(forb & (1u << v))) {
                dfs(v + 1, A | (1u << v), forb | adj_undir[v], sz + 1);
            }
        }
    };
    dfs(0, 0, 0, 0);

    int m = (int)cands.size();
    for (int i = 0; i < m; i++) {
        const auto &c1 = cands[i];
        for (int j = i + 1; j < m; j++) {
            const auto &c2 = cands[j];
            if (c1.A & c2.A) continue;
            // Fast necessary check before recomputing H1*, H2*
            uint32_t uncov = all & ~(c1.Np_A | c2.Np_A);
            if ((uncov & c1.Hmax & c2.Hmax) != uncov) continue;
            if ((c1.req_H & c2.A) || (c2.req_H & c1.A)) continue;
            uint32_t H1 = (c1.Hmax & c2.A) ? max_sf(D, (all & ~c1.N_A) & ~c2.A) : c1.Hmax;
            if ((c1.req_H & H1) != c1.req_H) continue;
            if ((uncov & H1) != uncov) continue;
            uint32_t H2 = (c2.Hmax & c1.A) ? max_sf(D, (all & ~c2.N_A) & ~c1.A) : c2.Hmax;
            if ((c2.req_H & H2) != c2.req_H) continue;
            if ((uncov & H2) != uncov) continue;
            if (witness) *witness = {c1.A, c2.A};
            return true;
        }
    }
    return false;
}

// Energy for SA: count how many valid Gen-5050 pairs exist (or min violation over pairs)
// Actually, faster: count number of valid branch candidates + best pair violation!
int gen5050_energy(const Digraph &D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<BranchCand> cands;
    uint32_t adj_undir[16];
    for (int i = 0; i < n; i++) adj_undir[i] = D.out[i] | D.in[i] | (1u << i);
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t A, uint32_t forb) {
        if (A != 0) {
            uint32_t Np = A, Nm = 0;
            uint32_t tmp = A;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; Np |= D.out[u]; Nm |= D.in[u]; }
            uint32_t N2 = Np;
            tmp = Np & ~A;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; N2 |= D.out[u]; }
            uint32_t N_A = Np | Nm;
            uint32_t req = all & ~N2;
            uint32_t allowed = all & ~N_A;
            if ((req & allowed) == req) {
                uint32_t Hmax = max_sf(D, allowed);
                if ((req & Hmax) == req) {
                    cands.push_back({A, N_A, Np, req, Hmax});
                }
            }
        }
        for (int v = idx; v < n; v++) {
            if (!(forb & (1u << v))) dfs(v + 1, A | (1u << v), forb | adj_undir[v]);
        }
    };
    dfs(0, 0, 0);
    int m = (int)cands.size();
    int valid_pairs = 0;
    int best_miss = n + 1;
    for (int i = 0; i < m; i++) {
        const auto &c1 = cands[i];
        for (int j = i + 1; j < m; j++) {
            const auto &c2 = cands[j];
            if (c1.A & c2.A) continue;
            uint32_t uncov = all & ~(c1.Np_A | c2.Np_A);
            uint32_t H1 = (c1.Hmax & c2.A) ? max_sf(D, (all & ~c1.N_A) & ~c2.A) : c1.Hmax;
            uint32_t H2 = (c2.Hmax & c1.A) ? max_sf(D, (all & ~c2.N_A) & ~c1.A) : c2.Hmax;
            uint32_t miss = (c1.req_H & ~H1) | (c2.req_H & ~H2) | (uncov & ~(H1 & H2));
            int mc = __builtin_popcount(miss);
            if (mc == 0) valid_pairs++;
            if (mc < best_miss) best_miss = mc;
        }
    }
    if (valid_pairs == 0) return -1000 - best_miss * 100; // ESCAPER!
    return valid_pairs;
}

string serialize_graph(const Digraph &D) {
    stringstream ss;
    ss << "n=" << D.n << " arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; u++) {
        for (int v = 0; v < D.n; v++) {
            if (D.out[u] & (1u << v)) {
                if (!first) ss << ",";
                ss << "(" << u << "," << v << ")";
                first = false;
            }
        }
    }
    ss << "]";
    return ss.str();
}

int count_digons(const Digraph &D) {
    int d = 0;
    for (int u = 0; u < D.n; u++)
        for (int v = u + 1; v < D.n; v++)
            if ((D.out[u] & (1u << v)) && (D.out[v] & (1u << u))) d++;
    return d;
}

int max_indeg(const Digraph &D) {
    int md = 0;
    for (int v = 0; v < D.n; v++) md = max(md, __builtin_popcount(D.in[v]));
    return md;
}

int min_indeg(const Digraph &D) {
    int md = 99;
    for (int v = 0; v < D.n; v++) md = min(md, __builtin_popcount(D.in[v]));
    return md;
}

int count_arcs(const Digraph &D) {
    int m = 0;
    for (int u = 0; u < D.n; u++) m += __builtin_popcount(D.out[u]);
    return m;
}

Digraph random_bounded_indeg_sc(int n, int max_d_in, bool allow_digons, mt19937 &rng, bool reg3 = false) {
    Digraph D;
    D.n = n;
    for (int attempt = 0; attempt < 5000; attempt++) {
        memset(D.out, 0, sizeof(D.out));
        memset(D.in, 0, sizeof(D.in));
        // Start with a Hamiltonian cycle 0->1->...->n-1->0 for SC
        for (int i = 0; i < n; i++) {
            int j = (i + 1) % n;
            D.out[i] |= (1u << j);
            D.in[j] |= (1u << i);
        }
        // Add random arcs respecting max_d_in
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (u != v && !(D.out[u] & (1u << v)))
                    pairs.push_back({u, v});
        shuffle(pairs.begin(), pairs.end(), rng);
        double p = reg3 ? 1.0 : uniform_real_distribution<double>(0.15, 0.95)(rng);
        for (auto [u, v] : pairs) {
            if (__builtin_popcount(D.in[v]) >= max_d_in) continue;
            if (!allow_digons && (D.out[v] & (1u << u))) continue;
            if (uniform_real_distribution<double>(0.0, 1.0)(rng) < p) {
                D.out[u] |= (1u << v);
                D.in[v] |= (1u << u);
            }
        }
        if (is_sc(D)) return D;
    }
    return D;
}

int main() {
    // 1. Sanity check P_7
    Digraph P7; P7.n = 7;
    memset(P7.out, 0, sizeof(P7.out)); memset(P7.in, 0, sizeof(P7.in));
    for (int u = 0; u < 7; u++) {
        for (int d : {1, 2, 4}) {
            int v = (u + d) % 7;
            P7.out[u] |= (1u << v);
            P7.in[v] |= (1u << u);
        }
    }
    cout << "Sanity P_7: is_sc=" << is_sc(P7) << " max_in=" << max_indeg(P7)
         << " has_gen5050=" << has_gen5050(P7) << "\n";

    mt19937 rng(1992026);

    // 2. Test Delta^- <= 2 SC digraphs (n=4..12, oriented + digons)
    cout << "\n=== Testing Delta^- <= 2 SC digraphs (n=4..12) ===\n";
    for (int n = 4; n <= 12; n++) {
        int esc = 0, tested = 0;
        for (int t = 0; t < 2000; t++) {
            Digraph D = random_bounded_indeg_sc(n, 2, (t % 2 == 1), rng, (t % 3 == 0));
            if (!is_sc(D)) continue;
            tested++;
            if (!has_gen5050(D)) {
                esc++;
                if (esc <= 2) cout << "  [D-<=2 ESC] n=" << n << " digons=" << count_digons(D)
                                   << " " << serialize_graph(D) << "\n";
            }
        }
        cout << "  n=" << n << ": tested=" << tested << " Gen-5050 escapers=" << esc << "\n";
    }

    // 3. Test d^-(u)=1 source-free digraphs (n=4..10)
    cout << "\n=== Testing d^-(u)=1 source-free digraphs (n=4..10) ===\n";
    for (int n = 4; n <= 10; n++) {
        int esc = 0, tested = 0;
        for (int t = 0; t < 2000; t++) {
            Digraph D; D.n = n;
            memset(D.out, 0, sizeof(D.out)); memset(D.in, 0, sizeof(D.in));
            // vertex 0 has unique in-neighbor 1
            D.out[1] |= 1u; D.in[0] |= 2u;
            double p = uniform_real_distribution<double>(0.2, 0.7)(rng);
            bool dig = (t % 2 == 1);
            for (int u = 0; u < n; u++) {
                for (int v = 1; v < n; v++) {
                    if (u == v) continue;
                    if (!dig && (D.out[v] & (1u << u))) continue;
                    if (uniform_real_distribution<double>(0.0, 1.0)(rng) < p) {
                        D.out[u] |= (1u << v);
                        D.in[v] |= (1u << u);
                    }
                }
            }
            // ensure source-free
            for (int v = 1; v < n; v++) {
                if (!D.in[v]) {
                    int u = (v == 1) ? 0 : (rng() % n);
                    while (u == v) u = rng() % n;
                    D.out[u] |= (1u << v); D.in[v] |= (1u << u);
                }
            }
            if (!is_sf(D) || __builtin_popcount(D.in[0]) != 1) continue;
            tested++;
            if (!has_gen5050(D)) {
                esc++;
                if (esc <= 2) cout << "  [d-=1 ESC] n=" << n << " sc=" << is_sc(D)
                                   << " digons=" << count_digons(D)
                                   << " " << serialize_graph(D) << "\n";
            }
        }
        cout << "  n=" << n << ": tested=" << tested << " Gen-5050 escapers=" << esc << "\n";
    }

    // 4. Adversarial SA search for Gen-5050 escapers in Delta^- <= 3 SC digraphs (n=5..12)
    cout << "\n=== Adversarial SA Search for Gen-5050 Escapers in Delta^- <= 3 SC (n=5..12) ===\n";
    for (int n = 5; n <= 12; n++) {
        int found_ori = 0, found_dig = 0, found_nontourn = 0;
        set<string> seen;
        int restarts = (n <= 9) ? 80 : 30;
        int steps = (n <= 9) ? 400 : 200;
        for (int r = 0; r < restarts; r++) {
            bool allow_dig = (r % 2 == 1);
            Digraph cur = random_bounded_indeg_sc(n, 3, allow_dig, rng, (r % 3 != 0));
            if (!is_sc(cur)) continue;
            int cur_e = gen5050_energy(cur);
            for (int s = 0; s < steps; s++) {
                if (cur_e < 0) break;
                Digraph nxt = cur;
                int move = rng() % 3;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (move == 0) {
                    // toggle arc u->v
                    if (nxt.out[u] & (1u << v)) {
                        nxt.out[u] &= ~(1u << v);
                        nxt.in[v] &= ~(1u << u);
                    } else {
                        if (__builtin_popcount(nxt.in[v]) >= 3) continue;
                        if (!allow_dig && (nxt.out[v] & (1u << u))) continue;
                        nxt.out[u] |= (1u << v);
                        nxt.in[v] |= (1u << u);
                    }
                } else if (move == 1) {
                    // swap in-neighbor of v
                    int w = rng() % n;
                    if (w == v || w == u) continue;
                    if ((nxt.out[u] & (1u << v)) && !(nxt.out[w] & (1u << v))) {
                        if (!allow_dig && (nxt.out[v] & (1u << w))) continue;
                        nxt.out[u] &= ~(1u << v); nxt.in[v] &= ~(1u << u);
                        nxt.out[w] |= (1u << v); nxt.in[v] |= (1u << w);
                    } else continue;
                } else {
                    // reverse arc u->v to v->u
                    if ((nxt.out[u] & (1u << v)) && !(nxt.out[v] & (1u << u))) {
                        if (__builtin_popcount(nxt.in[u]) >= 3) continue;
                        nxt.out[u] &= ~(1u << v); nxt.in[v] &= ~(1u << u);
                        nxt.out[v] |= (1u << u); nxt.in[u] |= (1u << v);
                    } else continue;
                }
                if (!is_sc(nxt)) continue;
                int nxt_e = gen5050_energy(nxt);
                if (nxt_e <= cur_e || (uniform_real_distribution<double>(0.0, 1.0)(rng) < 0.05)) {
                    cur = nxt;
                    cur_e = nxt_e;
                }
            }
            if (cur_e < 0) {
                string ser = serialize_graph(cur);
                if (!seen.count(ser)) {
                    seen.insert(ser);
                    int dg = count_digons(cur);
                    int m = count_arcs(cur);
                    bool is_tourn = (dg == 0 && m == n * (n - 1) / 2);
                    if (dg == 0) found_ori++;
                    else found_dig++;
                    if (!is_tourn) found_nontourn++;
                    if (seen.size() <= 4) {
                        cout << "  [ESC n=" << n << "] arcs=" << m << " digons=" << dg
                             << " min_in=" << min_indeg(cur) << " max_in=" << max_indeg(cur)
                             << " tourn=" << is_tourn << " " << ser << "\n";
                    }
                }
            }
        }
        cout << "  SUMMARY n=" << n << ": unique_escapers=" << seen.size()
             << " (ori=" << found_ori << ", digon=" << found_dig
             << ", non_tourn=" << found_nontourn << ")\n";
    }
    return 0;
}
