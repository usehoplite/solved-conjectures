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
    uint32_t vis = 1u, q = 1u;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) return false;
    vis = 1u; q = 1u;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.in[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == all;
}

inline bool is_sf(const Digraph &D) {
    for (int i = 0; i < D.n; i++) if (!D.in[i]) return false;
    return true;
}

inline uint32_t max_sf(const Digraph &D, uint32_t S) {
    while (true) {
        uint32_t drop = 0, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; if ((D.in[u] & S) == 0) drop |= (1u << u); }
        if (!drop) break;
        S &= ~drop;
    }
    return S;
}

struct BranchCand {
    uint32_t A, N_A, Np_A, req_H, Hmax;
};

int count_gen5050_pairs(const Digraph &D, bool stop_at_one = false) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    vector<BranchCand> cands;
    uint32_t adj_undir[16];
    for (int i = 0; i < n; i++) adj_undir[i] = D.out[i] | D.in[i] | (1u << i);
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t A, uint32_t forb) {
        if (A != 0) {
            uint32_t Np = A, Nm = 0, tmp = A;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; Np |= D.out[u]; Nm |= D.in[u]; }
            uint32_t N2 = Np;
            tmp = Np & ~A;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; N2 |= D.out[u]; }
            uint32_t N_A = Np | Nm;
            uint32_t req = all & ~N2;
            uint32_t allowed = all & ~N_A;
            if ((req & allowed) == req) {
                uint32_t Hmax = max_sf(D, allowed);
                if ((req & Hmax) == req) cands.push_back({A, N_A, Np, req, Hmax});
            }
        }
        for (int v = idx; v < n; v++)
            if (!(forb & (1u << v))) dfs(v + 1, A | (1u << v), forb | adj_undir[v]);
    };
    dfs(0, 0, 0);
    int m = (int)cands.size(), cnt = 0;
    for (int i = 0; i < m; i++) {
        const auto &c1 = cands[i];
        for (int j = i + 1; j < m; j++) {
            const auto &c2 = cands[j];
            if (c1.A & c2.A) continue;
            uint32_t uncov = all & ~(c1.Np_A | c2.Np_A);
            if ((uncov & c1.Hmax & c2.Hmax) != uncov) continue;
            if ((c1.req_H & c2.A) || (c2.req_H & c1.A)) continue;
            uint32_t H1 = (c1.Hmax & c2.A) ? max_sf(D, (all & ~c1.N_A) & ~c2.A) : c1.Hmax;
            if ((c1.req_H & H1) != c1.req_H || (uncov & H1) != uncov) continue;
            uint32_t H2 = (c2.Hmax & c1.A) ? max_sf(D, (all & ~c2.N_A) & ~c1.A) : c2.Hmax;
            if ((c2.req_H & H2) != c2.req_H || (uncov & H2) != uncov) continue;
            cnt++;
            if (stop_at_one) return 1;
        }
    }
    return cnt;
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
string ser(const Digraph &D) {
    stringstream ss;
    ss << "n=" << D.n << " arcs=[";
    bool f = true;
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if (D.out[u] & (1u << v)) { if (!f) ss << ","; ss << "(" << u << "," << v << ")"; f = false; }
    ss << "]";
    return ss.str();
}

void add_arc(Digraph &D, int u, int v) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); }
void del_arc(Digraph &D, int u, int v) { D.out[u] &= ~(1u << v); D.in[v] &= ~(1u << u); }

Digraph make_P7() {
    Digraph D; D.n = 7; memset(D.out, 0, sizeof(D.out)); memset(D.in, 0, sizeof(D.in));
    for (int u = 0; u < 7; u++) for (int d : {1, 2, 4}) add_arc(D, u, (u + d) % 7);
    return D;
}

// Generate a random k-regular (in-deg = k, out-deg = k) or in-deg=k digraph
Digraph random_in_reg(int n, int k, bool allow_digons, mt19937 &rng) {
    Digraph D; D.n = n;
    for (int att = 0; att < 2000; att++) {
        memset(D.out, 0, sizeof(D.out)); memset(D.in, 0, sizeof(D.in));
        bool ok = true;
        for (int v = 0; v < n; v++) {
            vector<int> pool;
            for (int u = 0; u < n; u++) {
                if (u == v) continue;
                if (!allow_digons && (D.out[v] & (1u << u))) continue;
                pool.push_back(u);
            }
            if ((int)pool.size() < k) { ok = false; break; }
            shuffle(pool.begin(), pool.end(), rng);
            for (int i = 0; i < k; i++) add_arc(D, pool[i], v);
        }
        if (ok && is_sc(D)) return D;
    }
    return D;
}

int main() {
    // 1. Test P_7 + (0 -> u) (d^-(u)=1, sink) and SC modifications
    Digraph P7u = make_P7();
    P7u.n = 8;
    add_arc(P7u, 0, 7);
    cout << "P_7 + (0->7): sf=" << is_sf(P7u) << " sc=" << is_sc(P7u)
         << " d-(7)=" << __builtin_popcount(P7u.in[7])
         << " max_in=" << max_indeg(P7u)
         << " gen5050=" << count_gen5050_pairs(P7u, true) << "\n";

    // Test P_7 + u with 0->7 and 7->v (and maybe removing one in-arc of v to keep Delta^-<=3 SC!)
    for (int v = 1; v < 7; v++) {
        Digraph D = P7u;
        add_arc(D, 7, v);
        int g1 = count_gen5050_pairs(D, true);
        if (g1 == 0) cout << "  SC d-(7)=1 (Delta^-=4) ESC: P7 + 0->7->" << v << "\n";
        // try deleting one in-arc u->v of v to keep Delta^- <= 3!
        for (int u = 0; u < 7; u++) {
            if (D.out[u] & (1u << v)) {
                Digraph D2 = D;
                del_arc(D2, u, v);
                if (is_sc(D2) && count_gen5050_pairs(D2, true) == 0) {
                    cout << "  SC Delta^-<=3 d-(7)=1 ESC! P7 + 0->7->" << v << " - (" << u << "->" << v << ")\n";
                }
            }
        }
    }

    // Test P_7 with 1 digon added (and 1 arc deleted to keep Delta^- <= 3)
    {
        Digraph P7 = make_P7();
        int dig_esc = 0;
        for (int u = 0; u < 7; u++) {
            for (int v = 0; v < 7; v++) {
                if (u == v || (P7.out[u] & (1u << v))) continue;
                // add u->v (creates digon with v->u), remove some w->v
                for (int w = 0; w < 7; w++) {
                    if (w == u || !(P7.out[w] & (1u << v))) continue;
                    Digraph D = P7;
                    del_arc(D, w, v);
                    add_arc(D, u, v);
                    if (is_sc(D) && count_gen5050_pairs(D, true) == 0) {
                        dig_esc++;
                        if (dig_esc <= 2) cout << "  P7-1arc+1digon ESC: " << ser(D) << "\n";
                    }
                }
            }
        }
        cout << "P7-1arc+1digon Delta^-<=3 SC escapers: " << dig_esc << "\n";
    }

    // 2. Test circulants C_n(a,b,c) for n=7..12 (3-regular SC!)
    cout << "\n=== Testing all 3-regular circulants C_n(a,b,c) for n=7..12 ===\n";
    for (int n = 7; n <= 12; n++) {
        int esc = 0;
        for (int a = 1; a < n; a++) {
            for (int b = a + 1; b < n; b++) {
                for (int c = b + 1; c < n; c++) {
                    Digraph D; D.n = n; memset(D.out, 0, sizeof(D.out)); memset(D.in, 0, sizeof(D.in));
                    for (int u = 0; u < n; u++) {
                        add_arc(D, u, (u + a) % n);
                        add_arc(D, u, (u + b) % n);
                        add_arc(D, u, (u + c) % n);
                    }
                    if (!is_sc(D)) continue;
                    if (count_gen5050_pairs(D, true) == 0) {
                        esc++;
                        if (esc <= 3) cout << "  [CIRC ESC] C_" << n << "(" << a << "," << b << "," << c << ") digons=" << count_digons(D) << "\n";
                    }
                }
            }
        }
        cout << "  n=" << n << ": 3-reg circulant escapers=" << esc << "\n";
    }

    // 3. Targeted SA starting from 3-in-regular SC digraphs (n=6..11), minimizing count_gen5050_pairs!
    cout << "\n=== Targeted SA from 3-in-regular SC digraphs (n=6..11) ===\n";
    mt19937 rng(7772026);
    for (int n = 6; n <= 11; n++) {
        int esc_ori = 0, esc_dig = 0, esc_nontourn = 0;
        set<string> seen;
        int restarts = (n <= 9) ? 120 : 40;
        int steps = (n <= 9) ? 300 : 150;
        for (int r = 0; r < restarts; r++) {
            bool allow_dig = (r % 2 == 1);
            Digraph cur = random_in_reg(n, 3, allow_dig, rng);
            if (!is_sc(cur)) continue;
            int cur_e = count_gen5050_pairs(cur, false);
            for (int s = 0; s < steps && cur_e > 0; s++) {
                Digraph nxt = cur;
                // in-neighbor swap keeping d^-(v) = 3 (or toggling arc <= 3)
                int v = rng() % n;
                int move = rng() % 3;
                if (move < 2) {
                    // swap one in-neighbor of v
                    vector<int> ins, non_ins;
                    for (int u = 0; u < n; u++) {
                        if (u == v) continue;
                        if (nxt.in[v] & (1u << u)) ins.push_back(u);
                        else if (allow_dig || !(nxt.out[v] & (1u << u))) non_ins.push_back(u);
                    }
                    if (ins.empty() || non_ins.empty()) continue;
                    int u1 = ins[rng() % ins.size()];
                    int u2 = non_ins[rng() % non_ins.size()];
                    del_arc(nxt, u1, v);
                    add_arc(nxt, u2, v);
                } else {
                    // reverse an arc u->v (if d^-(u) < 3 or swap)
                    int u = rng() % n;
                    if (u == v) continue;
                    if ((nxt.out[u] & (1u << v)) && !(nxt.out[v] & (1u << u))) {
                        // also swap out an in-neighbor of u if d^-(u)==3
                        if (__builtin_popcount(nxt.in[u]) == 3) {
                            vector<int> insu;
                            for (int w = 0; w < n; w++) if (nxt.in[u] & (1u << w)) insu.push_back(w);
                            int w = insu[rng() % insu.size()];
                            del_arc(nxt, w, u);
                        }
                        del_arc(nxt, u, v);
                        add_arc(nxt, v, u);
                    } else continue;
                }
                if (!is_sc(nxt)) continue;
                int nxt_e = count_gen5050_pairs(nxt, false);
                if (nxt_e <= cur_e || (uniform_real_distribution<double>(0.0, 1.0)(rng) < 0.04)) {
                    cur = nxt; cur_e = nxt_e;
                }
            }
            if (cur_e == 0) {
                string s = ser(cur);
                if (!seen.count(s)) {
                    seen.insert(s);
                    int dg = count_digons(cur), m = count_arcs(cur);
                    bool tourn = (dg == 0 && m == n*(n-1)/2);
                    if (dg == 0) esc_ori++; else esc_dig++;
                    if (!tourn) esc_nontourn++;
                    if (seen.size() <= 3) {
                        cout << "  [SA ESC n=" << n << "] arcs=" << m << " digons=" << dg
                             << " min_in=" << min_indeg(cur) << " max_in=" << max_indeg(cur)
                             << " tourn=" << tourn << " " << s << "\n";
                    }
                }
            }
        }
        cout << "  SUMMARY n=" << n << ": unique_escapers=" << seen.size()
             << " (ori=" << esc_ori << ", digon=" << esc_dig << ", non_tourn=" << esc_nontourn << ")\n";
    }

    // 4. Targeted SA on Delta^- <= 2 SC (n=5..10) to verify whether ANY escaper exists!
    cout << "\n=== Targeted SA on Delta^- <= 2 SC (n=5..10) ===\n";
    for (int n = 5; n <= 10; n++) {
        int esc = 0;
        for (int r = 0; r < 60; r++) {
            bool allow_dig = (r % 2 == 1);
            Digraph cur = random_in_reg(n, 2, allow_dig, rng);
            if (!is_sc(cur)) continue;
            int cur_e = count_gen5050_pairs(cur, false);
            for (int s = 0; s < 200 && cur_e > 0; s++) {
                Digraph nxt = cur;
                int v = rng() % n;
                vector<int> ins, non_ins;
                for (int u = 0; u < n; u++) {
                    if (u == v) continue;
                    if (nxt.in[v] & (1u << u)) ins.push_back(u);
                    else if (allow_dig || !(nxt.out[v] & (1u << u))) non_ins.push_back(u);
                }
                if (ins.empty() || non_ins.empty()) continue;
                int u1 = ins[rng() % ins.size()], u2 = non_ins[rng() % non_ins.size()];
                del_arc(nxt, u1, v); add_arc(nxt, u2, v);
                if (!is_sc(nxt)) continue;
                int nxt_e = count_gen5050_pairs(nxt, false);
                if (nxt_e <= cur_e || (uniform_real_distribution<double>(0.0, 1.0)(rng) < 0.05)) {
                    cur = nxt; cur_e = nxt_e;
                }
            }
            if (cur_e == 0) {
                esc++;
                if (esc <= 2) cout << "  [D-<=2 SA ESC n=" << n << "] " << ser(cur) << "\n";
            }
        }
        cout << "  Delta^-<=2 SA n=" << n << ": escapers=" << esc << "\n";
    }
    return 0;
}
