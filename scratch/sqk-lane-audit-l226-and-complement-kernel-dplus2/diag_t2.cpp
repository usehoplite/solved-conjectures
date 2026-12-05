#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_sf() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == ((1u << n) - 1u);
    }
};

bool is_dag(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t sources = 0, m = rem;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if ((D.in[u] & rem) == 0) sources |= (1u << u);
        }
        if (!sources) return false;
        rem &= ~sources;
    }
    return true;
}

uint32_t dag_out_kernel(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask, K = 0;
    while (rem) {
        uint32_t sources = 0, m = rem;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if ((D.in[u] & rem) == 0) sources |= (1u << u);
        }
        K |= sources;
        uint32_t cov = sources, s = sources;
        while (s) {
            int u = __builtin_ctz(s); s &= s - 1;
            cov |= (D.out[u] & rem);
        }
        rem &= ~cov;
    }
    return K;
}

bool is_indep(const Digraph& D, uint32_t Q) {
    uint32_t m = Q;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        if (D.out[u] & Q) return false;
    }
    return true;
}

uint32_t nplus_closed(const Digraph& D, uint32_t Q) {
    uint32_t cov = Q, m = Q;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        cov |= D.out[u];
    }
    return cov;
}

bool is_qk(const Digraph& D, uint32_t Q) {
    if (!is_indep(D, Q)) return false;
    uint32_t r1 = nplus_closed(D, Q);
    uint32_t r2 = nplus_closed(D, r1);
    return r2 == ((1u << D.n) - 1u);
}

bool has_odd_directed_cycle(const Digraph& D, uint32_t submask) {
    int n = D.n;
    vector<uint32_t> reach(n, 0);
    for (int i = 0; i < n; ++i) {
        if (!(submask & (1u << i))) continue;
        uint32_t vis = 0, q = (1u << i);
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = (D.out[u] & submask) & ~vis;
            vis |= nxt; q |= nxt;
        }
        reach[i] = vis;
    }
    uint32_t seen = 0;
    for (int i = 0; i < n; ++i) {
        if (!(submask & (1u << i)) || (seen & (1u << i))) continue;
        uint32_t scc = (1u << i);
        for (int j = 0; j < n; ++j) {
            if ((submask & (1u << j)) && (reach[i] & (1u << j)) && (reach[j] & (1u << i)))
                scc |= (1u << j);
        }
        seen |= scc;
        if (__builtin_popcount(scc) == 1) continue;
        vector<int> col(n, -1);
        queue<int> qu;
        col[i] = 0; qu.push(i);
        while (!qu.empty()) {
            int u = qu.front(); qu.pop();
            uint32_t adj = (D.out[u] | D.in[u]) & scc;
            while (adj) {
                int v = __builtin_ctz(adj); adj &= adj - 1;
                if (col[v] == -1) { col[v] = 1 - col[u]; qu.push(v); }
                else if (col[v] == col[u]) return true;
            }
        }
    }
    return false;
}

bool solve_out_kernel(const Digraph& D, uint32_t uncov, uint32_t avail, uint32_t& outK) {
    if (uncov == 0) return true;
    int best_v = -1, best_deg = 100;
    uint32_t m = uncov;
    while (m) {
        int v = __builtin_ctz(m); m &= m - 1;
        uint32_t covs = (D.in[v] | (1u << v)) & avail;
        int c = __builtin_popcount(covs);
        if (c == 0) return false;
        if (c < best_deg) { best_deg = c; best_v = v; if (c == 1) break; }
    }
    uint32_t covs = (D.in[best_v] | (1u << best_v)) & avail;
    while (covs) {
        int u = __builtin_ctz(covs); covs &= covs - 1;
        uint32_t new_uncov = uncov & ~(D.out[u] | (1u << u));
        uint32_t new_avail = avail & ~(D.out[u] | D.in[u] | (1u << u));
        if (solve_out_kernel(D, new_uncov, new_avail, outK)) {
            outK |= (1u << u);
            return true;
        }
    }
    return false;
}

bool has_out_kernel(const Digraph& D, uint32_t submask) {
    uint32_t K = 0;
    return solve_out_kernel(D, submask, submask, K);
}

void enum_qks(const Digraph& D, int idx, uint32_t Q, uint32_t banned, vector<uint32_t>& qks) {
    if (idx == D.n) {
        if (is_qk(D, Q)) qks.push_back(Q);
        return;
    }
    enum_qks(D, idx + 1, Q, banned, qks);
    if (!(banned & (1u << idx))) {
        enum_qks(D, idx + 1, Q | (1u << idx), banned | D.out[idx] | D.in[idx] | (1u << idx), qks);
    }
}

bool find_2dicoloring(const Digraph& D, uint32_t& outV1) {
    int n = D.n;
    function<bool(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t v1, uint32_t v2) -> bool {
        if (idx == n) { outV1 = v1; return true; }
        if (is_dag(D, v1 | (1u << idx))) {
            if (dfs(idx + 1, v1 | (1u << idx), v2)) return true;
        }
        if (is_dag(D, v2 | (1u << idx))) {
            if (dfs(idx + 1, v1, v2 | (1u << idx))) return true;
        }
        return false;
    };
    return dfs(0, 0, 0);
}

uint64_t canon6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5};
    uint64_t best = ~0ULL;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 6; ++i) {
            uint32_t row = 0, o = D.out[p[i]];
            for (int j = 0; j < 6; ++j) if (o & (1u << p[j])) row |= (1u << j);
            code = (code << 6) | row;
        }
        if (code < best) best = code;
    } while (next_permutation(p, p + 6));
    return best;
}

void print_graph(const Digraph& D) {
    cout << "n=" << D.n << " arcs:";
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.out[u] & (1u << v)) cout << " " << u << "->" << v;
    cout << "\n";
}

int main() {
    vector<Digraph> exh6;
    unordered_set<uint64_t> seen;
    vector<vector<uint32_t>> choices(6);
    for (int u = 0; u < 6; ++u) {
        for (int v = 0; v < 6; ++v) if (v != u) choices[u].push_back(1u << v);
        for (int v = 0; v < 6; ++v) if (v != u)
            for (int w = v + 1; w < 6; ++w) if (w != u)
                choices[u].push_back((1u << v) | (1u << w));
    }
    Digraph cur(6);
    function<void(int)> gen6 = [&](int u) {
        if (u == 6) {
            if (!cur.is_sc()) return;
            uint64_t c = canon6(cur);
            if (seen.insert(c).second) exh6.push_back(cur);
            return;
        }
        for (uint32_t mask : choices[u]) {
            bool ok = true;
            for (int v = 0; v < u; ++v) {
                if ((mask & (1u << v)) && (cur.out[v] & (1u << u))) { ok = false; break; }
            }
            if (!ok) continue;
            cur.out[u] = mask;
            for (int v = 0; v < 6; ++v) if (mask & (1u << v)) cur.in[v] |= (1u << u);
            gen6(u + 1);
            for (int v = 0; v < 6; ++v) if (mask & (1u << v)) cur.in[v] &= ~(1u << u);
        }
    };
    gen6(0);
    cout << "Generated n=6 OriSC Delta^+<=2 classes: " << exh6.size() << "\n";

    int oct_pass = 0, ck_pass = 0, dicol_pass = 0, first_kp_sp = 0, any_kp_sp = 0, any_k1_qk = 0;
    vector<Digraph> oct_ces, no_kp_ces;
    for (const auto& D : exh6) {
        vector<uint32_t> qks;
        enum_qks(D, 0, 0, 0, qks);
        bool oct = false, ck = false;
        uint32_t full = (1u << D.n) - 1u;
        for (uint32_t Q : qks) {
            if (!has_odd_directed_cycle(D, full ^ Q)) oct = true;
            if (has_out_kernel(D, full ^ Q)) ck = true;
        }
        if (oct) oct_pass++;
        else oct_ces.push_back(D);
        if (ck) ck_pass++;

        bool has_2d = false, f_kp = false, a_kp = false, a_k1 = false;
        for (uint32_t v1 = 1; v1 < full; ++v1) {
            uint32_t v2 = full ^ v1;
            if (is_dag(D, v1) && is_dag(D, v2)) {
                uint32_t k1 = dag_out_kernel(D, v1);
                uint32_t u2 = v2 & ~nplus_closed(D, k1);
                uint32_t k2 = dag_out_kernel(D, u2);
                bool k1_qk = is_qk(D, k1);
                bool k2_qk = is_qk(D, k2);
                bool kp_sp = k1_qk && k2_qk;
                if (!has_2d) { has_2d = true; f_kp = kp_sp; }
                if (kp_sp) a_kp = true;
                if (k1_qk) a_k1 = true;
            }
        }
        if (has_2d) dicol_pass++;
        if (f_kp) first_kp_sp++;
        if (a_kp) any_kp_sp++;
        else no_kp_ces.push_back(D);
        if (a_k1) any_k1_qk++;
    }
    cout << "n=6 OriSC (" << exh6.size() << "):\n";
    cout << "  OCT-QK (D-Q0 odd-cycle-free): " << oct_pass << "/" << exh6.size() << "\n";
    cout << "  Comp-Kernel QK:               " << ck_pass << "/" << exh6.size() << "\n";
    cout << "  Has 2-dicoloring:             " << dicol_pass << "/" << exh6.size() << "\n";
    cout << "  First 2-dicol (K1,K2) SP:     " << first_kp_sp << "/" << exh6.size() << "\n";
    cout << "  Some 2-dicol (K1,K2) SP:      " << any_kp_sp << "/" << exh6.size() << "\n";
    cout << "  Some 2-dicol K1 is QK:        " << any_k1_qk << "/" << exh6.size() << "\n";
    if (!oct_ces.empty()) {
        cout << "  OCT-QK CEs at n=6: " << oct_ces.size() << "; first: ";
        print_graph(oct_ces[0]);
    }
    if (!no_kp_ces.empty()) {
        cout << "  No 2-dicol (K1,K2) SP at n=6: " << no_kp_ces.size() << "; first: ";
        print_graph(no_kp_ces[0]);
    }

    mt19937 rng(42);
    for (int mode = 0; mode < 2; ++mode) {
        string mname = (mode == 0 ? "Ori SF" : "Gen SF (with digons)");
        cout << "\nRandom Delta^+<=2 " << mname << " (n=7..12, 500 each):\n";
        for (int n = 7; n <= 12; ++n) {
            int tot = 0, r_oct = 0, r_ck = 0, r_2d = 0, r_fkp = 0;
            Digraph first_oct_ce(0);
            int trials = 500;
            for (int t = 0; t < trials; ++t) {
                Digraph D(n);
                int tries = 0;
                while (true) {
                    D = Digraph(n);
                    for (int u = 0; u < n; ++u) {
                        int d = (rng() % 3 == 0) ? 1 : 2;
                        for (int k = 0; k < d; ++k) {
                            int v = rng() % n;
                            if (v == u) continue;
                            if (mode == 0 && (D.out[v] & (1u << u))) continue;
                            D.add_arc(u, v);
                        }
                    }
                    if (D.is_sf()) break;
                    if (++tries > 200) break;
                }
                if (!D.is_sf()) continue;
                tot++;
                vector<uint32_t> qks;
                enum_qks(D, 0, 0, 0, qks);
                uint32_t full = (1u << n) - 1u;
                bool oct = false, ck = false;
                for (uint32_t Q : qks) {
                    if (!oct && !has_odd_directed_cycle(D, full ^ Q)) oct = true;
                    if (!ck && has_out_kernel(D, full ^ Q)) ck = true;
                    if (oct && ck) break;
                }
                if (oct) r_oct++;
                else if (first_oct_ce.n == 0) first_oct_ce = D;
                if (ck) r_ck++;
                uint32_t v1 = 0;
                if (find_2dicoloring(D, v1)) {
                    r_2d++;
                    uint32_t v2 = full ^ v1;
                    uint32_t k1 = dag_out_kernel(D, v1);
                    uint32_t u2 = v2 & ~nplus_closed(D, k1);
                    uint32_t k2 = dag_out_kernel(D, u2);
                    if (is_qk(D, k1) && is_qk(D, k2)) r_fkp++;
                }
            }
            cout << "  n=" << n << ": OCT-QK=" << r_oct << "/" << tot
                 << " CompKer=" << r_ck << "/" << tot
                 << " 2-dicol=" << r_2d << "/" << tot
                 << " First2D-KP=" << r_fkp << "/" << tot << "\n";
            if (first_oct_ce.n > 0) {
                cout << "    Sample OCT-QK CE (n=" << n << "): ";
                print_graph(first_oct_ce);
            }
        }
    }
    return 0;
}
