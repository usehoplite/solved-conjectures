#include <bits/stdc++.h>
using namespace std;

struct Group {
    string name;
    int n;
    vector<vector<int>> mul;
    vector<int> inv;
};

Group make_abelian(const vector<int> &dims, const string &name) {
    int n = 1;
    for (int d : dims) n *= d;
    Group G; G.name = name; G.n = n;
    G.mul.assign(n, vector<int>(n, 0));
    G.inv.assign(n, 0);
    auto decode = [&](int x) {
        vector<int> v(dims.size());
        for (int i = (int)dims.size() - 1; i >= 0; --i) { v[i] = x % dims[i]; x /= dims[i]; }
        return v;
    };
    auto encode = [&](const vector<int> &v) {
        int x = 0;
        for (size_t i = 0; i < dims.size(); ++i) x = x * dims[i] + v[i];
        return x;
    };
    for (int a = 0; a < n; ++a) {
        auto va = decode(a);
        vector<int> vi(dims.size());
        for (size_t i = 0; i < dims.size(); ++i) vi[i] = (dims[i] - va[i]) % dims[i];
        G.inv[a] = encode(vi);
        for (int b = 0; b < n; ++b) {
            auto vb = decode(b);
            vector<int> vc(dims.size());
            for (size_t i = 0; i < dims.size(); ++i) vc[i] = (va[i] + vb[i]) % dims[i];
            G.mul[a][b] = encode(vc);
        }
    }
    return G;
}

Group make_dihedral(int m) {
    int n = 2 * m;
    Group G; G.name = "D_" + to_string(m); G.n = n;
    G.mul.assign(n, vector<int>(n, 0));
    G.inv.assign(n, 0);
    // elements: (r^k, s^e) -> e*m + k
    for (int e1 = 0; e1 < 2; ++e1)
        for (int k1 = 0; k1 < m; ++k1)
            for (int e2 = 0; e2 < 2; ++e2)
                for (int k2 = 0; k2 < m; ++k2) {
                    int a = e1 * m + k1, b = e2 * m + k2;
                    int e3 = e1 ^ e2;
                    int k3 = (e1 == 0) ? ((k1 + k2) % m) : ((k1 - k2 + m) % m);
                    // Wait: (r^k1 s)(r^k2 s^e2) = r^{k1 - k2} s^{1+e2}
                    G.mul[a][b] = e3 * m + k3;
                }
    for (int a = 0; a < n; ++a)
        for (int b = 0; b < n; ++b)
            if (G.mul[a][b] == 0) G.inv[a] = b;
    return G;
}

Group make_semidirect_7_3() {
    // Z_7 \rtimes Z_3: (a, b) * (c, d) = (a + 2^b * c mod 7, b + d mod 3)
    int n = 21;
    Group G; G.name = "Z7x|Z3"; G.n = n;
    G.mul.assign(n, vector<int>(n, 0));
    G.inv.assign(n, 0);
    int p2[3] = {1, 2, 4};
    for (int a = 0; a < 7; ++a)
        for (int b = 0; b < 3; ++b)
            for (int c = 0; c < 7; ++c)
                for (int d = 0; d < 3; ++d) {
                    int u = b * 7 + a, v = d * 7 + c;
                    int x = (a + p2[b] * c) % 7, y = (b + d) % 3;
                    G.mul[u][v] = y * 7 + x;
                }
    for (int a = 0; a < n; ++a)
        for (int b = 0; b < n; ++b)
            if (G.mul[a][b] == 0) G.inv[a] = b;
    return G;
}

Group make_S4() {
    vector<array<int,4>> perms;
    array<int,4> p = {0,1,2,3};
    do { perms.push_back(p); } while (next_permutation(p.begin(), p.end()));
    int n = 24;
    Group G; G.name = "S4"; G.n = n;
    G.mul.assign(n, vector<int>(n, 0));
    G.inv.assign(n, 0);
    map<array<int,4>, int> idx;
    for (int i = 0; i < n; ++i) idx[perms[i]] = i;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            array<int,4> c;
            for (int k = 0; k < 4; ++k) c[k] = perms[i][perms[j][k]];
            G.mul[i][j] = idx[c];
        }
    for (int a = 0; a < n; ++a)
        for (int b = 0; b < n; ++b)
            if (G.mul[a][b] == 0) G.inv[a] = b;
    return G;
}

struct Digraph {
    int n;
    uint32_t out[32], in[32], all_mask;
};

void build_cayley(const Group &G, uint32_t S, Digraph &D) {
    D.n = G.n;
    D.all_mask = (G.n == 32) ? ~0u : ((1u << G.n) - 1u);
    for (int i = 0; i < G.n; ++i) D.out[i] = D.in[i] = 0;
    for (int u = 0; u < G.n; ++u) {
        uint32_t s = S;
        while (s) {
            int g = __builtin_ctz(s); s &= s - 1;
            int v = G.mul[u][g];
            if (u != v) {
                D.out[u] |= (1u << v);
                D.in[v] |= (1u << u);
            }
        }
    }
}

inline uint32_t npp_vertex(const Digraph &D, int u) {
    uint32_t r = (1u << u) | D.out[u], o = D.out[u];
    while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= D.out[v]; }
    return r;
}

inline uint32_t nmm_vertex(const Digraph &D, int b) {
    uint32_t r = (1u << b) | D.in[b], i = D.in[b];
    while (i) { int v = __builtin_ctz(i); i &= i - 1; r |= D.in[v]; }
    return r;
}

inline bool is_qk_induced(const Digraph &D, uint32_t sub, uint32_t S) {
    uint32_t cov = S, x = S;
    while (x) {
        int v = __builtin_ctz(x); x &= x - 1;
        uint32_t o1 = D.out[v] & sub;
        cov |= o1;
        uint32_t y = o1;
        while (y) { int w = __builtin_ctz(y); y &= y - 1; cov |= (D.out[w] & sub); }
    }
    return (cov & sub) == sub;
}

// Fast exact check: does vertex 0 have ANY valid M-Completion QK?
// Also computes (valid_qks, total_qks) up to cap
struct CheckRes {
    int valid_cnt;
    int total_cnt;
    int bcnt;
    int mcnt;
    bool capped;
};

void dfs_qks(const Digraph &D, uint32_t sub, uint32_t cur, uint32_t avail,
             const uint32_t *nmm_B, int bcnt, CheckRes &res, int cap) {
    if (res.total_cnt >= cap) { res.capped = true; return; }
    if (avail == 0) {
        if (is_qk_induced(D, sub, cur)) {
            res.total_cnt++;
            bool ok = true;
            for (int i = 0; i < bcnt; ++i) {
                if ((cur & nmm_B[i]) == 0) { ok = false; break; }
            }
            if (ok) res.valid_cnt++;
        }
        return;
    }
    // Prune: any vertex in sub \ (cur U avail) that is NOT 2-dominated by (cur U avail) in D[sub] means dead branch?
    // Keep it simple & fast for |M| <= 18
    int v = __builtin_ctz(avail);
    uint32_t rest = avail & ~(1u << v);
    dfs_qks(D, sub, cur, rest, nmm_B, bcnt, res, cap);
    if (res.capped) return;
    uint32_t adj_v = (D.out[v] | D.in[v]) & sub;
    dfs_qks(D, sub, cur | (1u << v), rest & ~adj_v, nmm_B, bcnt, res, cap);
}

CheckRes eval_cayley_v0(const Digraph &D, int cap = 50000) {
    uint32_t npp0 = npp_vertex(D, 0);
    uint32_t B = D.in[0] & ~npp0;
    uint32_t M = D.all_mask & ~(1u | D.out[0] | D.in[0]);
    int bcnt = __builtin_popcount(B);
    int mcnt = __builtin_popcount(M);
    if (B == 0) return {1, 1, 0, mcnt, false};
    if (M == 0) return {0, 1, bcnt, 0, false};

    uint32_t nmm_B[32];
    int bi = 0;
    uint32_t bt = B;
    while (bt) {
        int b = __builtin_ctz(bt); bt &= bt - 1;
        uint32_t nm = nmm_vertex(D, b) & M;
        if (nm == 0) return {0, 1, bcnt, mcnt, false};
        nmm_B[bi++] = nm;
    }
    CheckRes res = {0, 0, bcnt, mcnt, false};
    // Check semicomplete fast path
    bool semi = true;
    uint32_t tmp = M;
    while (tmp) {
        int v = __builtin_ctz(tmp); tmp &= tmp - 1;
        if (((D.out[v] | D.in[v] | (1u << v)) & M) != M) { semi = false; break; }
    }
    if (semi) {
        uint32_t t = M;
        while (t) {
            int v = __builtin_ctz(t); t &= t - 1;
            if (is_qk_induced(D, M, 1u << v)) {
                res.total_cnt++;
                bool ok = true;
                for (int i = 0; i < bi; ++i) if (((1u << v) & nmm_B[i]) == 0) { ok = false; break; }
                if (ok) res.valid_cnt++;
            }
        }
        return res;
    }
    dfs_qks(D, M, 0, M, nmm_B, bi, res, cap);
    return res;
}

void search_group(const Group &G, bool allow_digons, mt19937_64 &rng) {
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };
    // Group elements into pairs {g, g^-1} (or singletons if g == g^-1)
    vector<pair<int,int>> pairs;
    vector<bool> used(G.n, false);
    used[0] = true;
    for (int g = 1; g < G.n; ++g) {
        if (used[g]) continue;
        int ig = G.inv[g];
        used[g] = used[ig] = true;
        pairs.push_back({g, ig});
    }

    double best_ratio = 2.0;
    int best_valid = 999999;
    uint32_t best_S = 0;
    int evals = 0;

    int restarts = 80;
    int steps = 600;
    for (int r = 0; r < restarts; ++r) {
        uint32_t S = 0;
        double p = 0.25 + 0.5 * (r % 5) / 4.0;
        for (auto [g, ig] : pairs) {
            if (g == ig) {
                if (allow_digons && rand_real() < p * 0.5) S |= (1u << g);
            } else {
                if (rand_real() < p) {
                    if (allow_digons && rand_real() < 0.2) S |= (1u << g) | (1u << ig);
                    else if (rng() & 1) S |= (1u << g);
                    else S |= (1u << ig);
                }
            }
        }
        Digraph D;
        build_cayley(G, S, D);
        CheckRes cur = eval_cayley_v0(D, 8000);
        evals++;
        auto energy = [&](const CheckRes &c) -> double {
            if (c.bcnt == 0) return 500.0;
            if (c.capped) return 300.0;
            double ratio = (double)c.valid_cnt / max(1, c.total_cnt);
            return (c.valid_cnt > 0 ? 100.0 : 0.0) + 50.0 * ratio + (c.bcnt < 2 ? 40.0 : 0.0);
        };
        double curE = energy(cur);
        if (!cur.capped && cur.valid_cnt == 0) {
            cout << "!!! FOUND EMPTY M-COMPLETION CAYLEY DIGRAPH on " << G.name
                 << (allow_digons ? " [dig]" : " [ori]") << " S=" << S
                 << " bcnt=" << cur.bcnt << " mcnt=" << cur.mcnt << " total_qks=" << cur.total_cnt << " !!!\n";
            return;
        }
        if (!cur.capped && cur.bcnt > 0) {
            double rat = (double)cur.valid_cnt / max(1, cur.total_cnt);
            if (cur.valid_cnt < best_valid || (cur.valid_cnt == best_valid && rat < best_ratio)) {
                best_valid = cur.valid_cnt; best_ratio = rat; best_S = S;
            }
        }

        for (int s = 0; s < steps; ++s) {
            double T = 25.0 * pow(0.01, (double)s / steps);
            int pi = rng() % pairs.size();
            auto [g, ig] = pairs[pi];
            uint32_t oldS = S;
            S &= ~((1u << g) | (1u << ig));
            if (g == ig) {
                if (allow_digons && (rng() & 1)) S |= (1u << g);
            } else {
                int m = allow_digons ? (rng() % 4) : (rng() % 3);
                if (m == 1) S |= (1u << g);
                else if (m == 2) S |= (1u << ig);
                else if (m == 3) S |= (1u << g) | (1u << ig);
            }
            if (S == oldS) continue;
            build_cayley(G, S, D);
            CheckRes nxt = eval_cayley_v0(D, 8000);
            evals++;
            if (!nxt.capped && nxt.valid_cnt == 0) {
                // Re-verify with huge cap!
                CheckRes v2 = eval_cayley_v0(D, 2000000);
                if (!v2.capped && v2.valid_cnt == 0) {
                    cout << "!!! FOUND EMPTY M-COMPLETION CAYLEY DIGRAPH on " << G.name
                         << (allow_digons ? " [dig]" : " [ori]") << " S=" << S
                         << " bcnt=" << v2.bcnt << " mcnt=" << v2.mcnt << " total_qks=" << v2.total_cnt << " !!!\n";
                    return;
                }
            }
            double nxtE = energy(nxt);
            if (nxtE <= curE || rand_real() < exp(-(nxtE - curE) / T)) {
                cur = nxt; curE = nxtE;
                if (!cur.capped && cur.bcnt > 0) {
                    double rat = (double)cur.valid_cnt / max(1, cur.total_cnt);
                    if (cur.valid_cnt < best_valid || (cur.valid_cnt == best_valid && rat < best_ratio)) {
                        best_valid = cur.valid_cnt; best_ratio = rat; best_S = S;
                    }
                }
            } else {
                S = oldS;
            }
        }
    }
    cout << setw(12) << left << G.name << (allow_digons ? " [dig]" : " [ori]")
         << " evals=" << setw(6) << evals << " best_valid=" << setw(4) << best_valid
         << " best_ratio=" << fixed << setprecision(4) << best_ratio << " S=" << best_S << "\n";
}

int main() {
    mt19937_64 rng(20261204);
    vector<Group> groups = {
        make_abelian({13}, "Z_13"),
        make_abelian({15}, "Z_15"),
        make_abelian({17}, "Z_17"),
        make_abelian({19}, "Z_19"),
        make_abelian({21}, "Z_21"),
        make_abelian({23}, "Z_23"),
        make_abelian({25}, "Z_25"),
        make_abelian({3, 5}, "Z_3xZ_5"),
        make_abelian({4, 4}, "Z_4xZ_4"),
        make_abelian({3, 6}, "Z_3xZ_6"),
        make_abelian({4, 5}, "Z_4xZ_5"),
        make_abelian({3, 7}, "Z_3xZ_7"),
        make_abelian({5, 5}, "Z_5xZ_5"),
        make_abelian({3, 3, 3}, "Z_3^3"),
        make_dihedral(7),
        make_dihedral(8),
        make_dihedral(9),
        make_dihedral(10),
        make_semidirect_7_3(),
        make_S4()
    };
    for (int dig = 0; dig <= 1; ++dig) {
        for (auto &G : groups) {
            search_group(G, dig == 1, rng);
        }
    }
    return 0;
}
