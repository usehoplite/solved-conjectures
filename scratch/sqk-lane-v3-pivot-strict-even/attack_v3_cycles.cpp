#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using u64 = uint64_t;
static inline int popc(u64 x) { return __builtin_popcountll(x); }
static inline int ctz(u64 x) { return __builtin_ctzll(x); }

struct Digraph {
    int n = 0;
    std::vector<u64> out, inn;
    Digraph() = default;
    Digraph(int n_) : n(n_), out(n_, 0), inn(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        inn[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        inn[v] &= ~(1ULL << u);
    }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (inn[i] == 0) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; ++i) if (out[i] & inn[i]) return false;
        return true;
    }
    u64 all_mask() const { return (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL); }
};

std::vector<u64> build_hd3(const Digraph& D) {
    int n = D.n;
    std::vector<u64> u1(n, 0), d2(n, 0), d3(n, 0);
    for (int i = 0; i < n; ++i) u1[i] = D.out[i] | D.inn[i];
    for (int i = 0; i < n; ++i) {
        u64 r = u1[i];
        u64 t = u1[i];
        while (t) { int j = ctz(t); t &= t - 1; r |= u1[j]; }
        d2[i] = r & ~(1ULL << i);
    }
    for (int i = 0; i < n; ++i) {
        u64 r = d2[i];
        u64 t = d2[i];
        while (t) { int j = ctz(t); t &= t - 1; r |= u1[j]; }
        d3[i] = r & ~(1ULL << i);
    }
    return d3;
}

std::pair<int, u64> hd3_match_and_violator(int n, u64 Q, const std::vector<u64>& hd3) {
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    u64 R = all & ~Q;
    std::vector<int> matchR(n, -1), matchL(n, -1);

    auto dfs = [&](auto&& self, int u, u64& visR) -> bool {
        u64 cand = hd3[u] & R & ~visR;
        while (cand) {
            int v = ctz(cand);
            cand &= cand - 1;
            visR |= (1ULL << v);
            if (matchR[v] == -1 || self(self, matchR[v], visR)) {
                matchR[v] = u;
                matchL[u] = v;
                return true;
            }
        }
        return false;
    };

    int m = 0;
    u64 qm = Q;
    while (qm) {
        int u = ctz(qm);
        qm &= qm - 1;
        u64 visR = 0;
        if (dfs(dfs, u, visR)) ++m;
    }
    int qsz = popc(Q);
    if (m == qsz) return {m, 0ULL};

    u64 A = 0, visR = 0;
    std::vector<int> st;
    qm = Q;
    while (qm) {
        int u = ctz(qm);
        qm &= qm - 1;
        if (matchL[u] == -1) {
            A |= (1ULL << u);
            st.push_back(u);
        }
    }
    while (!st.empty()) {
        int u = st.back(); st.pop_back();
        u64 cand = hd3[u] & R & ~visR;
        while (cand) {
            int v = ctz(cand);
            cand &= cand - 1;
            visR |= (1ULL << v);
            int w = matchR[v];
            if (w != -1 && !(A & (1ULL << w))) {
                A |= (1ULL << w);
                st.push_back(w);
            }
        }
    }
    return {m, A};
}

u64 cl_qk_induced(const Digraph& D, u64 S, const std::vector<int>& order) {
    if (S == 0) return 0;
    int chosen = -1;
    for (int v : order) {
        if (S & (1ULL << v)) { chosen = v; break; }
    }
    u64 rem = S & ~((1ULL << chosen) | D.out[chosen]);
    u64 q = cl_qk_induced(D, rem, order);
    if ((D.inn[chosen] & q) == 0) {
        q |= (1ULL << chosen);
        q &= ~D.out[chosen];
    }
    return q;
}

void enum_qks_induced(const Digraph& D, u64 S, std::vector<u64>& out_qks, int cap = 512) {
    std::vector<int> verts;
    u64 t = S;
    while (t) { int v = ctz(t); t &= t - 1; verts.push_back(v); }
    int k = (int)verts.size();
    std::vector<u64> r2(k, 0), adj(k, 0);
    for (int i = 0; i < k; ++i) {
        int u = verts[i];
        u64 o = D.out[u] & S;
        u64 r = (1ULL << u) | o;
        u64 o2 = o;
        while (o2) { int v = ctz(o2); o2 &= o2 - 1; r |= (D.out[v] & S); }
        r2[i] = r;
        adj[i] = (1ULL << u) | (D.out[u] & S) | (D.inn[u] & S);
    }
    auto dfs = [&](auto&& self, int idx, u64 cur, u64 cov, u64 avail) -> void {
        if ((int)out_qks.size() >= cap) return;
        if (cov == S) { out_qks.push_back(cur); return; }
        if (idx >= k) return;
        u64 mc = cov;
        for (int j = idx; j < k; ++j) if (avail & (1ULL << verts[j])) mc |= r2[j];
        if (mc != S) return;
        int u = verts[idx];
        if (avail & (1ULL << u)) {
            self(self, idx + 1, cur | (1ULL << u), cov | r2[idx], avail & ~adj[idx]);
        }
        self(self, idx + 1, cur, cov, avail & ~(1ULL << u));
    };
    dfs(dfs, 0, 0, 0, S);
}

u64 v3_step(const Digraph& D, u64 Q, u64 A, const std::vector<int>& order, int mode) {
    u64 T = 0;
    u64 t = A;
    while (t) { int a = ctz(t); t &= t - 1; T |= D.inn[a]; }
    T &= ~A;
    u64 Qrep = cl_qk_induced(D, T, order);
    u64 I = Qrep;
    if (mode == 0) {
        u64 conflict = Qrep;
        u64 r = Qrep;
        while (r) { int u = ctz(r); r &= r - 1; conflict |= D.out[u] | D.inn[u]; }
        I |= (Q & ~A & ~conflict);
    }
    u64 dom1 = I;
    u64 r = I;
    while (r) { int u = ctz(r); r &= r - 1; dom1 |= D.out[u]; }
    u64 U = D.all_mask() & ~dom1;
    u64 QU = cl_qk_induced(D, U, order);
    u64 outQU = 0;
    r = QU;
    while (r) { int u = ctz(r); r &= r - 1; outQU |= D.out[u]; }
    u64 Qnext = QU | (I & ~outQU);
    return Qnext;
}

struct RunRes { bool ok; int steps; int cycle_len; std::vector<u64> trace; };

RunRes run_v3(const Digraph& D, u64 Q0, const std::vector<u64>& hd3, const std::vector<int>& order, int mode, int max_steps = 40) {
    std::unordered_map<u64, int> seen;
    std::vector<u64> trace;
    u64 Q = Q0;
    for (int s = 0; s < max_steps; ++s) {
        auto it = seen.find(Q);
        if (it != seen.end()) {
            return {false, s, s - it->second, trace};
        }
        seen[Q] = s;
        trace.push_back(Q);
        auto [m, A] = hd3_match_and_violator(D.n, Q, hd3);
        if (m == popc(Q)) return {true, s, 0, trace};
        Q = v3_step(D, Q, A, order, mode);
    }
    return {false, max_steps, -1, trace};
}

void print_digraph(const Digraph& D, const std::string& label) {
    std::cout << label << " n=" << D.n << " ori=" << D.is_oriented() << " masks=[";
    for (int i = 0; i < D.n; ++i) {
        if (i) std::cout << ",";
        std::cout << D.out[i];
    }
    std::cout << "]\n";
}

bool find_nondet_cycle(const Digraph& D, int mode, int qk_cap = 200, bool verbose = false) {
    auto hd3 = build_hd3(D);
    std::vector<u64> qks;
    enum_qks_induced(D, D.all_mask(), qks, qk_cap);
    std::unordered_map<u64, int> id;
    std::vector<u64> bad_qks;
    for (u64 Q : qks) {
        auto [m, A] = hd3_match_and_violator(D.n, Q, hd3);
        if (m < popc(Q)) {
            id[Q] = (int)bad_qks.size();
            bad_qks.push_back(Q);
        }
    }
    if (bad_qks.empty()) return false;
    int B = (int)bad_qks.size();
    std::vector<std::vector<int>> adj(B);
    for (int i = 0; i < B; ++i) {
        u64 Q = bad_qks[i];
        auto [m, A] = hd3_match_and_violator(D.n, Q, hd3);
        u64 T = 0, t = A;
        while (t) { int a = ctz(t); t &= t - 1; T |= D.inn[a]; }
        T &= ~A;
        std::vector<u64> qreps;
        enum_qks_induced(D, T, qreps, 32);
        std::unordered_set<int> nexts;
        for (u64 Qrep : qreps) {
            u64 I = Qrep;
            if (mode == 0) {
                u64 conflict = Qrep, r = Qrep;
                while (r) { int u = ctz(r); r &= r - 1; conflict |= D.out[u] | D.inn[u]; }
                I |= (Q & ~A & ~conflict);
            }
            u64 dom1 = I, r = I;
            while (r) { int u = ctz(r); r &= r - 1; dom1 |= D.out[u]; }
            u64 U = D.all_mask() & ~dom1;
            std::vector<u64> qUs;
            enum_qks_induced(D, U, qUs, 32);
            for (u64 QU : qUs) {
                u64 outQU = 0, r2 = QU;
                while (r2) { int u = ctz(r2); r2 &= r2 - 1; outQU |= D.out[u]; }
                u64 Qnext = QU | (I & ~outQU);
                auto it = id.find(Qnext);
                if (it != id.end()) nexts.insert(it->second);
            }
        }
        adj[i].assign(nexts.begin(), nexts.end());
    }
    std::vector<int> color(B, 0), parent(B, -1);
    std::vector<int> cyc;
    auto dfs = [&](auto&& self, int u) -> bool {
        color[u] = 1;
        for (int v : adj[u]) {
            if (color[v] == 1) {
                cyc.push_back(v);
                int cur = u;
                while (cur != v) { cyc.push_back(cur); cur = parent[cur]; }
                std::reverse(cyc.begin(), cyc.end());
                return true;
            }
            if (color[v] == 0) {
                parent[v] = u;
                if (self(self, v)) return true;
            }
        }
        color[u] = 2;
        return false;
    };
    for (int i = 0; i < B; ++i) {
        if (color[i] == 0 && dfs(dfs, i)) {
            if (verbose) {
                print_digraph(D, "NONDET_CYCLE_FOUND mode=" + std::to_string(mode));
                std::cout << "  cycle_len=" << cyc.size() << " QKs:";
                for (int idx : cyc) std::cout << " " << bad_qks[idx];
                std::cout << "\n";
            }
            return true;
        }
    }
    return false;
}

Digraph make_random_sf(int n, double p, bool oriented, std::mt19937_64& rng) {
    Digraph D(n);
    std::uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (oriented) {
                double r = U(rng);
                if (r < p) {
                    if (rng() & 1) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            } else {
                if (U(rng) < p) D.add_arc(i, j);
                if (U(rng) < p) D.add_arc(j, i);
            }
        }
    }
    while (!D.source_free()) {
        for (int i = 0; i < n; ++i) {
            if (D.inn[i] == 0) {
                int j = (i + 1 + (rng() % (n - 1))) % n;
                if (oriented && (D.out[i] & (1ULL << j))) {
                    if (popc(D.inn[j]) > 1) D.del_arc(i, j);
                    else continue;
                }
                D.add_arc(j, i);
            }
        }
    }
    return D;
}

int main() {
    std::mt19937_64 rng(421337);
    std::cout << "=== PHASE 1: Nondeterministic v3 cycle hunt (all Q_rep, all Q_U) ===\n";
    int nondet_found[2] = {0, 0};
    int det_found[2] = {0, 0};
    int max_det_steps[2] = {0, 0};
    int total_bad_graphs = 0;

    for (int n : {10, 11, 12, 13, 14}) {
        for (int ori = 0; ori <= 1; ++ori) {
            double ps[] = {0.10, 0.14, 0.18, 0.24};
            for (double p : ps) {
                for (int trial = 0; trial < 400; ++trial) {
                    Digraph D = make_random_sf(n, p, ori == 1, rng);
                    if (!D.source_free()) continue;
                    auto hd3 = build_hd3(D);
                    std::vector<u64> qks;
                    enum_qks_induced(D, D.all_mask(), qks, 150);
                    bool has_bad = false;
                    std::vector<int> ord(n);
                    for (int i = 0; i < n; ++i) ord[i] = i;
                    for (u64 Q : qks) {
                        auto [m, A] = hd3_match_and_violator(n, Q, hd3);
                        if (m < popc(Q)) {
                            has_bad = true;
                            for (int mode = 0; mode < 2; ++mode) {
                                auto res = run_v3(D, Q, hd3, ord, mode, 30);
                                if (!res.ok) {
                                    det_found[mode]++;
                                    if (det_found[mode] <= 3) {
                                        print_digraph(D, "DET_CYCLE mode=" + std::to_string(mode));
                                        std::cout << "  Q0=" << Q << " cyc_len=" << res.cycle_len << "\n";
                                    }
                                } else {
                                    max_det_steps[mode] = std::max(max_det_steps[mode], res.steps);
                                }
                            }
                        }
                    }
                    if (has_bad) {
                        total_bad_graphs++;
                        for (int mode = 0; mode < 2; ++mode) {
                            if (nondet_found[mode] < 5) {
                                if (find_nondet_cycle(D, mode, 150, true)) {
                                    nondet_found[mode]++;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    std::cout << "Phase 1 summary: bad_graphs=" << total_bad_graphs
              << " det_cycles(A,B)=(" << det_found[0] << "," << det_found[1] << ")"
              << " max_det_steps(A,B)=(" << max_det_steps[0] << "," << max_det_steps[1] << ")"
              << " nondet_cycles(A,B)=(" << nondet_found[0] << "," << nondet_found[1] << ")\n\n";

    std::cout << "=== PHASE 2: Targeted SA maximizing v3 steps & hunting deterministic cycles (n=12..24) ===\n";
    for (int n : {12, 14, 16, 18, 20, 24}) {
        int best_steps = 0;
        int cyc_cnt = 0;
        std::vector<int> ord(n);
        for (int i = 0; i < n; ++i) ord[i] = i;

        for (int restart = 0; restart < 40; ++restart) {
            bool ori = (restart % 2 == 0);
            double p = 0.08 + 0.04 * (restart % 4);
            Digraph D = make_random_sf(n, p, ori, rng);

            auto eval = [&](const Digraph& G) -> std::tuple<int, int, u64> {
                auto hd3 = build_hd3(G);
                int worst_s = 0;
                int has_cyc = 0;
                u64 worst_Q = 0;
                std::vector<int> o = ord;
                for (int r = 0; r < 12; ++r) {
                    if (r > 0) std::shuffle(o.begin(), o.end(), rng);
                    u64 Q = cl_qk_induced(G, G.all_mask(), o);
                    auto res = run_v3(G, Q, hd3, ord, 0, 25);
                    if (!res.ok) {
                        return {1000, res.cycle_len, Q};
                    }
                    if (res.steps > worst_s) {
                        worst_s = res.steps;
                        worst_Q = Q;
                    }
                }
                return {worst_s, has_cyc, worst_Q};
            };

            auto [cur_score, cur_cyc, cur_Q] = eval(D);
            for (int iter = 0; iter < 150; ++iter) {
                if (cur_score >= 1000) {
                    cyc_cnt++;
                    print_digraph(D, "SA_DET_CYCLE n=" + std::to_string(n));
                    std::cout << "  Q0=" << cur_Q << " cyc_len=" << cur_cyc << "\n";
                    break;
                }
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((D2.out[u] >> v) & 1ULL) {
                    D2.del_arc(u, v);
                    if (D2.inn[v] == 0) continue;
                } else {
                    if (ori && ((D2.out[v] >> u) & 1ULL)) D2.del_arc(v, u);
                    if (D2.inn[u] == 0) continue;
                    D2.add_arc(u, v);
                }
                if (!D2.source_free()) continue;
                auto [sc2, cyc2, q2] = eval(D2);
                if (sc2 >= cur_score || (rng() % 20 == 0)) {
                    D = std::move(D2);
                    cur_score = sc2; cur_cyc = cyc2; cur_Q = q2;
                    if (cur_score < 1000 && cur_score > best_steps) {
                        best_steps = cur_score;
                    }
                }
            }
        }
        std::cout << "n=" << n << ": best_steps=" << best_steps << " det_cycles=" << cyc_cnt << "\n";
    }
    return 0;
}
