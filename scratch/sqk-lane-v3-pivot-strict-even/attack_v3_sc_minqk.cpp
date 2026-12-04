#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>

using u64 = uint64_t;
static inline int popc(u64 x) { return __builtin_popcountll(x); }
static inline int ctz(u64 x) { return __builtin_ctzll(x); }

struct Digraph {
    int n = 0;
    std::vector<u64> out, inn;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), inn(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); inn[v] |= (1ULL << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1ULL << v); inn[v] &= ~(1ULL << u); }
    bool source_free() const { for (int i = 0; i < n; ++i) if (!inn[i]) return false; return true; }
    bool sink_free() const { for (int i = 0; i < n; ++i) if (!out[i]) return false; return true; }
    bool is_oriented() const { for (int i = 0; i < n; ++i) if (out[i] & inn[i]) return false; return true; }
    bool is_sc() const {
        u64 all = all_mask();
        for (int d = 0; d < 2; ++d) {
            const auto& adj = (d == 0) ? out : inn;
            u64 vis = 1ULL, q = 1ULL;
            while (q) { int u = ctz(q); q &= q - 1; u64 nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
            if (vis != all) return false;
        }
        return true;
    }
    u64 all_mask() const { return (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL); }
};

std::vector<u64> build_hd3(const Digraph& D) {
    int n = D.n;
    std::vector<u64> u1(n, 0), d2(n, 0), d3(n, 0);
    for (int i = 0; i < n; ++i) u1[i] = D.out[i] | D.inn[i];
    for (int i = 0; i < n; ++i) {
        u64 r = u1[i], t = u1[i];
        while (t) { int j = ctz(t); t &= t - 1; r |= u1[j]; }
        d2[i] = r & ~(1ULL << i);
    }
    for (int i = 0; i < n; ++i) {
        u64 r = d2[i], t = d2[i];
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
            int v = ctz(cand); cand &= cand - 1;
            visR |= (1ULL << v);
            if (matchR[v] == -1 || self(self, matchR[v], visR)) {
                matchR[v] = u; matchL[u] = v; return true;
            }
        }
        return false;
    };
    int m = 0; u64 qm = Q;
    while (qm) { int u = ctz(qm); qm &= qm - 1; u64 visR = 0; if (dfs(dfs, u, visR)) ++m; }
    if (m == popc(Q)) return {m, 0ULL};
    u64 A = 0, visR = 0; std::vector<int> st;
    qm = Q;
    while (qm) { int u = ctz(qm); qm &= qm - 1; if (matchL[u] == -1) { A |= (1ULL << u); st.push_back(u); } }
    while (!st.empty()) {
        int u = st.back(); st.pop_back();
        u64 cand = hd3[u] & R & ~visR;
        while (cand) {
            int v = ctz(cand); cand &= cand - 1;
            visR |= (1ULL << v);
            int w = matchR[v];
            if (w != -1 && !(A & (1ULL << w))) { A |= (1ULL << w); st.push_back(w); }
        }
    }
    return {m, A};
}

u64 cl_qk_induced(const Digraph& D, u64 S, const std::vector<int>& order) {
    if (S == 0) return 0;
    int chosen = -1;
    for (int v : order) if (S & (1ULL << v)) { chosen = v; break; }
    u64 rem = S & ~((1ULL << chosen) | D.out[chosen]);
    u64 q = cl_qk_induced(D, rem, order);
    if ((D.inn[chosen] & q) == 0) q |= (1ULL << chosen);
    return q;
}

u64 reach2_set(const Digraph& D, u64 I) {
    u64 cov = I, o1 = 0, t = I;
    while (t) { int u = ctz(t); t &= t - 1; o1 |= D.out[u]; }
    cov |= o1; t = o1;
    while (t) { int u = ctz(t); t &= t - 1; cov |= D.out[u]; }
    return cov;
}

u64 v3_step(const Digraph& D, u64 Q, u64 A, const std::vector<int>& order, int mode) {
    u64 T = 0, t = A;
    while (t) { int a = ctz(t); t &= t - 1; T |= D.inn[a]; }
    T &= ~A;
    u64 Qrep = cl_qk_induced(D, T, order);
    u64 I = Qrep;
    if (mode == 0 || mode == 1) {
        u64 conflict = Qrep, r = Qrep;
        while (r) { int u = ctz(r); r &= r - 1; conflict |= D.out[u] | D.inn[u]; }
        I |= (Q & ~A & ~conflict);
    }
    if (mode == 0 || mode == 2) {
        u64 dom1 = I, r = I;
        while (r) { int u = ctz(r); r &= r - 1; dom1 |= D.out[u]; }
        u64 U = D.all_mask() & ~dom1;
        u64 QU = cl_qk_induced(D, U, order);
        u64 outQU = 0; r = QU;
        while (r) { int u = ctz(r); r &= r - 1; outQU |= D.out[u]; }
        return QU | (I & ~outQU);
    } else {
        for (int round = 0; round < 10; ++round) {
            u64 cov = reach2_set(D, I);
            if (cov == D.all_mask()) return I;
            u64 U2 = D.all_mask() & ~cov;
            u64 QU = cl_qk_induced(D, U2, order);
            u64 outQU = 0, r = QU;
            while (r) { int u = ctz(r); r &= r - 1; outQU |= D.out[u]; }
            I = QU | (I & ~outQU);
        }
        u64 dom1 = I, r = I;
        while (r) { int u = ctz(r); r &= r - 1; dom1 |= D.out[u]; }
        u64 U = D.all_mask() & ~dom1;
        u64 QU = cl_qk_induced(D, U, order);
        u64 outQU = 0; r = QU;
        while (r) { int u = ctz(r); r &= r - 1; outQU |= D.out[u]; }
        return QU | (I & ~outQU);
    }
}

void enum_qks(const Digraph& D, std::vector<u64>& out_qks, int cap = 300) {
    int n = D.n; u64 all = D.all_mask();
    std::vector<u64> r2(n, 0), adj(n, 0);
    for (int i = 0; i < n; ++i) {
        u64 r = (1ULL << i) | D.out[i], o = D.out[i];
        while (o) { int j = ctz(o); o &= o - 1; r |= D.out[j]; }
        r2[i] = r; adj[i] = (1ULL << i) | D.out[i] | D.inn[i];
    }
    auto dfs = [&](auto&& self, int idx, u64 cur, u64 cov, u64 avail) -> void {
        if ((int)out_qks.size() >= cap) return;
        if (cov == all) { out_qks.push_back(cur); return; }
        if (idx >= n) return;
        u64 mc = cov;
        for (int j = idx; j < n; ++j) if (avail & (1ULL << j)) mc |= r2[j];
        if (mc != all) return;
        if (avail & (1ULL << idx)) self(self, idx + 1, cur | (1ULL << idx), cov | r2[idx], avail & ~adj[idx]);
        self(self, idx + 1, cur, cov, avail & ~(1ULL << idx));
    };
    dfs(dfs, 0, 0, 0, all);
}

// Build a random SC oriented digraph starting from a Hamiltonian cycle + random chords
Digraph make_random_sc_ori(int n, double p, std::mt19937_64& rng) {
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    std::uniform_real_distribution<double> U(0, 1);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if ((D.out[i] >> j) & 1ULL) continue;
            if ((D.out[j] >> i) & 1ULL) continue;
            if (U(rng) < p) {
                if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            }
        }
    }
    return D;
}

int main() {
    std::mt19937_64 rng(20261204);
    std::cout << "=== Hunting SC Oriented v3 cycles (modes 0,1,2,3) & Min-QK v3 cycles ===\n";
    int sc_ori_bad = 0;
    int sc_ori_cyc[4] = {0, 0, 0, 0};
    int minqk_bad = 0;
    int minqk_cyc[4] = {0, 0, 0, 0};

    for (int n : {11, 12, 13, 14, 15, 16}) {
        std::vector<int> ord(n);
        for (int i = 0; i < n; ++i) ord[i] = i;
        for (double p : {0.03, 0.06, 0.10, 0.14}) {
            int trials = (n <= 13) ? 800 : 400;
            for (int tr = 0; tr < trials; ++tr) {
                Digraph D = make_random_sc_ori(n, p, rng);
                auto hd3 = build_hd3(D);
                std::vector<u64> qks;
                enum_qks(D, qks, 150);
                if (qks.empty()) continue;
                int min_sz = n + 1;
                for (u64 Q : qks) min_sz = std::min(min_sz, popc(Q));
                for (u64 Q0 : qks) {
                    auto [m0, A0] = hd3_match_and_violator(n, Q0, hd3);
                    if (m0 == popc(Q0)) continue;
                    sc_ori_bad++;
                    bool is_min = (popc(Q0) == min_sz);
                    if (is_min) minqk_bad++;
                    for (int mode = 0; mode < 4; ++mode) {
                        std::unordered_map<u64, int> seen;
                        u64 Q = Q0;
                        for (int s = 0; s < 25; ++s) {
                            if (seen.count(Q)) {
                                sc_ori_cyc[mode]++;
                                if (is_min) minqk_cyc[mode]++;
                                if (sc_ori_cyc[mode] <= 2 || (is_min && minqk_cyc[mode] <= 2)) {
                                    std::cout << "SC_ORI_CYCLE mode=" << mode << " n=" << n
                                              << " is_min=" << is_min << " |Q0|=" << popc(Q0)
                                              << " min_sz=" << min_sz << " Q0=" << Q0
                                              << " cyc_len=" << (s - seen[Q]) << " masks=[";
                                    for (int i = 0; i < n; ++i) { if (i) std::cout << ","; std::cout << D.out[i]; }
                                    std::cout << "]\n";
                                }
                                break;
                            }
                            seen[Q] = s;
                            auto [m, A] = hd3_match_and_violator(n, Q, hd3);
                            if (m == popc(Q)) break;
                            Q = v3_step(D, Q, A, ord, mode);
                        }
                    }
                }
            }
        }
    }
    std::cout << "SC Oriented summary: bad_qks=" << sc_ori_bad << " (min_qks=" << minqk_bad << ")\n";
    for (int m = 0; m < 4; ++m) {
        std::cout << "  mode=" << m << ": sc_ori_cycles=" << sc_ori_cyc[m]
                  << " (from_min_qk=" << minqk_cyc[m] << ")\n";
    }
    return 0;
}
