#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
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
    bool sink_free() const {
        for (int i = 0; i < n; ++i) if (out[i] == 0) return false;
        return true;
    }
    bool is_oriented() const {
        for (int i = 0; i < n; ++i) if (out[i] & inn[i]) return false;
        return true;
    }
    bool is_sc() const {
        u64 all = all_mask();
        for (int dir = 0; dir < 2; ++dir) {
            const auto& adj = (dir == 0) ? out : inn;
            u64 vis = 1ULL, q = 1ULL;
            while (q) {
                int u = ctz(q); q &= q - 1;
                u64 nxt = adj[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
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
    int m = 0;
    u64 qm = Q;
    while (qm) { int u = ctz(qm); qm &= qm - 1; u64 visR = 0; if (dfs(dfs, u, visR)) ++m; }
    if (m == popc(Q)) return {m, 0ULL};
    u64 A = 0, visR = 0;
    std::vector<int> st;
    qm = Q;
    while (qm) {
        int u = ctz(qm); qm &= qm - 1;
        if (matchL[u] == -1) { A |= (1ULL << u); st.push_back(u); }
    }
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
    cov |= o1;
    t = o1;
    while (t) { int u = ctz(t); t &= t - 1; cov |= D.out[u]; }
    return cov;
}

bool is_valid_qk(const Digraph& D, u64 Q) {
    u64 t = Q;
    while (t) { int u = ctz(t); t &= t - 1; if (D.out[u] & Q) return false; }
    return reach2_set(D, Q) == D.all_mask();
}

// Repair modes:
// 0: U1-lift (keep Q\A non-adj to Qrep, then CL-lift on V \ N^+[I])
// 1: Iterated U2-repair (keep Q\A non-adj to Qrep, while V \ N^{<=2}[I] != empty, add CL-QK(U2) and prune N^+(Q_U2) from I)
// 2: U1-lift from I = Qrep only
// 3: Iterated U2-repair from I = Qrep only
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
        // Iterated U2-repair (falls back to U1-lift if >10 rounds)
        for (int round = 0; round < 10; ++round) {
            u64 cov = reach2_set(D, I);
            if (cov == D.all_mask()) return I;
            u64 U2 = D.all_mask() & ~cov;
            u64 QU = cl_qk_induced(D, U2, order);
            u64 outQU = 0, r = QU;
            while (r) { int u = ctz(r); r &= r - 1; outQU |= D.out[u]; }
            I = QU | (I & ~outQU);
        }
        // fallback U1
        u64 dom1 = I, r = I;
        while (r) { int u = ctz(r); r &= r - 1; dom1 |= D.out[u]; }
        u64 U = D.all_mask() & ~dom1;
        u64 QU = cl_qk_induced(D, U, order);
        u64 outQU = 0; r = QU;
        while (r) { int u = ctz(r); r &= r - 1; outQU |= D.out[u]; }
        return QU | (I & ~outQU);
    }
}

void enum_qks(const Digraph& D, std::vector<u64>& out_qks, int cap = 200) {
    int n = D.n;
    u64 all = D.all_mask();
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

Digraph make_random_sf(int n, double p, bool oriented, bool force_sink_free, std::mt19937_64& rng) {
    Digraph D(n);
    std::uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (oriented) {
                if (U(rng) < p) { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
            } else {
                if (U(rng) < p) D.add_arc(i, j);
                if (U(rng) < p) D.add_arc(j, i);
            }
        }
    }
    int guard = 0;
    while (!D.source_free() && ++guard < 200) {
        for (int i = 0; i < n; ++i) if (D.inn[i] == 0) {
            int j = (i + 1 + rng() % (n - 1)) % n;
            if (oriented && ((D.out[i] >> j) & 1ULL)) {
                if (popc(D.inn[j]) > 1) D.del_arc(i, j); else continue;
            }
            D.add_arc(j, i);
        }
    }
    if (force_sink_free) {
        guard = 0;
        while (!D.sink_free() && ++guard < 200) {
            for (int i = 0; i < n; ++i) if (D.out[i] == 0) {
                int j = (i + 1 + rng() % (n - 1)) % n;
                if (oriented && ((D.inn[i] >> j) & 1ULL)) {
                    if (popc(D.inn[i]) > 1) D.del_arc(j, i); else continue;
                }
                D.add_arc(i, j);
            }
        }
    }
    return D;
}

int main() {
    std::mt19937_64 rng(7772026);
    std::cout << "=== Testing ALL 4 v3 repair modes (0:U1-keep, 1:U2-keep, 2:U1-only, 3:U2-only) ===\n";
    int cyc_cnt[4] = {0, 0, 0, 0};
    int sc_cyc_cnt[4] = {0, 0, 0, 0};
    int sf_cyc_cnt[4] = {0, 0, 0, 0};
    int max_steps[4] = {0, 0, 0, 0};
    int bad_qks_tested = 0;

    for (int n : {10, 11, 12, 13, 14, 15, 16}) {
        std::vector<int> ord(n);
        for (int i = 0; i < n; ++i) ord[i] = i;
        for (int force_sink = 0; force_sink <= 1; ++force_sink) {
            for (int ori = 0; ori <= 1; ++ori) {
                double ps[] = {0.09, 0.13, 0.17};
                for (double p : ps) {
                    int trials = (n <= 13) ? 400 : 250;
                    for (int tr = 0; tr < trials; ++tr) {
                        Digraph D = make_random_sf(n, p, ori == 1, force_sink == 1, rng);
                        if (!D.source_free()) continue;
                        auto hd3 = build_hd3(D);
                        std::vector<u64> qks;
                        enum_qks(D, qks, 120);
                        bool is_sc = D.is_sc();
                        bool is_sf = D.sink_free();
                        for (u64 Q0 : qks) {
                            auto [m0, A0] = hd3_match_and_violator(n, Q0, hd3);
                            if (m0 == popc(Q0)) continue;
                            bad_qks_tested++;
                            for (int mode = 0; mode < 4; ++mode) {
                                std::unordered_map<u64, int> seen;
                                u64 Q = Q0;
                                for (int s = 0; s < 30; ++s) {
                                    if (seen.count(Q)) {
                                        int clen = s - seen[Q];
                                        cyc_cnt[mode]++;
                                        if (is_sf) sf_cyc_cnt[mode]++;
                                        if (is_sc) sc_cyc_cnt[mode]++;
                                        if ((cyc_cnt[mode] <= 2) || (is_sf && sf_cyc_cnt[mode] <= 2) || (is_sc && sc_cyc_cnt[mode] <= 2)) {
                                            std::cout << "CYCLE mode=" << mode << " n=" << n << " ori=" << D.is_oriented()
                                                      << " sink_free=" << is_sf << " sc=" << is_sc
                                                      << " Q0=" << Q0 << " cyc_len=" << clen << " masks=[";
                                            for (int i = 0; i < n; ++i) { if (i) std::cout << ","; std::cout << D.out[i]; }
                                            std::cout << "]\n";
                                        }
                                        break;
                                    }
                                    seen[Q] = s;
                                    auto [m, A] = hd3_match_and_violator(n, Q, hd3);
                                    if (m == popc(Q)) {
                                        max_steps[mode] = std::max(max_steps[mode], s);
                                        break;
                                    }
                                    Q = v3_step(D, Q, A, ord, mode);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    std::cout << "Summary: bad_qks_tested=" << bad_qks_tested << "\n";
    for (int m = 0; m < 4; ++m) {
        std::cout << "  mode=" << m << ": cycles=" << cyc_cnt[m]
                  << " (sink_free=" << sf_cyc_cnt[m] << ", sc=" << sc_cyc_cnt[m] << ")"
                  << " max_conv_steps=" << max_steps[m] << "\n";
    }
    return 0;
}
