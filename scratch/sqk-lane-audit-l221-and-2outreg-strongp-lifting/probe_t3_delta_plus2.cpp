#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <unordered_set>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    array<uint32_t, 16> adj{};
    array<uint32_t, 16> radj{};
    void build_radj() {
        radj.fill(0);
        for (int u = 0; u < n; ++u) {
            uint32_t m = adj[u];
            while (m) { int v = __builtin_ctz(m); radj[v] |= (1u << u); m &= m - 1; }
        }
    }
};

bool is_sf(const Digraph& D) {
    for (int u = 0; u < D.n; ++u) if (D.radj[u] == 0) return false;
    return true;
}

bool is_sc(const Digraph& D) {
    if (D.n <= 1) return true;
    uint32_t full = (1u << D.n) - 1;
    for (int dir = 0; dir < 2; ++dir) {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            uint32_t nxt = 0;
            while (q) { int u = __builtin_ctz(q); nxt |= (dir == 0 ? D.adj[u] : D.radj[u]); q &= q - 1; }
            q = nxt & ~vis; vis |= q;
        }
        if (vis != full) return false;
    }
    return true;
}

vector<pair<uint32_t, uint32_t>> get_qks(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    vector<pair<uint32_t, uint32_t>> res;
    for (uint32_t mask = 1; mask <= full; ++mask) {
        bool ind = true;
        uint32_t m = mask;
        while (m) { int u = __builtin_ctz(m); if (D.adj[u] & mask) { ind = false; break; } m &= m - 1; }
        if (!ind) continue;
        uint32_t n1 = mask;
        m = mask;
        while (m) { int u = __builtin_ctz(m); n1 |= D.adj[u]; m &= m - 1; }
        uint32_t n2 = n1, fr = n1 & ~mask;
        while (fr) { int u = __builtin_ctz(fr); n2 |= D.adj[u]; fr &= fr - 1; }
        if (n2 == full) res.push_back({mask, n1});
    }
    return res;
}

// Check if Q is a maximal independent set of D
bool is_max_is(const Digraph& D, uint32_t Q) {
    uint32_t blocked = Q;
    uint32_t m = Q;
    while (m) {
        int u = __builtin_ctz(m);
        blocked |= D.adj[u] | D.radj[u];
        m &= m - 1;
    }
    return blocked == ((1u << D.n) - 1);
}

// Check if Q is a Chvatal-Lovasz QK:
// Recursively pick some v, peel N^+[v], take CL-QK Q' of D - N^+[v]; if Q' cap N^-(v) == 0, return Q' U {v}, else Q'.
// Even simpler: check if greedy CL-QK starting from min-indeg or max-outdeg vertex has a Strong-P mate!
uint32_t cl_qk_greedy(const Digraph& D, uint32_t active, int mode) {
    if (active == 0) return 0;
    // mode 0: pick vertex with max out-deg in active; mode 1: pick vertex with min in-deg in active
    int best_v = -1, best_val = (mode == 0 ? -1 : 999);
    uint32_t m = active;
    while (m) {
        int u = __builtin_ctz(m);
        int val = (mode == 0) ? __builtin_popcount(D.adj[u] & active) : __builtin_popcount(D.radj[u] & active);
        if ((mode == 0 && val > best_val) || (mode == 1 && val < best_val)) {
            best_val = val; best_v = u;
        }
        m &= m - 1;
    }
    uint32_t rem = active & ~((1u << best_v) | D.adj[best_v]);
    uint32_t Qp = cl_qk_greedy(D, rem, mode);
    if ((Qp & D.radj[best_v]) == 0) Qp |= (1u << best_v);
    return Qp;
}

struct T3Stats {
    int total = 0;
    int no_sp_at_all = 0;
    int any_qk_fail = 0;
    int all_min_qk_fail = 0;      // EVERY min-size QK fails
    int some_min_qk_fail = 0;     // SOME min-size QK fails
    int some_max_qk_fail = 0;     // SOME max-size QK fails
    int some_maxcov_qk_fail = 0;  // SOME max-1-coverage QK fails
    int all_maxcov_qk_fail = 0;   // EVERY max-1-coverage QK fails
    int some_maxis_qk_fail = 0;   // SOME maximal-IS QK fails
    int cl_maxout_fail = 0;
    int cl_minindeg_fail = 0;
    int some_r0_dplus2 = 0;       // max-1-cov QK has Delta^+(D[R0]) == 2
};

void eval_graph(const Digraph& D, T3Stats& st) {
    st.total++;
    uint32_t full = (1u << D.n) - 1;
    auto qks = get_qks(D);
    vector<bool> has_mate(qks.size(), false);
    bool any_sp = false;
    for (size_t i = 0; i < qks.size(); ++i) {
        for (size_t j = 0; j < qks.size(); ++j) {
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == full) {
                has_mate[i] = true;
                any_sp = true;
                break;
            }
        }
    }
    if (!any_sp) st.no_sp_at_all++;

    int min_sz = 99, max_sz = 0, max_cov = 0;
    for (auto& [q, c] : qks) {
        min_sz = min(min_sz, __builtin_popcount(q));
        max_sz = max(max_sz, __builtin_popcount(q));
        max_cov = max(max_cov, __builtin_popcount(c));
    }
    bool f_any = false, f_smin = false, f_amin = true, f_smax = false, f_smaxc = false, f_amaxc = true, f_smaxis = false;
    bool r0_dp2 = false;
    for (size_t i = 0; i < qks.size(); ++i) {
        auto [q, c] = qks[i];
        int sz = __builtin_popcount(q), cov = __builtin_popcount(c);
        if (!has_mate[i]) {
            f_any = true;
            if (sz == min_sz) f_smin = true;
            if (sz == max_sz) f_smax = true;
            if (cov == max_cov) f_smaxc = true;
            if (is_max_is(D, q)) f_smaxis = true;
        } else {
            if (sz == min_sz) f_amin = false;
            if (cov == max_cov) f_amaxc = false;
        }
        if (cov == max_cov) {
            uint32_t R0 = full & ~c;
            uint32_t m = R0;
            while (m) {
                int u = __builtin_ctz(m);
                if (__builtin_popcount(D.adj[u] & R0) >= 2) r0_dp2 = true;
                m &= m - 1;
            }
        }
    }
    if (f_any) st.any_qk_fail++;
    if (f_smin) st.some_min_qk_fail++;
    if (f_amin) st.all_min_qk_fail++;
    if (f_smax) st.some_max_qk_fail++;
    if (f_smaxc) st.some_maxcov_qk_fail++;
    if (f_amaxc) st.all_maxcov_qk_fail++;
    if (f_smaxis) st.some_maxis_qk_fail++;
    if (r0_dp2) st.some_r0_dplus2++;

    uint32_t q_cl0 = cl_qk_greedy(D, full, 0);
    uint32_t q_cl1 = cl_qk_greedy(D, full, 1);
    for (size_t i = 0; i < qks.size(); ++i) {
        if (qks[i].first == q_cl0 && !has_mate[i]) st.cl_maxout_fail++;
        if (qks[i].first == q_cl1 && !has_mate[i]) st.cl_minindeg_fail++;
    }
}

void print_stats(const string& label, const T3Stats& st) {
    cout << label << " (N=" << st.total << "): noSP=" << st.no_sp_at_all
         << " | anyFail=" << st.any_qk_fail
         << " someMin=" << st.some_min_qk_fail << " allMin=" << st.all_min_qk_fail
         << " someMax=" << st.some_max_qk_fail
         << " someMaxCov=" << st.some_maxcov_qk_fail << " allMaxCov=" << st.all_maxcov_qk_fail
         << " someMaxIS=" << st.some_maxis_qk_fail
         << " CL_maxOut=" << st.cl_maxout_fail << " CL_minIn=" << st.cl_minindeg_fail
         << " R0_dp2=" << st.some_r0_dplus2 << "\n";
}

uint64_t canonical_code_6(const Digraph& D) {
    array<int, 6> p = {0, 1, 2, 3, 4, 5};
    uint64_t best = ~0ULL;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 6; ++i) {
            int u = p[i];
            for (int j = 0; j < 6; ++j)
                if ((D.adj[u] >> p[j]) & 1) code |= (1ULL << (i * 6 + j));
        }
        if (code < best) best = code;
    } while (next_permutation(p.begin(), p.end()));
    return best;
}

Digraph random_sc_dp2(int n, bool oriented, mt19937& rng) {
    Digraph D; D.n = n;
    while (true) {
        D.adj.fill(0);
        for (int u = 0; u < n; ++u) {
            int deg = (rng() % 2 == 0) ? 1 : 2;
            int added = 0;
            for (int tries = 0; tries < 20 && added < deg; ++tries) {
                int v = rng() % n;
                if (v == u || ((D.adj[u] >> v) & 1)) continue;
                if (oriented && ((D.adj[v] >> u) & 1)) continue;
                D.adj[u] |= (1u << v);
                added++;
            }
        }
        D.build_radj();
        if (is_sc(D)) return D;
    }
}

int main() {
    // 1. Exhaustive n=5 oriented SC Delta^+<=2
    {
        vector<uint32_t> opts[5];
        for (int u = 0; u < 5; ++u) {
            for (int v = 0; v < 5; ++v) if (v != u) opts[u].push_back(1u << v);
            for (int v = 0; v < 5; ++v) if (v != u)
                for (int w = v + 1; w < 5; ++w) if (w != u) opts[u].push_back((1u << v) | (1u << w));
        }
        T3Stats st5;
        Digraph D; D.n = 5;
        for (uint32_t m0 : {1u << 1, (1u << 1) | (1u << 2)}) {
            D.adj[0] = m0;
            for (uint32_t m1 : opts[1]) {
                if ((m0 & 2) && (m1 & 1)) continue;
                D.adj[1] = m1;
                for (uint32_t m2 : opts[2]) {
                    if (((m0 & 4) && (m2 & 1)) || ((m1 & 4) && (m2 & 2))) continue;
                    D.adj[2] = m2;
                    for (uint32_t m3 : opts[3]) {
                        if (((m0 & 8) && (m3 & 1)) || ((m1 & 8) && (m3 & 2)) || ((m2 & 8) && (m3 & 4))) continue;
                        D.adj[3] = m3;
                        for (uint32_t m4 : opts[4]) {
                            if (((m0 & 16) && (m4 & 1)) || ((m1 & 16) && (m4 & 2)) || ((m2 & 16) && (m4 & 4)) || ((m3 & 16) && (m4 & 8))) continue;
                            D.adj[4] = m4;
                            D.build_radj();
                            if (!is_sc(D)) continue;
                            eval_graph(D, st5);
                        }
                    }
                }
            }
        }
        print_stats("Exh n=5 OriSC Delta+<=2 (labeled sym-brk)", st5);
    }

    // 2. Exhaustive n=6 oriented SC Delta^+<=2 (638 iso classes)
    {
        vector<uint32_t> opts[6];
        for (int u = 0; u < 6; ++u) {
            for (int v = 0; v < 6; ++v) if (v != u) opts[u].push_back(1u << v);
            for (int v = 0; v < 6; ++v) if (v != u)
                for (int w = v + 1; w < 6; ++w) if (w != u) opts[u].push_back((1u << v) | (1u << w));
        }
        unordered_set<uint64_t> seen;
        T3Stats st6;
        Digraph D; D.n = 6;
        for (uint32_t m0 : {1u << 1, (1u << 1) | (1u << 2)}) {
            D.adj[0] = m0;
            for (uint32_t m1 : opts[1]) {
                if ((m0 & 2) && (m1 & 1)) continue;
                D.adj[1] = m1;
                for (uint32_t m2 : opts[2]) {
                    if (((m0 & 4) && (m2 & 1)) || ((m1 & 4) && (m2 & 2))) continue;
                    D.adj[2] = m2;
                    for (uint32_t m3 : opts[3]) {
                        if (((m0 & 8) && (m3 & 1)) || ((m1 & 8) && (m3 & 2)) || ((m2 & 8) && (m3 & 4))) continue;
                        D.adj[3] = m3;
                        for (uint32_t m4 : opts[4]) {
                            if (((m0 & 16) && (m4 & 1)) || ((m1 & 16) && (m4 & 2)) || ((m2 & 16) && (m4 & 4)) || ((m3 & 16) && (m4 & 8))) continue;
                            D.adj[4] = m4;
                            for (uint32_t m5 : opts[5]) {
                                if (((m0 & 32) && (m5 & 1)) || ((m1 & 32) && (m5 & 2)) || ((m2 & 32) && (m5 & 4)) || ((m3 & 32) && (m5 & 8)) || ((m4 & 32) && (m5 & 16))) continue;
                                D.adj[5] = m5;
                                D.build_radj();
                                if (!is_sc(D)) continue;
                                if (seen.insert(canonical_code_6(D)).second) eval_graph(D, st6);
                            }
                        }
                    }
                }
            }
        }
        print_stats("Exh n=6 OriSC Delta+<=2 (iso classes)    ", st6);
    }

    // 3. Random n=7..12 OriSC and GenSC Delta^+<=2
    mt19937 rng(20261205);
    for (bool ori : {true, false}) {
        for (int n = 7; n <= 12; ++n) {
            int N = (n <= 10) ? 500 : (n == 11 ? 250 : 120);
            T3Stats st;
            for (int t = 0; t < N; ++t) eval_graph(random_sc_dp2(n, ori, rng), st);
            print_stats(string(ori ? "Rand OriSC" : "Rand GenSC") + " n=" + to_string(n) + (n < 10 ? " " : ""), st);
        }
    }
    return 0;
}
