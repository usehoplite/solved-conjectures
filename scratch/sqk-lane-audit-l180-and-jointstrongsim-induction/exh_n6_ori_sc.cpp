#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>

// Exhaustive enumerator & Strong P(D) certifier for all oriented strongly connected digraphs on n = 6.
// An oriented digraph on 6 vertices has 15 unordered pairs; each pair has 3 states: 0 (no arc), 1 (i->j), 2 (j->i).
// Total labeled oriented graphs: 3^15 = 14,348,907.
// We prune early, check strong connectivity via bitmask reachability, canonicalize under S_6 (720 perms),
// and certify Strong P(D): two disjoint QKs Q1, Q2 with N^+[Q1] U N^+[Q2] = V.

static constexpr int N = 6;
static constexpr int ALL = (1 << N) - 1;

static inline bool is_sc(const uint8_t out[N]) {
    uint8_t vis = 1;
    uint8_t frontier = 1;
    while (frontier) {
        uint8_t nxt = 0;
        for (int u = 0; u < N; ++u) {
            if (frontier & (1u << u)) nxt |= out[u];
        }
        nxt &= ~vis;
        vis |= nxt;
        frontier = nxt;
    }
    if (vis != ALL) return false;

    uint8_t in_mask[N] = {};
    for (int u = 0; u < N; ++u) {
        uint8_t m = out[u];
        while (m) {
            int v = __builtin_ctz(m);
            in_mask[v] |= (1u << u);
            m &= m - 1;
        }
    }
    vis = 1;
    frontier = 1;
    while (frontier) {
        uint8_t nxt = 0;
        for (int u = 0; u < N; ++u) {
            if (frontier & (1u << u)) nxt |= in_mask[u];
        }
        nxt &= ~vis;
        vis |= nxt;
        frontier = nxt;
    }
    return vis == ALL;
}

static inline uint64_t canonical_code(const uint8_t out[N]) {
    uint8_t in_mask[N] = {};
    for (int u = 0; u < N; ++u) {
        uint8_t m = out[u];
        while (m) {
            int v = __builtin_ctz(m);
            in_mask[v] |= (1u << u);
            m &= m - 1;
        }
    }
    int sig[N];
    for (int u = 0; u < N; ++u) {
        sig[u] = (__builtin_popcount(out[u]) << 3) | __builtin_popcount(in_mask[u]);
    }
    int ord[N] = {0, 1, 2, 3, 4, 5};
    std::sort(ord, ord + N, [&](int a, int b) { return sig[a] < sig[b]; });

    uint64_t best = UINT64_MAX;
    int starts[N + 1], nblocks = 0;
    for (int i = 0; i < N; ) {
        starts[nblocks++] = i;
        int j = i + 1;
        while (j < N && sig[ord[j]] == sig[ord[i]]) ++j;
        i = j;
    }
    starts[nblocks] = N;

    auto eval = [&]() {
        int inv[N];
        for (int i = 0; i < N; ++i) inv[ord[i]] = i;
        uint64_t code = 0;
        for (int nu = 0; nu < N; ++nu) {
            uint8_t m = out[ord[nu]];
            uint8_t nm = 0;
            while (m) {
                int ov = __builtin_ctz(m);
                nm |= (1u << inv[ov]);
                m &= m - 1;
            }
            code |= (uint64_t(nm) << (nu * N));
        }
        if (code < best) best = code;
    };

    auto rec = [&](auto&& self, int b) -> void {
        if (b == nblocks) {
            eval();
            return;
        }
        int l = starts[b], r = starts[b + 1];
        std::sort(ord + l, ord + r);
        do {
            self(self, b + 1);
        } while (std::next_permutation(ord + l, ord + r));
    };
    rec(rec, 0);
    return best;
}

static inline bool find_strong_p(const uint8_t out[N], int& q1_out, int& q2_out) {
    int qks[64], nq = 0;
    uint8_t nplus[64];
    for (int mask = 1; mask <= ALL; ++mask) {
        uint8_t reach1 = mask;
        bool indep = true;
        for (int u = 0; u < N; ++u) {
            if (mask & (1 << u)) {
                if (out[u] & mask) {
                    indep = false;
                    break;
                }
                reach1 |= out[u];
            }
        }
        if (!indep) continue;
        uint8_t reach2 = reach1;
        uint8_t step1 = reach1 & ~mask;
        while (step1) {
            int u = __builtin_ctz(step1);
            reach2 |= out[u];
            step1 &= step1 - 1;
        }
        if (reach2 == ALL) {
            qks[nq] = mask;
            nplus[nq] = reach1;
            ++nq;
        }
    }
    for (int i = 0; i < nq; ++i) {
        for (int j = i + 1; j < nq; ++j) {
            if ((qks[i] & qks[j]) == 0 && (nplus[i] | nplus[j]) == ALL) {
                q1_out = qks[i];
                q2_out = qks[j];
                return true;
            }
        }
    }
    return false;
}

int main() {
    std::pair<int, int> pairs[15];
    int pidx = 0;
    for (int i = 0; i < N; ++i)
        for (int j = i + 1; j < N; ++j)
            pairs[pidx++] = {i, j};

    uint64_t labeled_sc = 0;
    std::unordered_set<uint64_t> seen;
    seen.reserve(8192);

    struct Cert {
        uint64_t code;
        int q1, q2;
    };
    std::vector<Cert> certs;
    certs.reserve(5000);
    int non_sp = 0;

    uint8_t out[N] = {};
    uint8_t in_cnt[N] = {};
    uint8_t out_cnt[N] = {};
    int rem_deg[N];
    for (int i = 0; i < N; ++i) rem_deg[i] = N - 1;

    auto dfs = [&](auto&& self, int idx) -> void {
        if (idx == 15) {
            if (!is_sc(out)) return;
            ++labeled_sc;
            uint64_t canon = canonical_code(out);
            if (seen.insert(canon).second) {
                uint8_t cout[N];
                for (int u = 0; u < N; ++u) cout[u] = (canon >> (u * N)) & ALL;
                int q1 = 0, q2 = 0;
                if (find_strong_p(cout, q1, q2)) {
                    certs.push_back({canon, q1, q2});
                } else {
                    ++non_sp;
                    std::cerr << "NON-STRONG-P FOUND: code=" << canon << "\n";
                }
            }
            return;
        }
        int u = pairs[idx].first;
        int v = pairs[idx].second;
        --rem_deg[u];
        --rem_deg[v];

        bool ok0 = true;
        if ((in_cnt[u] == 0) + (out_cnt[u] == 0) > rem_deg[u]) ok0 = false;
        if ((in_cnt[v] == 0) + (out_cnt[v] == 0) > rem_deg[v]) ok0 = false;
        if (ok0) self(self, idx + 1);

        out[u] |= (1u << v);
        ++out_cnt[u];
        ++in_cnt[v];
        if ((in_cnt[u] == 0) <= rem_deg[u] && (out_cnt[v] == 0) <= rem_deg[v]) {
            self(self, idx + 1);
        }
        out[u] &= ~(1u << v);
        --out_cnt[u];
        --in_cnt[v];

        out[v] |= (1u << u);
        ++out_cnt[v];
        ++in_cnt[u];
        if ((out_cnt[u] == 0) <= rem_deg[u] && (in_cnt[v] == 0) <= rem_deg[v]) {
            self(self, idx + 1);
        }
        out[v] &= ~(1u << u);
        --out_cnt[v];
        --in_cnt[u];

        ++rem_deg[u];
        ++rem_deg[v];
    };

    dfs(dfs, 0);

    std::sort(certs.begin(), certs.end(), [](const Cert& a, const Cert& b) {
        return a.code < b.code;
    });

    std::ofstream fout("scratch/sqk-lane-audit-l180-and-jointstrongsim-induction/n6_ori_sc_certs.txt");
    for (const auto& c : certs) {
        fout << c.code << " " << c.q1 << " " << c.q2 << "\n";
    }
    fout.close();

    std::cout << "labeled_sc=" << labeled_sc << "\n";
    std::cout << "non_iso_sc=" << seen.size() << "\n";
    std::cout << "certified_strong_p=" << certs.size() << "\n";
    std::cout << "non_strong_p=" << non_sp << "\n";
    return non_sp == 0 ? 0 : 1;
}
