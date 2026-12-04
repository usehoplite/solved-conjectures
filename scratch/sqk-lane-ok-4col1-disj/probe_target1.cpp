#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_is(uint64_t mask) const {
        uint64_t m = mask;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            if (out[u] & mask) return false;
        }
        return true;
    }
    uint64_t nplus_closed(uint64_t mask) const {
        uint64_t res = mask, m = mask;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            res |= out[u];
        }
        return res;
    }
    bool is_ok(uint64_t mask) const {
        if (!is_is(mask)) return false;
        uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        return nplus_closed(mask) == full;
    }
    bool is_qk(uint64_t mask) const {
        if (!is_is(mask)) return false;
        uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        uint64_t c1 = nplus_closed(mask);
        uint64_t c2 = nplus_closed(c1);
        return c2 == full;
    }
};

void enum_qks_dfs(const Digraph& D, int idx, uint64_t cur, uint64_t banned, vector<uint64_t>& qks) {
    if (idx == D.n) {
        if (D.is_qk(cur)) qks.push_back(cur);
        return;
    }
    enum_qks_dfs(D, idx + 1, cur, banned, qks);
    if (!(banned & (1ULL << idx))) {
        enum_qks_dfs(D, idx + 1, cur | (1ULL << idx), banned | D.out[idx] | D.in[idx] | (1ULL << idx), qks);
    }
}

struct Stats {
    int num_qks = 0;
    int num_oks = 0;
    int qk_disj_from_K = 0;
    int disj_qk_pairs = 0;
    int disj_pc_pairs = 0;
};

Stats analyze(const Digraph& D, uint64_t K) {
    vector<uint64_t> qks;
    enum_qks_dfs(D, 0, 0, 0, qks);
    Stats s;
    s.num_qks = (int)qks.size();
    uint64_t full = (1ULL << D.n) - 1;
    vector<uint64_t> cov(qks.size());
    for (size_t i = 0; i < qks.size(); i++) {
        cov[i] = D.nplus_closed(qks[i]);
        if (cov[i] == full) s.num_oks++;
        if ((qks[i] & K) == 0) s.qk_disj_from_K++;
    }
    for (size_t i = 0; i < qks.size(); i++) {
        for (size_t j = i + 1; j < qks.size(); j++) {
            if ((qks[i] & qks[j]) == 0) {
                s.disj_qk_pairs++;
                if ((cov[i] | cov[j]) == full) s.disj_pc_pairs++;
            }
        }
    }
    return s;
}

Digraph make_paley7_ext(bool digon, int shift) {
    Digraph D(14);
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++) {
        for (int d : qr) D.add_arc(i, (i + d) % 7);
    }
    for (int i = 0; i < 7; i++) {
        D.add_arc(i, 7 + i);
        if (digon) D.add_arc(7 + i, i);
        else D.add_arc(7 + i, (i + shift) % 7);
    }
    return D;
}

int main() {
    uint64_t K14 = ((1ULL << 7) - 1) << 7;
    cout << "=== 1. P_7 Out-Kernel Constructions (n=14) ===\n";
    {
        auto D = make_paley7_ext(true, 0);
        auto s = analyze(D, K14);
        cout << "P_7^{<->} (digons): sf=" << D.source_free() << " is_ok(K)=" << D.is_ok(K14)
             << " qks=" << s.num_qks << " oks=" << s.num_oks
             << " qk_disj_K=" << s.qk_disj_from_K
             << " disj_qk=" << s.disj_qk_pairs << " disj_pc=" << s.disj_pc_pairs << "\n";
    }
    for (int shift = 1; shift <= 6; shift++) {
        auto D = make_paley7_ext(false, shift);
        auto s = analyze(D, K14);
        cout << "P_7^{ori, shift=" << shift << "}: sf=" << D.source_free() << " is_ok(K)=" << D.is_ok(K14)
             << " qks=" << s.num_qks << " oks=" << s.num_oks
             << " qk_disj_K=" << s.qk_disj_from_K
             << " disj_qk=" << s.disj_qk_pairs << " disj_pc=" << s.disj_pc_pairs << "\n";
    }

    {
        Digraph D(14);
        int qr[3] = {1, 2, 4};
        for (int i = 0; i < 7; i++) for (int d : qr) D.add_arc(i, (i + d) % 7);
        for (int i = 0; i < 7; i++) {
            D.add_arc(i, 7 + i);
            for (int j = 0; j < 7; j++) if (j != i) D.add_arc(7 + i, j);
        }
        auto s = analyze(D, K14);
        cout << "P_7^{all j!=i}: sf=" << D.source_free() << " is_ok(K)=" << D.is_ok(K14)
             << " qks=" << s.num_qks << " oks=" << s.num_oks
             << " qk_disj_K=" << s.qk_disj_from_K
             << " disj_qk=" << s.disj_qk_pairs << " disj_pc=" << s.disj_pc_pairs << "\n";
    }

    cout << "\n=== 2. Small C_3 / T_5 Out-Kernel Constructions ===\n";
    for (int m : {3, 5}) {
        uint64_t Km = ((1ULL << m) - 1) << m;
        for (int digon : {1, 0}) {
            Digraph D(2 * m);
            for (int i = 0; i < m; i++) {
                D.add_arc(i, (i + 1) % m);
                if (m == 5) D.add_arc(i, (i + 2) % m);
            }
            for (int i = 0; i < m; i++) {
                D.add_arc(i, m + i);
                if (digon) D.add_arc(m + i, i);
                else D.add_arc(m + i, (i + 1) % m);
            }
            auto s = analyze(D, Km);
            cout << "T_" << m << (digon ? "^{<->}" : "^{ori,s=1}") << " (n=" << 2*m << "): "
                 << "qks=" << s.num_qks << " qk_disj_K=" << s.qk_disj_from_K
                 << " disj_qk=" << s.disj_qk_pairs << " disj_pc=" << s.disj_pc_pairs << "\n";
        }
    }

    mt19937 rng(42);
    cout << "\n=== 3. Random search for min-n out-kernel CEs (oriented & digons) ===\n";
    for (int digon_mode : {0, 1}) {
        cout << (digon_mode ? "--- DIGONS ALLOWED ---\n" : "--- ORIENTED ---\n");
        for (int n = 4; n <= 14; n++) {
            int found_no_qk_disj_K = 0, min_K_no_disj = 99;
            int found_no_pc = 0, found_no_dqk = 0;
            int trials = (n <= 8) ? 4000 : (n <= 11 ? 1500 : 400);
            for (int t = 0; t < trials; t++) {
                int k = 2 + (rng() % (n - 2));
                int b = n - k;
                if (b < 2) continue;
                Digraph D(n);
                int p_b = 40 + (rng() % 61);
                for (int i = 0; i < b; i++) {
                    for (int j = i + 1; j < b; j++) {
                        if (digon_mode) {
                            if ((int)(rng() % 100) < p_b) D.add_arc(i, j);
                            if ((int)(rng() % 100) < p_b) D.add_arc(j, i);
                        } else {
                            int r = rng() % 100;
                            if (r < p_b) {
                                if (rng() & 1) D.add_arc(i, j);
                                else D.add_arc(j, i);
                            }
                        }
                    }
                }
                for (int i = 0; i < k; i++) {
                    int u = rng() % b;
                    D.add_arc(u, b + i);
                }
                for (int j = 0; j < b; j++) {
                    int tries = 0;
                    while (tries < 20) {
                        int x = rng() % k;
                        if (!digon_mode && (D.out[j] & (1ULL << (b + x)))) { tries++; continue; }
                        D.add_arc(b + x, j);
                        break;
                    }
                    if (!(D.in[j] >> b)) {
                        int x = rng() % k;
                        if (!digon_mode) {
                            D.out[j] &= ~(1ULL << (b + x));
                            D.in[b + x] &= ~(1ULL << j);
                        }
                        D.add_arc(b + x, j);
                    }
                }
                for (int i = 0; i < k; i++) {
                    if (D.in[b + i] == 0) {
                        for (int j = 0; j < b; j++) {
                            if (digon_mode || !(D.out[b + i] & (1ULL << j))) {
                                D.add_arc(j, b + i);
                                break;
                            }
                        }
                    }
                }
                uint64_t Kmask = (((1ULL << k) - 1) << b);
                if (!D.source_free() || !D.is_ok(Kmask)) continue;
                auto s = analyze(D, Kmask);
                if (s.qk_disj_from_K == 0) {
                    found_no_qk_disj_K++;
                    min_K_no_disj = min(min_K_no_disj, k);
                }
                if (s.disj_pc_pairs == 0) found_no_pc++;
                if (s.disj_qk_pairs == 0) found_no_dqk++;
            }
            if (found_no_qk_disj_K || found_no_pc || found_no_dqk) {
                cout << "n=" << n << ": no_qk_disj_K=" << found_no_qk_disj_K
                     << " (min|K|=" << min_K_no_disj << ")"
                     << " no_pc=" << found_no_pc << " no_dqk=" << found_no_dqk << "\n";
            }
        }
    }
    return 0;
}
