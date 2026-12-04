#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sc() const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == all;
    }
    bool is_acyclic(uint32_t mask) const {
        uint32_t rem = mask;
        while (rem) {
            uint32_t src = 0, m = rem;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; if ((in[u] & rem) == 0) src |= (1u << u); }
            if (!src) return false;
            rem &= ~src;
        }
        return true;
    }
    bool is_indep(uint32_t mask) const {
        uint32_t m = mask;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; if (out[u] & mask) return false; }
        return true;
    }
    bool has_out_kernel(uint32_t mask) const {
        function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t cov, uint32_t avail) -> bool {
            uint32_t uncov = mask & ~cov;
            if (!uncov) return true;
            int best_cnt = 100; uint32_t best_cands = 0, m = uncov;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                uint32_t cands = avail & (in[u] | (1u << u));
                int cnt = __builtin_popcount(cands);
                if (cnt == 0) return false;
                if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
            }
            while (best_cands) {
                int v = __builtin_ctz(best_cands); best_cands &= best_cands - 1;
                if (dfs(cov | (1u << v) | (out[v] & mask), avail & ~((1u << v) | out[v] | in[v]))) return true;
            }
            return false;
        };
        return dfs(0, mask);
    }
    void get_all_qks(vector<pair<uint32_t, uint32_t>>& qks, int limit = 50000) const {
        qks.clear();
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t reach2[32], rev2[32];
        memset(rev2, 0, sizeof(rev2));
        for (int i = 0; i < n; i++) {
            uint32_t r = (1u << i) | out[i];
            uint32_t m = out[i];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= out[u]; }
            reach2[i] = r;
            uint32_t mm = r;
            while (mm) { int v = __builtin_ctz(mm); mm &= mm - 1; rev2[v] |= (1u << i); }
        }
        function<void(uint32_t, uint32_t, uint32_t)> enum_indep =
            [&](uint32_t Q, uint32_t cov1, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            qks.push_back({Q, cov1});
            while (avail) {
                int v = __builtin_ctz(avail); avail &= avail - 1;
                enum_indep(Q | (1u << v), cov1 | (1u << v) | out[v], avail & ~(out[v] | in[v]));
            }
        };
        function<void(uint32_t, uint32_t, uint32_t, uint32_t)> dfs =
            [&](uint32_t Q, uint32_t cov1, uint32_t cov2, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            uint32_t uncov = all & ~cov2;
            if (!uncov) { enum_indep(Q, cov1, avail); return; }
            int best_cnt = 100; uint32_t best_cands = 0, m = uncov;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                uint32_t cands = avail & rev2[u];
                int cnt = __builtin_popcount(cands);
                if (cnt == 0) return;
                if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
            }
            uint32_t rem_avail = avail;
            while (best_cands) {
                int v = __builtin_ctz(best_cands); best_cands &= best_cands - 1;
                dfs(Q | (1u << v), cov1 | (1u << v) | out[v], cov2 | reach2[v],
                    rem_avail & ~((1u << v) | out[v] | in[v]));
                rem_avail &= ~(1u << v);
            }
        };
        dfs(0, 0, 0, all);
    }
    bool is_2acyclic(uint32_t mask) const {
        if (mask == 0) return true;
        int first = __builtin_ctz(mask);
        uint32_t rest = mask ^ (1u << first);
        for (uint32_t sub = rest; ; sub = (sub - 1) & rest) {
            uint32_t a1 = sub | (1u << first);
            uint32_t a2 = mask ^ a1;
            if (is_acyclic(a1) && is_acyclic(a2)) return true;
            if (sub == 0) break;
        }
        return false;
    }
};

// Test several structural properties on a given oriented SC Delta^-<=3 digraph D:
struct Stats {
    int total = 0;
    int has_qk_acyc_L2 = 0;
    int has_qk_ok_L2 = 0;
    int max_cov_qk_has_partner = 0;
    int has_2cover_from_max_indep_qk = 0;
    int has_v_minus_2acyc = 0;
    int has_indep_I_minus_2acyc_sf = 0;
    int has_out_kernel = 0;
    int has_in_kernel = 0;
};

void analyze(const Digraph& D, Stats& st, bool verbose = false) {
    st.total++;
    uint32_t all = (1u << D.n) - 1u;
    vector<pair<uint32_t, uint32_t>> qks;
    D.get_all_qks(qks, 20000);
    bool qk_acyc_L2 = false, qk_ok_L2 = false;
    int max_cov = -1;
    for (auto [q, c] : qks) {
        int pc = __builtin_popcount(c);
        if (pc > max_cov) max_cov = pc;
        uint32_t L2 = all & ~c;
        if (D.is_acyclic(L2)) qk_acyc_L2 = true;
        if (D.has_out_kernel(L2)) qk_ok_L2 = true;
    }
    if (qk_acyc_L2) st.has_qk_acyc_L2++;
    if (qk_ok_L2) st.has_qk_ok_L2++;

    // Check if EVERY max-coverage QK has a 2-cover partner (or at least ONE does)
    bool some_max_has_partner = false;
    bool all_max_have_partner = true;
    for (int i = 0; i < (int)qks.size(); i++) {
        if (__builtin_popcount(qks[i].second) != max_cov) continue;
        bool has_p = false;
        for (int j = 0; j < (int)qks.size(); j++) {
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == all) {
                has_p = true; break;
            }
        }
        if (has_p) some_max_has_partner = true;
        else all_max_have_partner = false;
    }
    if (all_max_have_partner) st.max_cov_qk_has_partner++;

    // Check if there is a 2-cover where BOTH Q1, Q2 are maximal independent sets
    bool both_max_is = false;
    vector<uint8_t> is_mis(qks.size(), 0);
    for (int i = 0; i < (int)qks.size(); i++) {
        uint32_t q = qks[i].first;
        uint32_t forb = q;
        uint32_t m = q;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; forb |= D.out[u] | D.in[u]; }
        is_mis[i] = (forb == all);
    }
    for (int i = 0; i < (int)qks.size() && !both_max_is; i++) {
        if (!is_mis[i]) continue;
        for (int j = i + 1; j < (int)qks.size(); j++) {
            if (!is_mis[j]) continue;
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == all) {
                both_max_is = true; break;
            }
        }
    }
    if (both_max_is) st.has_2cover_from_max_indep_qk++;
    if (D.has_out_kernel(all)) st.has_out_kernel++;

    // In-kernel check (out-kernel of reversed digraph)
    Digraph rev(D.n);
    for (int i = 0; i < D.n; i++) { rev.out[i] = D.in[i]; rev.in[i] = D.out[i]; }
    if (rev.has_out_kernel(all)) st.has_in_kernel++;

    if (D.n <= 10) {
        bool v2a = false;
        for (int v = 0; v < D.n; v++) {
            if (D.is_2acyclic(all ^ (1u << v))) { v2a = true; break; }
        }
        if (v2a) st.has_v_minus_2acyc++;
    }
    if (verbose) {
        cout << "  max_cov=" << max_cov << "/" << D.n << ", qk_acyc_L2=" << qk_acyc_L2
             << ", qk_ok_L2=" << qk_ok_L2 << ", all_max_partner=" << all_max_have_partner
             << ", some_max_partner=" << some_max_has_partner
             << ", both_mis=" << both_max_is
             << ", out_ker=" << D.has_out_kernel(all) << ", in_ker=" << rev.has_out_kernel(all) << endl;
    }
}

int main() {
    cout << "=== NAMED HARD INSTANCES ===" << endl;
    {
        Digraph D(9); int st[3] = {1, 4, 6};
        for (int i = 0; i < 9; i++) for (int s : st) D.add_arc(i, (i+s)%9);
        Stats s; cout << "Circ(9,{1,4,6}):" << endl; analyze(D, s, true);
    }
    {
        Digraph D(14); int st[3] = {1, 2, 4};
        for (int c = 0; c < 2; c++) for (int i = 0; i < 7; i++) for (int s : st) D.add_arc(7*c+i, 7*c+(i+s)%7);
        D.del_arc(0, 1); D.del_arc(7, 8); D.add_arc(0, 8); D.add_arc(7, 1);
        Stats s; cout << "Two_P7_1switch (n=14):" << endl; analyze(D, s, true);
    }
    {
        Digraph D(18); int st[3] = {1, 4, 6};
        for (int c = 0; c < 2; c++) for (int i = 0; i < 9; i++) for (int s : st) D.add_arc(9*c+i, 9*c+(i+s)%9);
        D.del_arc(0, 1); D.del_arc(9, 10); D.add_arc(0, 10); D.add_arc(9, 1);
        Stats s; cout << "Two_Circ9_1switch (n=18):" << endl; analyze(D, s, true);
    }

    cout << "\n=== RANDOM 3-IN-REGULAR ORIENTED SC (n=8..11) ===" << endl;
    mt19937 rng(999);
    for (int n = 8; n <= 11; n++) {
        Stats st;
        int trials = (n <= 9 ? 5000 : 1500);
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            vector<int> perm(n); iota(perm.begin(), perm.end(), 0);
            bool okb = true;
            for (int v = 0; v < n; v++) {
                shuffle(perm.begin(), perm.end(), rng);
                int deg = 0;
                for (int u : perm) {
                    if (u == v || D.has_arc(v, u) || D.has_arc(u, v)) continue;
                    D.add_arc(u, v);
                    if (++deg == 3) break;
                }
                if (deg < 3) { okb = false; break; }
            }
            if (!okb || !D.is_sc()) continue;
            analyze(D, st);
            if (st.total >= 500) break;
        }
        cout << "n=" << n << " (" << st.total << " graphs): qk_acyc_L2=" << st.has_qk_acyc_L2
             << ", qk_ok_L2=" << st.has_qk_ok_L2
             << ", all_max_partner=" << st.max_cov_qk_has_partner
             << ", both_mis=" << st.has_2cover_from_max_indep_qk
             << ", out_ker=" << st.has_out_kernel
             << ", in_ker=" << st.has_in_kernel;
        if (n <= 10) cout << ", v_minus_2acyc=" << st.has_v_minus_2acyc;
        cout << endl;
    }
    return 0;
}
