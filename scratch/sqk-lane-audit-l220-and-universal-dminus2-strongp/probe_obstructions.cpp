#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    uint32_t nplus_closed(uint32_t S) const {
        uint32_t r = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; r |= out[u]; }
        return r;
    }
    bool is_indep(uint32_t S) const {
        uint32_t tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; if (out[u] & S) return false; }
        return true;
    }
    bool is_qk(uint32_t S) const {
        if (!is_indep(S)) return false;
        uint32_t n1 = nplus_closed(S);
        return nplus_closed(n1) == ((1u << n) - 1u);
    }
    vector<uint32_t> all_qks() const {
        vector<uint32_t> qks;
        uint32_t full = (1u << n) - 1u;
        auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forb) -> void {
            if (idx == n) {
                uint32_t n1 = nplus_closed(cur);
                if (nplus_closed(n1) == full) qks.push_back(cur);
                return;
            }
            self(self, idx + 1, cur, forb);
            if (!(forb & (1u << idx)))
                self(self, idx + 1, cur | (1u << idx), forb | out[idx] | in[idx]);
        };
        dfs(dfs, 0, 0, 0);
        return qks;
    }
    bool has_odd_cycle_in_sub(uint32_t M) const {
        int idx_cnt = 0, disc[20], low[20], comp[20];
        bool onst[20];
        memset(disc, -1, sizeof(disc)); memset(onst, 0, sizeof(onst));
        vector<int> st; int ncomp = 0;
        auto tarjan = [&](auto&& self, int u) -> void {
            disc[u] = low[u] = idx_cnt++; st.push_back(u); onst[u] = true;
            uint32_t adj = out[u] & M;
            while (adj) {
                int v = __builtin_ctz(adj); adj &= adj - 1;
                if (disc[v] == -1) { self(self, v); low[u] = min(low[u], low[v]); }
                else if (onst[v]) low[u] = min(low[u], disc[v]);
            }
            if (low[u] == disc[u]) {
                while (true) {
                    int w = st.back(); st.pop_back(); onst[w] = false; comp[w] = ncomp;
                    if (w == u) break;
                }
                ncomp++;
            }
        };
        uint32_t tmp = M;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; if (disc[u] == -1) tarjan(tarjan, u); }
        int col[20]; memset(col, -1, sizeof(col));
        tmp = M;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (col[u] != -1) continue;
            col[u] = 0; queue<int> q; q.push(u);
            while (!q.empty()) {
                int x = q.front(); q.pop();
                uint32_t adj = out[x] & M;
                while (adj) {
                    int y = __builtin_ctz(adj); adj &= adj - 1;
                    if (comp[y] != comp[x]) continue;
                    if (col[y] == -1) { col[y] = 1 - col[x]; q.push(y); }
                    else if (col[y] == col[x]) return true;
                }
            }
        }
        return false;
    }
    // Check exact failure modes of K1 U W0 for a given Q0 with R0 odd-cycle-free
    void analyze_k1w0_failures(uint32_t Q0, long long& fail_Q0_only, long long& fail_NK1_only, long long& fail_both, bool print_ex) const {
        uint32_t full = (1u << n) - 1u;
        uint32_t N1 = nplus_closed(Q0);
        uint32_t R0 = full & ~N1;
        vector<int> rverts;
        uint32_t tmp = R0;
        while (tmp) { rverts.push_back(__builtin_ctz(tmp)); tmp &= tmp - 1; }
        int rm = rverts.size();
        bool any_ok = false;
        bool seen_q0 = false, seen_nk1 = false;
        uint32_t sample_K1 = 0, sample_W0 = 0, sample_miss = 0;
        auto dfs_k1 = [&](auto&& self, int i, uint32_t K1, uint32_t forb) -> void {
            if (any_ok) return;
            if (i == rm) {
                if ((nplus_closed(K1) & R0) != R0) return;
                uint32_t NK1 = K1, t2 = K1;
                while (t2) { int u = __builtin_ctz(t2); t2 &= t2 - 1; NK1 |= out[u] | in[u]; }
                uint32_t U0 = (N1 & ~Q0) & ~NK1;
                vector<int> uverts;
                uint32_t t3 = U0;
                while (t3) { uverts.push_back(__builtin_ctz(t3)); t3 &= t3 - 1; }
                int um = uverts.size();
                auto dfs_w0 = [&](auto&& self2, int j, uint32_t W0, uint32_t fb2) -> void {
                    if (any_ok) return;
                    if (j == um) {
                        uint32_t u1 = nplus_closed(W0) & U0;
                        if ((nplus_closed(u1) & U0) != U0) return;
                        uint32_t Q1 = K1 | W0;
                        uint32_t n2 = nplus_closed(nplus_closed(Q1));
                        uint32_t miss = full & ~n2;
                        if (miss == 0) { any_ok = true; return; }
                        if (miss & Q0) seen_q0 = true;
                        if (miss & ~Q0) seen_nk1 = true;
                        if (sample_miss == 0) { sample_K1 = K1; sample_W0 = W0; sample_miss = miss; }
                        return;
                    }
                    int v = uverts[j];
                    if (!(fb2 & (1u << v)))
                        self2(self2, j + 1, W0 | (1u << v), fb2 | out[v] | in[v]);
                    self2(self2, j + 1, W0, fb2);
                };
                dfs_w0(dfs_w0, 0, 0, 0);
                return;
            }
            int v = rverts[i];
            if (!(forb & (1u << v)))
                self(self, i + 1, K1 | (1u << v), forb | out[v] | in[v]);
            self(self, i + 1, K1, forb);
        };
        dfs_k1(dfs_k1, 0, 0, 0);
        if (!any_ok && sample_miss != 0) {
            if (seen_q0 && !seen_nk1) fail_Q0_only++;
            else if (!seen_q0 && seen_nk1) fail_NK1_only++;
            else fail_both++;
            if (print_ex) {
                cout << "  K1UW0 FAIL example (n=" << n << "): Q0=" << Q0 << " R0=" << R0
                     << " K1=" << sample_K1 << " W0=" << sample_W0 << " miss=" << sample_miss
                     << " (in Q0: " << (sample_miss & Q0) << ", in N+(Q0): " << (sample_miss & ~Q0) << ")\n";
            }
        }
    }
    bool has_k1_w0_mate(uint32_t Q0) const {
        uint32_t full = (1u << n) - 1u;
        uint32_t N1 = nplus_closed(Q0);
        uint32_t R0 = full & ~N1;
        vector<int> rverts;
        uint32_t tmp = R0;
        while (tmp) { rverts.push_back(__builtin_ctz(tmp)); tmp &= tmp - 1; }
        int rm = rverts.size();
        bool ok = false;
        auto dfs_k1 = [&](auto&& self, int i, uint32_t K1, uint32_t forb) -> void {
            if (ok) return;
            if (i == rm) {
                if ((nplus_closed(K1) & R0) != R0) return;
                uint32_t NK1 = K1, t2 = K1;
                while (t2) { int u = __builtin_ctz(t2); t2 &= t2 - 1; NK1 |= out[u] | in[u]; }
                uint32_t U0 = (N1 & ~Q0) & ~NK1;
                vector<int> uverts;
                uint32_t t3 = U0;
                while (t3) { uverts.push_back(__builtin_ctz(t3)); t3 &= t3 - 1; }
                int um = uverts.size();
                auto dfs_w0 = [&](auto&& self2, int j, uint32_t W0, uint32_t fb2) -> void {
                    if (ok) return;
                    if (j == um) {
                        uint32_t u1 = nplus_closed(W0) & U0;
                        if ((nplus_closed(u1) & U0) != U0) return;
                        if (is_qk(K1 | W0)) ok = true;
                        return;
                    }
                    int v = uverts[j];
                    if (!(fb2 & (1u << v)))
                        self2(self2, j + 1, W0 | (1u << v), fb2 | out[v] | in[v]);
                    self2(self2, j + 1, W0, fb2);
                };
                dfs_w0(dfs_w0, 0, 0, 0);
                return;
            }
            int v = rverts[i];
            if (!(forb & (1u << v)))
                self(self, i + 1, K1 | (1u << v), forb | out[v] | in[v]);
            self(self, i + 1, K1, forb);
        };
        dfs_k1(dfs_k1, 0, 0, 0);
        return ok;
    }
};

int main() {
    mt19937 rng(42);
    long long fq0 = 0, fnk1 = 0, fboth = 0;
    int printed = 0;
    // 1. Inspect failure modes on 500 random n=8 Delta^- <= 2 SF digraphs
    for (int t = 0; t < 500; t++) {
        Digraph D(8);
        for (int v = 0; v < 8; v++) {
            int din = (t % 2 == 0) ? 2 : (1 + rng() % 2);
            vector<int> cand;
            for (int u = 0; u < 8; u++) if (u != v) cand.push_back(u);
            shuffle(cand.begin(), cand.end(), rng);
            for (int k = 0; k < din; k++) D.add_arc(cand[k], v);
        }
        auto qks = D.all_qks();
        uint32_t full = (1u << 8) - 1u;
        for (uint32_t Q0 : qks) {
            uint32_t R0 = full & ~D.nplus_closed(Q0);
            if (!D.has_odd_cycle_in_sub(R0)) {
                long long b_tot = fq0 + fnk1 + fboth;
                D.analyze_k1w0_failures(Q0, fq0, fnk1, fboth, printed < 3);
                if (fq0 + fnk1 + fboth > b_tot && printed < 3) printed++;
            }
        }
    }
    cout << "K1 U W0 failure breakdown (n=8, 500 graphs): Q0_only=" << fq0
         << " NK1_only=" << fnk1 << " both=" << fboth << "\n";

    // 2. SA stress test on n=7..11 trying to minimize number of Strong-P pairs,
    //    and separately trying to break some_q0_R0_ocf_and_k1w0 and minR0_q0_R0_ocf and minQ0_has_mate
    long long sa_total = 0, sa_no_sp = 0, sa_no_k1w0 = 0, sa_no_minR0_ocf = 0, sa_no_minQ_mate = 0;
    for (int n = 7; n <= 10; n++) {
        for (int trial = 0; trial < 30; trial++) {
            Digraph D(n);
            for (int v = 0; v < n; v++) {
                vector<int> cand;
                for (int u = 0; u < n; u++) if (u != v) cand.push_back(u);
                shuffle(cand.begin(), cand.end(), rng);
                D.add_arc(cand[0], v); D.add_arc(cand[1], v);
            }
            auto eval_sp = [&](const Digraph& G) -> int {
                auto qks = G.all_qks();
                int m = qks.size();
                uint32_t full = (1u << G.n) - 1u;
                vector<uint32_t> n1(m);
                for (int i = 0; i < m; i++) n1[i] = G.nplus_closed(qks[i]);
                int cnt = 0;
                for (int i = 0; i < m; i++)
                    for (int j = i + 1; j < m; j++)
                        if ((qks[i] & qks[j]) == 0 && (n1[i] | n1[j]) == full) cnt++;
                return cnt;
            };
            int cur_sp = eval_sp(D);
            for (int step = 0; step < 120; step++) {
                sa_total++;
                Digraph cand = D;
                int v = rng() % n;
                // mutate one in-neighbor of v
                int a = rng() % n, b = rng() % n;
                while (a == v) a = rng() % n;
                while (b == v || b == a) b = rng() % n;
                // rebuild in[v]
                for (int u = 0; u < n; u++) cand.out[u] &= ~(1u << v);
                cand.in[v] = 0;
                cand.add_arc(a, v);
                if (rng() % 5 != 0) cand.add_arc(b, v);
                int nxt_sp = eval_sp(cand);
                if (nxt_sp <= cur_sp || (rng() % 20 == 0)) {
                    D = cand; cur_sp = nxt_sp;
                }
                if (cur_sp == 0) {
                    sa_no_sp++;
                    cout << "FOUND SP=0 COUNTEREXAMPLE n=" << n << "!\n";
                    break;
                }
            }
            // Check final adversarial graph D on all 3 properties
            auto qks = D.all_qks();
            int m = qks.size();
            uint32_t full = (1u << n) - 1u;
            vector<uint32_t> n1(m);
            int minR = 100, minQ = 100;
            for (int i = 0; i < m; i++) {
                n1[i] = D.nplus_closed(qks[i]);
                minR = min(minR, __builtin_popcount(full & ~n1[i]));
                minQ = min(minQ, __builtin_popcount(qks[i]));
            }
            bool has_k1w0 = false, has_minR_ocf = false, has_minQ_mate = false;
            for (int i = 0; i < m; i++) {
                uint32_t R0 = full & ~n1[i];
                bool r_odd = D.has_odd_cycle_in_sub(R0);
                if (!r_odd && D.has_k1_w0_mate(qks[i])) has_k1w0 = true;
                if (__builtin_popcount(R0) == minR && !r_odd) has_minR_ocf = true;
                if (__builtin_popcount(qks[i]) == minQ) {
                    for (int j = 0; j < m; j++)
                        if ((qks[i] & qks[j]) == 0 && (n1[i] | n1[j]) == full) has_minQ_mate = true;
                }
            }
            if (!has_k1w0) sa_no_k1w0++;
            if (!has_minR_ocf) sa_no_minR0_ocf++;
            if (!has_minQ_mate) sa_no_minQ_mate++;
        }
    }
    cout << "SA stress test (120 trajectories, " << sa_total << " mutations): "
         << "no_sp=" << sa_no_sp << " no_k1w0=" << sa_no_k1w0
         << " no_minR0_ocf=" << sa_no_minR0_ocf << " no_minQ_mate=" << sa_no_minQ_mate << "\n";
    return 0;
}
