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
    uint32_t nplus_closed(uint32_t S) const {
        uint32_t r = S, tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            r |= out[u];
        }
        return r;
    }
    bool is_indep(uint32_t S) const {
        uint32_t tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (out[u] & S) return false;
        }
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
            if (!(forb & (1u << idx))) {
                self(self, idx + 1, cur | (1u << idx), forb | out[idx] | in[idx]);
            }
        };
        dfs(dfs, 0, 0, 0);
        return qks;
    }
    bool has_odd_cycle_in_sub(uint32_t M) const {
        int idx_cnt = 0, disc[20], low[20], comp[20];
        bool onst[20];
        memset(disc, -1, sizeof(disc));
        memset(onst, 0, sizeof(onst));
        vector<int> st;
        int ncomp = 0;
        auto tarjan = [&](auto&& self, int u) -> void {
            disc[u] = low[u] = idx_cnt++;
            st.push_back(u); onst[u] = true;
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
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (disc[u] == -1) tarjan(tarjan, u);
        }
        int col[20];
        memset(col, -1, sizeof(col));
        tmp = M;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (col[u] != -1) continue;
            col[u] = 0;
            queue<int> q; q.push(u);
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
    bool has_kernel_in_sub(uint32_t M) const {
        vector<int> verts;
        uint32_t tmp = M;
        while (tmp) { verts.push_back(__builtin_ctz(tmp)); tmp &= tmp - 1; }
        int m = verts.size();
        bool found = false;
        auto dfs = [&](auto&& self, int i, uint32_t cur, uint32_t forb) -> void {
            if (found) return;
            if (i == m) {
                if ((nplus_closed(cur) & M) == M) found = true;
                return;
            }
            int v = verts[i];
            if (!(forb & (1u << v))) {
                self(self, i + 1, cur | (1u << v), forb | out[v] | in[v]);
            }
            self(self, i + 1, cur, forb);
        };
        dfs(dfs, 0, 0, 0);
        return found;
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
                while (t2) {
                    int u = __builtin_ctz(t2); t2 &= t2 - 1;
                    NK1 |= out[u] | in[u];
                }
                uint32_t U0 = (N1 & ~Q0) & ~NK1;
                vector<int> uverts;
                uint32_t t3 = U0;
                while (t3) { uverts.push_back(__builtin_ctz(t3)); t3 &= t3 - 1; }
                int um = uverts.size();
                auto dfs_w0 = [&](auto&& self2, int j, uint32_t W0, uint32_t fb2) -> void {
                    if (ok) return;
                    if (j == um) {
                        uint32_t Q1 = K1 | W0;
                        uint32_t u1 = nplus_closed(W0) & U0;
                        if ((nplus_closed(u1) & U0) != U0) return;
                        if (is_qk(Q1)) ok = true;
                        return;
                    }
                    int v = uverts[j];
                    if (!(fb2 & (1u << v))) {
                        self2(self2, j + 1, W0 | (1u << v), fb2 | out[v] | in[v]);
                    }
                    self2(self2, j + 1, W0, fb2);
                };
                dfs_w0(dfs_w0, 0, 0, 0);
                return;
            }
            int v = rverts[i];
            if (!(forb & (1u << v))) {
                self(self, i + 1, K1 | (1u << v), forb | out[v] | in[v]);
            }
            self(self, i + 1, K1, forb);
        };
        dfs_k1(dfs_k1, 0, 0, 0);
        return ok;
    }
};

struct Stats {
    long long total = 0;
    long long strong_p = 0;
    long long some_q0_R0_ocf = 0;
    long long some_q0_R0_ocf_and_k1w0 = 0;
    long long some_q0_H_has_kernel = 0;
    long long some_q0_H_ocf = 0;
    long long minR0_q0_has_mate = 0;
    long long minR0_q0_R0_ocf = 0;
    long long minR0_q0_H_kernel = 0;
    long long maxQ0_has_mate = 0;
    long long minQ0_has_mate = 0;
    long long all_q0_checked = 0;
    long long q0_with_R0_odd_cycle = 0;
    long long q0_R0_ocf_but_no_k1w0 = 0;
    long long q0_R0_odd_cycle_but_has_mate = 0;
    long long q0_no_mate_at_all = 0;

    void analyze(const Digraph& D) {
        total++;
        uint32_t full = (1u << D.n) - 1u;
        auto qks = D.all_qks();
        int m = qks.size();
        vector<uint32_t> n1(m);
        for (int i = 0; i < m; i++) n1[i] = D.nplus_closed(qks[i]);

        bool has_sp = false;
        vector<bool> has_mate(m, false);
        for (int i = 0; i < m; i++) {
            for (int j = i + 1; j < m; j++) {
                if ((qks[i] & qks[j]) == 0 && (n1[i] | n1[j]) == full) {
                    has_sp = true;
                    has_mate[i] = true;
                    has_mate[j] = true;
                }
            }
        }
        if (has_sp) strong_p++;

        bool f_ocf = false, f_ocf_k1w0 = false, f_hk = false, f_hocf = false;
        int best_R0_sz = 100, best_maxQ = -1, best_minQ = 100;
        for (int i = 0; i < m; i++) {
            int rsz = __builtin_popcount(full & ~n1[i]);
            int qsz = __builtin_popcount(qks[i]);
            best_R0_sz = min(best_R0_sz, rsz);
            best_maxQ = max(best_maxQ, qsz);
            best_minQ = min(best_minQ, qsz);
        }

        bool f_minR0_mate = false, f_minR0_ocf = false, f_minR0_hk = false;
        bool f_maxQ_mate = false, f_minQ_mate = false;

        for (int i = 0; i < m; i++) {
            all_q0_checked++;
            uint32_t Q0 = qks[i];
            uint32_t R0 = full & ~n1[i];
            uint32_t H = full & ~Q0;
            bool r0_odd = D.has_odd_cycle_in_sub(R0);
            bool h_k = D.has_kernel_in_sub(H);
            bool h_odd = D.has_odd_cycle_in_sub(H);
            if (r0_odd) {
                q0_with_R0_odd_cycle++;
                if (has_mate[i]) q0_R0_odd_cycle_but_has_mate++;
            } else {
                f_ocf = true;
                bool k1w0 = D.has_k1_w0_mate(Q0);
                if (k1w0) f_ocf_k1w0 = true;
                else q0_R0_ocf_but_no_k1w0++;
            }
            if (h_k) f_hk = true;
            if (!h_odd) f_hocf = true;
            if (!has_mate[i]) q0_no_mate_at_all++;

            int rsz = __builtin_popcount(R0);
            int qsz = __builtin_popcount(Q0);
            if (rsz == best_R0_sz) {
                if (has_mate[i]) f_minR0_mate = true;
                if (!r0_odd) f_minR0_ocf = true;
                if (h_k) f_minR0_hk = true;
            }
            if (qsz == best_maxQ && has_mate[i]) f_maxQ_mate = true;
            if (qsz == best_minQ && has_mate[i]) f_minQ_mate = true;
        }
        if (f_ocf) some_q0_R0_ocf++;
        if (f_ocf_k1w0) some_q0_R0_ocf_and_k1w0++;
        if (f_hk) some_q0_H_has_kernel++;
        if (f_hocf) some_q0_H_ocf++;
        if (f_minR0_mate) minR0_q0_has_mate++;
        if (f_minR0_ocf) minR0_q0_R0_ocf++;
        if (f_minR0_hk) minR0_q0_H_kernel++;
        if (f_maxQ_mate) maxQ0_has_mate++;
        if (f_minQ_mate) minQ0_has_mate++;
    }

    void print(const string& label) const {
        cout << "=== " << label << " (total=" << total << ") ===\n";
        cout << "  strong_p:                  " << strong_p << "/" << total << "\n";
        cout << "  some_q0_H_has_kernel:      " << some_q0_H_has_kernel << "/" << total << "\n";
        cout << "  some_q0_H_ocf:             " << some_q0_H_ocf << "/" << total << "\n";
        cout << "  some_q0_R0_ocf:            " << some_q0_R0_ocf << "/" << total << "\n";
        cout << "  some_q0_R0_ocf_and_k1w0:   " << some_q0_R0_ocf_and_k1w0 << "/" << total << "\n";
        cout << "  minR0_q0_has_mate:         " << minR0_q0_has_mate << "/" << total << "\n";
        cout << "  minR0_q0_R0_ocf:           " << minR0_q0_R0_ocf << "/" << total << "\n";
        cout << "  minR0_q0_H_kernel:         " << minR0_q0_H_kernel << "/" << total << "\n";
        cout << "  maxQ0_has_mate:            " << maxQ0_has_mate << "/" << total << "\n";
        cout << "  minQ0_has_mate:            " << minQ0_has_mate << "/" << total << "\n";
        cout << "  [per-Q0] total=" << all_q0_checked
             << " R0_odd=" << q0_with_R0_odd_cycle
             << " R0_odd_w_mate=" << q0_R0_odd_cycle_but_has_mate
             << " R0_ocf_no_k1w0=" << q0_R0_ocf_but_no_k1w0
             << " no_mate_at_all=" << q0_no_mate_at_all << "\n";
    }
};

int main() {
    vector<vector<uint32_t>> pairs_for(6);
    for (int v = 0; v < 6; v++) {
        for (int a = 0; a < 6; a++) if (a != v)
            for (int b = a + 1; b < 6; b++) if (b != v)
                pairs_for[v].push_back((1u << a) | (1u << b));
    }

    Stats st6;
    int first_no_hk = 0, first_no_k1w0 = 0;
    for (int i0 = 0; i0 < 10; i0++)
    for (int i1 = 0; i1 < 10; i1++)
    for (int i2 = 0; i2 < 10; i2++)
    for (int i3 = 0; i3 < 10; i3++)
    for (int i4 = 0; i4 < 10; i4++)
    for (int i5 = 0; i5 < 10; i5++) {
        Digraph D(6);
        uint32_t ins[6] = {
            pairs_for[0][i0], pairs_for[1][i1], pairs_for[2][i2],
            pairs_for[3][i3], pairs_for[4][i4], pairs_for[5][i5]
        };
        for (int v = 0; v < 6; v++) {
            D.in[v] = ins[v];
            uint32_t t = ins[v];
            while (t) {
                int u = __builtin_ctz(t); t &= t - 1;
                D.out[u] |= (1u << v);
            }
        }
        if (!D.is_sc()) continue;
        long long prev_hk = st6.some_q0_H_has_kernel;
        long long prev_k1w0 = st6.some_q0_R0_ocf_and_k1w0;
        st6.analyze(D);
        if (st6.some_q0_H_has_kernel == prev_hk && first_no_hk < 2) {
            first_no_hk++;
            cout << "Witness NO_H_KERNEL (n=6): ";
            for (int v = 0; v < 6; v++) cout << v << ":in=" << D.in[v] << " ";
            cout << "\n";
        }
        if (st6.some_q0_R0_ocf_and_k1w0 == prev_k1w0 && first_no_k1w0 < 2) {
            first_no_k1w0++;
            cout << "Witness NO_R0_OCF_K1W0 (n=6): ";
            for (int v = 0; v < 6; v++) cout << v << ":in=" << D.in[v] << " ";
            cout << "\n";
        }
    }
    st6.print("Exhaustive n=6 2-in-reg SC");

    mt19937 rng(20261205);
    Stats st_rand;
    for (int n = 7; n <= 14; n++) {
        int count_n = (n <= 10) ? 500 : 250;
        for (int t = 0; t < count_n; t++) {
            Digraph D(n);
            bool oriented = (t % 3 == 0);
            bool reg2 = (t % 3 != 2);
            for (int v = 0; v < n; v++) {
                int din = reg2 ? 2 : (1 + (rng() % 2));
                vector<int> cand;
                for (int u = 0; u < n; u++) {
                    if (u == v) continue;
                    if (oriented && (D.out[v] & (1u << u))) continue;
                    cand.push_back(u);
                }
                shuffle(cand.begin(), cand.end(), rng);
                for (int k = 0; k < min(din, (int)cand.size()); k++) {
                    D.add_arc(cand[k], v);
                }
                if (D.in[v] == 0) {
                    int u = (v + 1) % n;
                    D.add_arc(u, v);
                }
            }
            st_rand.analyze(D);
        }
    }
    st_rand.print("Random Delta^- <= 2 SF (n=7..14)");
    return 0;
}
