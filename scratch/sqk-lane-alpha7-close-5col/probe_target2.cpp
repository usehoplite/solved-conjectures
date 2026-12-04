#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[26];
    uint32_t adj[26];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(adj, 0, sizeof(adj));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        if (!((out[u] >> v) & 1u) && !((out[v] >> u) & 1u)) {
            adj[u] &= ~(1u << v);
            adj[v] &= ~(1u << u);
        }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t N1(uint32_t S) const {
        uint32_t res = S;
        for (uint32_t m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    uint32_t N2(uint32_t S) const {
        uint32_t n1 = N1(S);
        uint32_t res = n1;
        for (uint32_t m = n1; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    void enum_max_qks(uint32_t R_set, uint32_t P, uint32_t X, vector<uint32_t>& qks) const {
        if (P == 0 && X == 0) {
            uint32_t all = (1u << n) - 1;
            if (N2(R_set) == all) qks.push_back(R_set);
            return;
        }
        uint32_t PX = P | X;
        int u = __builtin_ctz(PX);
        uint32_t cand = P & (adj[u] | (1u << u));
        while (cand) {
            int v = __builtin_ctz(cand);
            cand &= ~(1u << v);
            uint32_t non_adj_v = ~adj[v] & ~(1u << v);
            enum_max_qks(R_set | (1u << v), P & non_adj_v, X & non_adj_v, qks);
            P &= ~(1u << v);
            X |= (1u << v);
        }
    }
    bool has_out_kernel(uint32_t W) const {
        function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t uncovered, uint32_t avail) -> bool {
            if (uncovered == 0) return true;
            if (avail == 0) return false;
            int best_cnt = 99;
            uint32_t best_dom = 0;
            for (uint32_t m = uncovered; m; m &= m - 1) {
                int u = __builtin_ctz(m);
                uint32_t dom = 0;
                if ((avail >> u) & 1u) dom |= (1u << u);
                for (uint32_t a = avail; a; a &= a - 1) {
                    int v = __builtin_ctz(a);
                    if ((out[v] >> u) & 1u) dom |= (1u << v);
                }
                int c = __builtin_popcount(dom);
                if (c == 0) return false;
                if (c < best_cnt) { best_cnt = c; best_dom = dom; if (c == 1) break; }
            }
            for (uint32_t d = best_dom; d; d &= d - 1) {
                int v = __builtin_ctz(d);
                uint32_t next_unc = uncovered & ~(out[v] | (1u << v));
                uint32_t next_av = avail & ~adj[v] & ~(1u << v);
                if (dfs(next_unc, next_av)) return true;
            }
            return false;
        };
        return dfs(W, W);
    }
    bool is_out_kp_exact(uint32_t R) const {
        int k = __builtin_popcount(R);
        if (k <= 2) return true;
        int verts[26], cnt = 0;
        for (int i = 0; i < n; i++) if ((R >> i) & 1u) verts[cnt++] = i;
        for (uint32_t sub = 1; sub < (1u << cnt); sub++) {
            if (__builtin_popcount(sub) < 3) continue;
            uint32_t W = 0;
            for (int b = 0; b < cnt; b++) if ((sub >> b) & 1u) W |= (1u << verts[b]);
            if (!has_out_kernel(W)) return false;
        }
        return true;
    }
    bool has_induced_c3(uint32_t R) const {
        int verts[26], cnt = 0;
        for (int i = 0; i < n; i++) if ((R >> i) & 1u) verts[cnt++] = i;
        for (int a = 0; a < cnt; a++) {
            int u = verts[a];
            for (int b = a + 1; b < cnt; b++) {
                int v = verts[b];
                if (has_arc(u, v) && !has_arc(v, u)) {
                    for (int c = b + 1; c < cnt; c++) {
                        int w = verts[c];
                        if (has_arc(v, w) && !has_arc(w, v) && has_arc(w, u) && !has_arc(u, w)) return true;
                    }
                } else if (has_arc(v, u) && !has_arc(u, v)) {
                    for (int c = b + 1; c < cnt; c++) {
                        int w = verts[c];
                        if (has_arc(u, w) && !has_arc(w, u) && has_arc(w, v) && !has_arc(v, w)) return true;
                    }
                }
            }
        }
        return false;
    }
};

struct Eval {
    int max_pair_cov;
    int min_rem_size;
    int num_okp_rem;
    int num_c3free_rem;
    int num_qks;
};

Eval eval_digraph(const Digraph& H, bool exact_kp) {
    vector<uint32_t> qks;
    uint32_t all = (1u << H.n) - 1;
    H.enum_max_qks(0, all, 0, qks);
    Eval e{0, 99, 0, 0, (int)qks.size()};
    vector<uint32_t> n1s(qks.size());
    for (size_t i = 0; i < qks.size(); i++) {
        n1s[i] = H.N1(qks[i]);
        uint32_t rem = all & ~n1s[i];
        int rsz = __builtin_popcount(rem);
        if (rsz < e.min_rem_size) e.min_rem_size = rsz;
        if (!H.has_induced_c3(rem)) e.num_c3free_rem++;
        if (exact_kp && rsz <= 12) {
            if (H.is_out_kp_exact(rem)) e.num_okp_rem++;
        }
    }
    for (size_t i = 0; i < n1s.size(); i++) {
        for (size_t j = i; j < n1s.size(); j++) {
            int cov = __builtin_popcount(n1s[i] | n1s[j]);
            if (cov > e.max_pair_cov) e.max_pair_cov = cov;
        }
    }
    return e;
}

Digraph rand_k_partite(int n, int k, bool complete, bool digons, mt19937& rng) {
    Digraph H(n);
    vector<int> col(n);
    for (int i = 0; i < n; i++) col[i] = i % k;
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            if (col[u] == col[v]) continue;
            if (!complete && (rng() % 100) < 35) continue;
            int r = rng() % (digons ? 3 : 2);
            if (r == 0) H.add_arc(u, v);
            else if (r == 1) H.add_arc(v, u);
            else { H.add_arc(u, v); H.add_arc(v, u); }
        }
    }
    return H;
}

void run_sa(int n, int k, bool complete, bool digons, int runs, int steps, bool exact_kp, mt19937& rng) {
    vector<int> col(n);
    for (int i = 0; i < n; i++) col[i] = i % k;
    int fail_ps = 0, fail_okp = 0, fail_c3 = 0;
    int min_okp = 9999, min_c3 = 9999;
    Digraph witness_okp(n), witness_ps(n);
    bool got_okp_fail = false, got_ps_fail = false;

    for (int r = 0; r < runs; r++) {
        Digraph H = rand_k_partite(n, k, complete, digons, rng);
        Eval cur = eval_digraph(H, exact_kp);
        auto score = [&](const Eval& e) {
            int s = 0;
            if (e.max_pair_cov == n) s += 10000;
            else s += e.max_pair_cov * 100;
            if (exact_kp) s += e.num_okp_rem * 10;
            s += e.num_c3free_rem;
            return s;
        };
        int cur_s = score(cur);
        for (int st = 0; st < steps; st++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || col[u] == col[v]) continue;
            Digraph H2 = H;
            if (complete) {
                if (!digons) {
                    if (H2.has_arc(u, v)) { H2.rem_arc(u, v); H2.add_arc(v, u); }
                    else { H2.rem_arc(v, u); H2.add_arc(u, v); }
                } else {
                    int m = rng() % 3;
                    H2.rem_arc(u, v); H2.rem_arc(v, u);
                    if (m == 0) H2.add_arc(u, v);
                    else if (m == 1) H2.add_arc(v, u);
                    else { H2.add_arc(u, v); H2.add_arc(v, u); }
                }
            } else {
                if (H2.has_arc(u, v)) H2.rem_arc(u, v);
                else {
                    H2.add_arc(u, v);
                    if (!digons) H2.rem_arc(v, u);
                }
            }
            Eval e2 = eval_digraph(H2, exact_kp);
            int s2 = score(e2);
            if (s2 <= cur_s || (rng() % 25 == 0)) {
                H = H2; cur = e2; cur_s = s2;
                if (cur.max_pair_cov < n) { fail_ps++; if (!got_ps_fail) { witness_ps = H; got_ps_fail = true; } }
                if (exact_kp && cur.num_okp_rem == 0) { fail_okp++; if (!got_okp_fail) { witness_okp = H; got_okp_fail = true; } }
                if (cur.num_c3free_rem == 0) fail_c3++;
                if (exact_kp) min_okp = min(min_okp, cur.num_okp_rem);
                min_c3 = min(min_c3, cur.num_c3free_rem);
            }
        }
    }
    cout << "chi=" << k << " n=" << n << " comp=" << complete << " dig=" << digons
         << " | fail_PS=" << fail_ps << " fail_OKP=" << fail_okp << " fail_C3=" << fail_c3
         << " | min_OKP=" << min_okp << " min_C3=" << min_c3 << endl;
    if (got_okp_fail) {
        cout << "  WITNESS OKP FAIL (n=" << witness_okp.n << "): ";
        for (int u = 0; u < witness_okp.n; u++) cout << witness_okp.out[u] << " ";
        cout << endl;
    }
    if (got_ps_fail) {
        cout << "  WITNESS PS FAIL (n=" << witness_ps.n << "): ";
        for (int u = 0; u < witness_ps.n; u++) cout << witness_ps.out[u] << " ";
        cout << endl;
    }
}

int main() {
    mt19937 rng(12345);
    cout << "=== 6-Colorable SA ===" << endl;
    run_sa(12, 6, true, false, 30, 400, true, rng);
    run_sa(14, 6, true, false, 20, 400, true, rng);
    run_sa(15, 6, true, false, 20, 400, false, rng);
    run_sa(18, 6, true, false, 15, 300, false, rng);
    run_sa(12, 6, false, false, 20, 400, true, rng);

    cout << "=== 5-Colorable SA ===" << endl;
    run_sa(12, 5, true, false, 30, 400, true, rng);
    run_sa(15, 5, true, false, 25, 400, true, rng);
    run_sa(18, 5, true, false, 15, 300, false, rng);
    run_sa(20, 5, true, false, 10, 300, false, rng);
    run_sa(15, 5, false, false, 20, 400, true, rng);
    run_sa(15, 5, true, true, 15, 300, true, rng);
    return 0;
}
