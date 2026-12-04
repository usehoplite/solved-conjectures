#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint16_t out[16] = {};
    uint16_t in[16] = {};
    uint16_t all_mask = 0;

    Digraph(int n_ = 0) : n(n_), all_mask(n_ ? (uint16_t)((1u << n_) - 1) : 0) {}
    inline void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }

    uint16_t closed_out(uint16_t S) const {
        uint16_t res = S, tmp = S;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[v]; }
        return res;
    }
    uint16_t open_out(uint16_t S) const {
        uint16_t res = 0, tmp = S;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[v]; }
        return res;
    }
    vector<uint16_t> all_qks() const {
        uint16_t npp[16];
        for (int v = 0; v < n; v++) {
            uint16_t s = out[v] | (1u << v), tmp = out[v];
            while (tmp) { int w = __builtin_ctz(tmp); tmp &= tmp - 1; s |= out[w]; }
            npp[v] = s;
        }
        vector<uint16_t> qks;
        auto dfs = [&](auto& self, int idx, uint16_t q, uint16_t forb, uint16_t n2) -> void {
            if (n2 == all_mask) qks.push_back(q);
            for (int v = idx; v < n; v++) {
                if ((forb >> v) & 1) continue;
                self(self, v + 1, q | (1u << v), forb | out[v] | in[v] | (1u << v), n2 | npp[v]);
            }
        };
        dfs(dfs, 0, 0, 0, 0);
        return qks;
    }
    Digraph induced(uint16_t mask, vector<int>& n2o) const {
        n2o.clear();
        for (int v = 0; v < n; v++) if ((mask >> v) & 1) n2o.push_back(v);
        Digraph H((int)n2o.size());
        for (int i = 0; i < H.n; i++)
            for (int j = 0; j < H.n; j++)
                if (has_arc(n2o[i], n2o[j])) H.add_arc(i, j);
        return H;
    }
};

// Richardson out-1-kernel for bipartite digraph (guaranteed to exist!)
uint16_t bipartite_1kernel(const Digraph& D) {
    // Simple backtracking for a 1-kernel (independent set K with N^+[K] = V)
    uint16_t ans = 0;
    auto dfs = [&](auto& self, int idx, uint16_t q, uint16_t forb, uint16_t cov) -> bool {
        if (cov == D.all_mask) { ans = q; return true; }
        for (int v = idx; v < D.n; v++) {
            if ((forb >> v) & 1) continue;
            if (self(self, v + 1, q | (1u << v), forb | D.out[v] | D.in[v] | (1u << v), cov | D.out[v] | (1u << v)))
                return true;
        }
        return false;
    };
    bool ok = dfs(dfs, 0, 0, 0, 0);
    assert(ok);
    return ans;
}

// Theorem 3 constructive DH assignment for 3-colorable digraph D with colors in {0,1,2}
vector<uint16_t> thm3_3col_dh(const Digraph& D, const vector<int>& col) {
    if (D.n == 0) return {};
    // Check for sources first (Source-IS Deletion)
    uint16_t src = 0;
    for (int v = 0; v < D.n; v++) if (D.in[v] == 0) src |= (1u << v);
    if (src) {
        uint16_t A = D.closed_out(src);
        uint16_t R = D.all_mask & ~A;
        vector<int> n2o;
        Digraph DR = D.induced(R, n2o);
        vector<int> colR(DR.n);
        for (int i = 0; i < DR.n; i++) colR[i] = col[n2o[i]];
        auto dr_q = thm3_3col_dh(DR, colR);
        vector<uint16_t> res(D.n, 0);
        uint16_t any_q = src;
        if (DR.n > 0) {
            uint16_t q0 = 0;
            for (int j = 0; j < DR.n; j++) if ((dr_q[0] >> j) & 1) q0 |= (1u << n2o[j]);
            any_q |= q0;
        }
        for (int v = 0; v < D.n; v++) if ((A >> v) & 1) res[v] = any_q;
        for (int i = 0; i < DR.n; i++) {
            uint16_t qi = 0;
            for (int j = 0; j < DR.n; j++) if ((dr_q[i] >> j) & 1) qi |= (1u << n2o[j]);
            res[n2o[i]] = src | qi;
        }
        return res;
    }
    // Source-free 3-colorable: compute K_{01}, K_{12}, K_{20}
    uint16_t K[3] = {};
    for (int c = 0; c < 3; c++) {
        int c2 = (c + 1) % 3;
        uint16_t mask = 0;
        for (int v = 0; v < D.n; v++) if (col[v] == c || col[v] == c2) mask |= (1u << v);
        vector<int> n2o;
        Digraph B = D.induced(mask, n2o);
        uint16_t kb = bipartite_1kernel(B);
        uint16_t k = 0;
        for (int i = 0; i < B.n; i++) if ((kb >> i) & 1) k |= (1u << n2o[i]);
        K[c] = k;
    }
    vector<uint16_t> res(D.n, 0);
    for (int v = 0; v < D.n; v++) res[v] = K[col[v]];
    return res;
}

// Test 4-colorable color-class RL using SPECIFICALLY Theorem 3's DH assignment on D[R]
// Returns number of color classes c in {0,1,2,3} for which flex-A succeeds!
int test_4col_thm3_rl(const Digraph& D, const vector<int>& col) {
    auto qks = D.all_qks();
    vector<uint16_t> covs;
    for (uint16_t q : qks) covs.push_back(D.closed_out(q));
    sort(covs.begin(), covs.end());
    covs.erase(unique(covs.begin(), covs.end()), covs.end());

    int good_colors = 0;
    for (int c = 0; c < 4; c++) {
        uint16_t C = 0;
        for (int v = 0; v < D.n; v++) if (col[v] == c) C |= (1u << v);
        uint16_t A = D.closed_out(C);
        uint16_t R = D.all_mask & ~A;
        vector<int> n2o;
        Digraph DR = D.induced(R, n2o);
        vector<int> colR(DR.n);
        for (int i = 0; i < DR.n; i++) {
            int oc = col[n2o[i]];
            colR[i] = (oc < c ? oc : oc - 1);
        }
        auto dr_q = thm3_3col_dh(DR, colR);

        vector<uint16_t> lift_cov(D.n, 0);
        for (int i = 0; i < DR.n; i++) {
            int r = n2o[i];
            uint16_t qr_old = 0;
            for (int j = 0; j < DR.n; j++) if ((dr_q[i] >> j) & 1) qr_old |= (1u << n2o[j]);
            uint16_t qtilde = qr_old | (C & ~D.open_out(qr_old));
            lift_cov[r] = D.closed_out(qtilde);
        }

        vector<int> a_verts;
        for (int x = 0; x < D.n; x++) if ((A >> x) & 1) a_verts.push_back(x);
        int na = (int)a_verts.size();
        vector<vector<int>> dom(na);
        bool possible = true;
        for (int i = 0; i < na; i++) {
            int x = a_verts[i];
            uint16_t req = (1u << x);
            for (int r = 0; r < D.n; r++) if ((R >> r) & 1) {
                if (!((lift_cov[r] >> x) & 1)) req |= (1u << r);
            }
            for (size_t k = 0; k < covs.size(); k++) {
                if ((covs[k] & req) == req) dom[i].push_back((int)k);
            }
            if (dom[i].empty()) { possible = false; break; }
        }
        if (!possible) continue;
        vector<int> chosen(na, -1);
        auto bt = [&](auto& self, int idx) -> bool {
            if (idx == na) return true;
            for (int cid : dom[idx]) {
                uint16_t mc = covs[cid];
                int x = a_verts[idx];
                bool ok = true;
                for (int j = 0; j < idx; j++) {
                    int y = a_verts[j];
                    if (!((mc >> y) & 1) && !((covs[chosen[j]] >> x) & 1)) { ok = false; break; }
                }
                if (ok) {
                    chosen[idx] = cid;
                    if (self(self, idx + 1)) return true;
                    chosen[idx] = -1;
                }
            }
            return false;
        };
        if (bt(bt, 0)) good_colors++;
    }
    return good_colors;
}

int main() {
    mt19937_64 rng(99999);
    for (int n : {8, 9, 10, 11}) {
        vector<int> col(n);
        for (int i = 0; i < n; i++) col[i] = i % 4;
        int failures = 0, tested = 0, min_good = 4;
        for (int r = 0; r < 15 && failures == 0; r++) {
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (col[i] != col[j]) {
                        int p = rng() % 100;
                        if (p < 42) D.add_arc(i, j);
                        else if (p < 84) D.add_arc(j, i);
                    }
            int cur = test_4col_thm3_rl(D, col);
            tested++;
            min_good = min(min_good, cur);
            if (cur == 0) { failures++; break; }
            for (int st = 0; st < 120; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                Digraph D2 = D;
                int op = rng() % 3;
                D2.rem_arc(u, v); D2.rem_arc(v, u);
                if (op == 1) D2.add_arc(u, v);
                else if (op == 2) D2.add_arc(v, u);
                int ng = test_4col_thm3_rl(D2, col);
                tested++;
                min_good = min(min_good, ng);
                if (ng == 0) {
                    failures++;
                    cout << "FOUND 4-COL THM3-RL FAILURE on n=" << n << "!\n";
                    for (int a = 0; a < n; a++) {
                        cout << a << "(c" << col[a] << "):";
                        for (int b = 0; b < n; b++) if (D2.has_arc(a, b)) cout << " " << b;
                        cout << "\n";
                    }
                    break;
                }
                if (ng <= cur || (rng() % 100) < 15) { D = D2; cur = ng; }
            }
        }
        cout << "4-col Thm3-RL SA n=" << n << ": tested=" << tested
             << " failures=" << failures << " min_good_colors=" << min_good << "/4\n";
    }
    return 0;
}
