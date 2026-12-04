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

uint16_t bipartite_1kernel(const Digraph& D) {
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

vector<uint16_t> thm3_3col_dh(const Digraph& D, const vector<int>& col) {
    if (D.n == 0) return {};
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

int test_4col_thm3_rl(const Digraph& D, const vector<int>& col) {
    auto qks = D.all_qks();
    vector<uint16_t> covs;
    for (uint16_t q : qks) covs.push_back(D.closed_out(q));
    sort(covs.begin(), covs.end());
    covs.erase(unique(covs.begin(), covs.end()), covs.end());

    int good = 0;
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
            for (size_t k = 0; k < covs.size(); k++) if ((covs[k] & req) == req) dom[i].push_back((int)k);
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
        if (bt(bt, 0)) good++;
    }
    return good;
}

bool is_alpha_le2(const Digraph& D) {
    for (int i = 0; i < D.n; i++) {
        uint16_t ni = D.out[i] | D.in[i] | (1u << i);
        uint16_t mi = D.all_mask & ~ni;
        while (mi) {
            int j = __builtin_ctz(mi); mi &= mi - 1;
            if (j <= i) continue;
            uint16_t nj = D.out[j] | D.in[j] | (1u << j);
            if ((D.all_mask & ~(ni | nj)) != 0) return false;
        }
    }
    return true;
}

bool solve_dh(const Digraph& D) {
    auto qks = D.all_qks();
    vector<uint16_t> covs;
    for (uint16_t q : qks) covs.push_back(D.closed_out(q));
    sort(covs.begin(), covs.end(), [](uint16_t a, uint16_t b) {
        int pa = __builtin_popcount(a), pb = __builtin_popcount(b);
        return pa != pb ? pa > pb : a > b;
    });
    vector<uint16_t> mc;
    for (uint16_t m : covs) {
        bool sub = false;
        for (uint16_t mm : mc) if ((m & mm) == m) { sub = true; break; }
        if (!sub) mc.push_back(m);
    }
    int n = D.n, m = (int)mc.size();
    vector<vector<int>> dom(n);
    for (int x = 0; x < n; x++) {
        for (int i = 0; i < m; i++) if ((mc[i] >> x) & 1) dom[x].push_back(i);
        if (dom[x].empty()) return false;
    }
    vector<int> chosen(n, -1);
    auto bt = [&](auto& self, vector<vector<int>>& cur_dom, int cnt) -> bool {
        if (cnt == n) return true;
        int bx = -1, bsz = 1e9;
        for (int x = 0; x < n; x++) if (chosen[x] == -1) {
            if ((int)cur_dom[x].size() < bsz) { bsz = (int)cur_dom[x].size(); bx = x; }
        }
        if (bsz == 0) return false;
        for (int cid : cur_dom[bx]) {
            chosen[bx] = cid;
            vector<vector<int>> nd = cur_dom;
            bool ok = true;
            for (int y = 0; y < n; y++) if (chosen[y] == -1) {
                if ((mc[cid] >> y) & 1) continue;
                auto& dy = nd[y];
                int w = 0;
                for (int j : dy) if ((mc[j] >> bx) & 1) dy[w++] = j;
                dy.resize(w);
                if (w == 0) { ok = false; break; }
            }
            if (ok && self(self, nd, cnt + 1)) return true;
            chosen[bx] = -1;
        }
        return false;
    };
    return bt(bt, dom, 0);
}

int main() {
    mt19937_64 rng(77777);

    // 1. Grötzsch graph (n=11, chi=4) with proper 4-coloring
    vector<pair<int,int>> grotzsch_edges = {
        {0,1},{1,2},{2,3},{3,4},{4,0}, // outer 5-cycle
        {5,1},{5,4},{6,0},{6,2},{7,1},{7,3},{8,2},{8,4},{9,3},{9,0}, // shadows
        {10,5},{10,6},{10,7},{10,8},{10,9} // apex
    };
    vector<int> grotzsch_col = {0,1,0,1,2, 0,1,0,1,2, 3}; // verify valid 4-coloring!
    for (auto [u, v] : grotzsch_edges) assert(grotzsch_col[u] != grotzsch_col[v]);
    int gr_dh = 0, gr_rl = 0, gr_min_good = 4;
    for (int t = 0; t < 200; t++) {
        Digraph D(11);
        for (auto [u, v] : grotzsch_edges) {
            if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
        }
        if (solve_dh(D)) gr_dh++;
        int g = test_4col_thm3_rl(D, grotzsch_col);
        if (g > 0) gr_rl++;
        gr_min_good = min(gr_min_good, g);
    }
    cout << "Grotzsch (200 orientations): DH=" << gr_dh << "/200, 4-col Thm3-RL=" << gr_rl
         << "/200, min_good_colors=" << gr_min_good << "/4\n";

    // 2. 4-colorable WITH DIGONS SA (n=8, 10)
    for (int n : {8, 10}) {
        vector<int> col(n);
        for (int i = 0; i < n; i++) col[i] = i % 4;
        int tested = 0, fail = 0, min_good = 4;
        for (int r = 0; r < 15 && fail == 0; r++) {
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (col[i] != col[j]) {
                        int p = rng() % 100;
                        if (p < 35) D.add_arc(i, j);
                        else if (p < 70) D.add_arc(j, i);
                        else if (p < 85) { D.add_arc(i, j); D.add_arc(j, i); }
                    }
            int cur = test_4col_thm3_rl(D, col);
            tested++; min_good = min(min_good, cur);
            if (cur == 0) { fail++; break; }
            for (int st = 0; st < 100; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                Digraph D2 = D;
                int op = rng() % 4;
                D2.rem_arc(u, v); D2.rem_arc(v, u);
                if (op == 1 || op == 3) D2.add_arc(u, v);
                if (op == 2 || op == 3) D2.add_arc(v, u);
                int ng = test_4col_thm3_rl(D2, col);
                tested++; min_good = min(min_good, ng);
                if (ng == 0) { fail++; break; }
                if (ng <= cur || (rng() % 100) < 15) { D = D2; cur = ng; }
            }
        }
        cout << "4-col WITH DIGONS Thm3-RL SA n=" << n << ": tested=" << tested
             << " fail=" << fail << " min_good=" << min_good << "/4\n";
    }

    // 3. SA to find blocked alpha<=2 digraphs failing 1-out-coveredness (n=7,8,9,10)
    for (int n : {7, 8, 9, 10}) {
        int found_not1 = 0, found_out = 0, dh_ok = 0;
        Digraph sample;
        bool has_sample = false;
        for (int r = 0; r < 60; r++) {
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            // SA to minimize number of QKs covering N+[0]
            auto score_fn = [&](const Digraph& G) -> int {
                auto qks = G.all_qks();
                int cnt1 = 0, inq0 = 0;
                uint16_t req = G.out[0] | 1u;
                for (uint16_t q : qks) {
                    if (q & 1u) inq0++;
                    if ((G.closed_out(q) & req) == req) cnt1++;
                }
                int pen = 0;
                for (int v = 0; v < G.n; v++) if (G.in[v] == 0) pen += 50;
                for (int w = 0; w < G.n; w++)
                    for (int v = 0; v < G.n; v++)
                        if (G.has_arc(w, v) && (G.in[w] & ~G.in[v]) == 0) pen += 20;
                return cnt1 * 10 + inq0 + pen;
            };
            int cur = score_fn(D);
            for (int st = 0; st < 200; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                int op = rng() % 3;
                D2.rem_arc(u, v); D2.rem_arc(v, u);
                if (op == 1) D2.add_arc(u, v);
                else if (op == 2) D2.add_arc(v, u);
                if (!is_alpha_le2(D2)) continue;
                int ns = score_fn(D2);
                if (ns <= cur || (rng() % 100) < 10) { D = D2; cur = ns; }
                if (cur == 0) break;
            }
            // Check if source-free, in-dom-free, and 0 fails 1-out-covered
            bool sf = true, indom = false;
            for (int v = 0; v < n; v++) if (D.in[v] == 0) sf = false;
            for (int w = 0; w < n; w++)
                for (int v = 0; v < n; v++)
                    if (D.has_arc(w, v) && (D.in[w] & ~D.in[v]) == 0) indom = true;
            if (!sf || indom) continue;
            auto qks = D.all_qks();
            uint16_t req = D.out[0] | 1u;
            bool cov1 = false, inq = false;
            for (uint16_t q : qks) {
                if (q & 1u) inq = true;
                if ((D.closed_out(q) & req) == req) cov1 = true;
            }
            if (!cov1) {
                found_not1++;
                if (!inq) found_out++;
                if (solve_dh(D)) dh_ok++;
                if (!has_sample) { sample = D; has_sample = true; }
            }
        }
        cout << "Blocked alpha<=2 SA n=" << n << ": not_1out=" << found_not1
             << " outside_QK=" << found_out << " DH_ok=" << dh_ok << "/" << found_not1 << "\n";
        if (has_sample && n <= 8) {
            cout << "  Sample n=" << n << " (vertex 0 fails 1-out-covered):\n";
            for (int u = 0; u < n; u++) {
                cout << "    " << u << ":";
                for (int v = 0; v < n; v++) if (sample.has_arc(u, v)) cout << " " << v;
                cout << "\n";
            }
        }
    }
    return 0;
}
