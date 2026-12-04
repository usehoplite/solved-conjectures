#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint16_t out[16] = {};
    uint16_t in[16] = {};
    uint16_t all_mask = 0;

    Digraph(int n_ = 0) : n(n_), all_mask(n_ ? (uint16_t)((1u << n_) - 1) : 0) {}
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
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

bool solve_dh_qk(const Digraph& D, vector<uint16_t>& assign_q) {
    if (D.n == 0) { assign_q.clear(); return true; }
    auto qks = D.all_qks();
    vector<uint16_t> covs(qks.size());
    for (size_t i = 0; i < qks.size(); i++) covs[i] = D.closed_out(qks[i]);
    vector<int> idx(qks.size());
    iota(idx.begin(), idx.end(), 0);
    sort(idx.begin(), idx.end(), [&](int a, int b) {
        return __builtin_popcount(covs[a]) > __builtin_popcount(covs[b]);
    });
    vector<uint16_t> mq, mc;
    for (int id : idx) {
        bool sub = false;
        for (uint16_t c : mc) if ((covs[id] & c) == covs[id]) { sub = true; break; }
        if (!sub) { mq.push_back(qks[id]); mc.push_back(covs[id]); }
    }
    int n = D.n, m = (int)mc.size();
    vector<vector<int>> dom(n);
    for (int x = 0; x < n; x++) {
        for (int i = 0; i < m; i++) if ((mc[i] >> x) & 1) dom[x].push_back(i);
        if (dom[x].empty()) return false;
    }
    vector<int> chosen(n, -1);
    auto bt = [&](auto& self, vector<vector<int>>& cur_dom, int cnt) -> bool {
        if (cnt == n) {
            assign_q.resize(n);
            for (int x = 0; x < n; x++) assign_q[x] = mq[chosen[x]];
            return true;
        }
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

bool test_rl_flex(const Digraph& D, uint16_t Qstar, const vector<uint16_t>& all_cov) {
    uint16_t A = D.closed_out(Qstar);
    uint16_t R = D.all_mask & ~A;
    vector<int> n2o;
    Digraph DR = D.induced(R, n2o);
    vector<uint16_t> dr_q;
    if (!solve_dh_qk(DR, dr_q)) return false;

    vector<uint16_t> lift_cov(D.n, 0);
    for (int i = 0; i < DR.n; i++) {
        int r = n2o[i];
        uint16_t qr_old = 0;
        for (int j = 0; j < DR.n; j++) if ((dr_q[i] >> j) & 1) qr_old |= (1u << n2o[j]);
        uint16_t qtilde = qr_old | (Qstar & ~D.open_out(qr_old));
        lift_cov[r] = D.closed_out(qtilde);
    }

    vector<int> a_verts;
    for (int x = 0; x < D.n; x++) if ((A >> x) & 1) a_verts.push_back(x);
    int na = (int)a_verts.size();
    vector<vector<int>> dom(na);
    for (int i = 0; i < na; i++) {
        int x = a_verts[i];
        uint16_t req = (1u << x);
        for (int r = 0; r < D.n; r++) if ((R >> r) & 1) {
            if (!((lift_cov[r] >> x) & 1)) req |= (1u << r);
        }
        for (size_t c = 0; c < all_cov.size(); c++) {
            if ((all_cov[c] & req) == req) dom[i].push_back((int)c);
        }
        if (dom[i].empty()) return false;
    }
    vector<int> chosen(na, -1);
    auto bt = [&](auto& self, int idx) -> bool {
        if (idx == na) return true;
        for (int cid : dom[idx]) {
            uint16_t mc = all_cov[cid];
            int x = a_verts[idx];
            bool ok = true;
            for (int j = 0; j < idx; j++) {
                int y = a_verts[j];
                if (!((mc >> y) & 1) && !((all_cov[chosen[j]] >> x) & 1)) { ok = false; break; }
            }
            if (ok) {
                chosen[idx] = cid;
                if (self(self, idx + 1)) return true;
                chosen[idx] = -1;
            }
        }
        return false;
    };
    return bt(bt, 0);
}

bool is_alpha_le2(const Digraph& D) {
    int n = D.n;
    for (int i = 0; i < n; i++) {
        uint16_t ni = D.out[i] | D.in[i] | (1u << i);
        uint16_t mi = D.all_mask & ~ni;
        while (mi) {
            int j = __builtin_ctz(mi);
            mi &= mi - 1;
            if (j <= i) continue;
            uint16_t nj = D.out[j] | D.in[j] | (1u << j);
            if ((D.all_mask & ~(ni | nj)) != 0) return false;
        }
    }
    return true;
}

int main() {
    mt19937_64 rng(12345);

    // 1. Test 4-colorable color-class RL on K_{2,2,2,2} (500 orientations), K_{3,3,3,3} (100 orientations)
    for (int k : {2, 3}) {
        int n = 4 * k;
        int trials = (k == 2 ? 500 : 80);
        int c_rl_ok = 0, sv_rl_ok = 0, dh_ok = 0;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (i / k != j / k) {
                        if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                    }
            auto qks = D.all_qks();
            vector<uint16_t> covs;
            for (uint16_t q : qks) covs.push_back(D.closed_out(q));
            sort(covs.begin(), covs.end());
            covs.erase(unique(covs.begin(), covs.end()), covs.end());

            vector<uint16_t> dq;
            if (solve_dh_qk(D, dq)) dh_ok++;

            bool okc = false;
            for (int c = 0; c < 4; c++) {
                uint16_t C = 0;
                for (int i = c * k; i < (c + 1) * k; i++) C |= (1u << i);
                if (test_rl_flex(D, C, covs)) { okc = true; break; }
            }
            if (okc) c_rl_ok++;

            bool okv = false;
            for (int v = 0; v < n; v++) {
                if (test_rl_flex(D, (1u << v), covs)) { okv = true; break; }
            }
            if (okv) sv_rl_ok++;
        }
        cout << "K_{" << k << "," << k << "," << k << "," << k << "} (" << trials << " trials): "
             << "DH=" << dh_ok << "/" << trials
             << " color-class RL=" << c_rl_ok << "/" << trials
             << " single-vertex RL=" << sv_rl_ok << "/" << trials << "\n";
    }

    // 2. Test single-vertex RL on 1000 random source-free oriented n=7, 8, 9, and Paley_7, C_7(1,2), C_9(1,4)
    for (int n : {7, 8, 9}) {
        int trials = (n == 9 ? 200 : 500);
        int sv_ok = 0, sv_fail = 0;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            while (true) {
                D = Digraph(n);
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++) {
                        int p = rng() % 100;
                        if (p < 38) D.add_arc(i, j);
                        else if (p < 76) D.add_arc(j, i);
                    }
                bool sf = true;
                for (int i = 0; i < n; i++) if (D.in[i] == 0) sf = false;
                if (sf) break;
            }
            auto qks = D.all_qks();
            vector<uint16_t> covs;
            for (uint16_t q : qks) covs.push_back(D.closed_out(q));
            sort(covs.begin(), covs.end());
            covs.erase(unique(covs.begin(), covs.end()), covs.end());
            bool ok = false;
            for (int v = 0; v < n; v++) if (test_rl_flex(D, (1u << v), covs)) { ok = true; break; }
            if (ok) sv_ok++; else sv_fail++;
        }
        cout << "Random sf oriented n=" << n << ": single-vertex RL exists = " << sv_ok << "/" << trials << " (fail=" << sv_fail << ")\n";
    }

    // 3. Test Paley_7, C_9(1,4), C_11(1,3,4,5) for single-vertex RL!
    auto test_circ = [&](const string& name, int n, vector<int> jumps) {
        Digraph D(n);
        for (int u = 0; u < n; u++) for (int j : jumps) D.add_arc(u, (u + j) % n);
        auto qks = D.all_qks();
        vector<uint16_t> covs;
        for (uint16_t q : qks) covs.push_back(D.closed_out(q));
        sort(covs.begin(), covs.end());
        covs.erase(unique(covs.begin(), covs.end()), covs.end());
        bool okv = test_rl_flex(D, 1u, covs);
        bool okq = false;
        for (uint16_t q : qks) if (test_rl_flex(D, q, covs)) { okq = true; break; }
        cout << name << ": single-vertex RL=" << okv << " QK RL=" << okq << "\n";
    };
    test_circ("Paley_7", 7, {1, 2, 4});
    test_circ("C_7(1,2)", 7, {1, 2});
    test_circ("C_9(1,4)", 9, {1, 4});
    test_circ("C_11(1,3,4,5)", 11, {1, 3, 4, 5});

    // 4. Specifically search for alpha<=2 digraphs with vertices OUTSIDE union(Q(D)) and test DH & single-vertex RL!
    int found_out = 0, out_dh_ok = 0, out_sv_ok = 0;
    for (int t = 0; t < 20000 && found_out < 50; t++) {
        int n = 7 + (t % 4); // n = 7..10
        Digraph D(n);
        // Force vertex 0 to be blocked by 1: 1->0, and no y in N+(0) has y->1
        // Build tournament on {2..n-1}, then connect 0 and 1
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
        // Force 1 -> 0
        D.rem_arc(0, 1); D.add_arc(1, 0);
        // For each y in N+(0), remove arc y -> 1 (either make 1 -> y or nonadjacent)
        for (int y = 2; y < n; y++) {
            if (D.has_arc(0, y) && D.has_arc(y, 1)) {
                D.rem_arc(y, 1);
                if (rng() & 1) D.add_arc(1, y);
            }
        }
        // Remove some random edges while keeping alpha<=2
        for (int k = 0; k < n; k++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || (u == 1 && v == 0) || (u == 0 && v == 1)) continue;
            bool hu = D.has_arc(u, v), hv = D.has_arc(v, u);
            D.rem_arc(u, v); D.rem_arc(v, u);
            if (!is_alpha_le2(D)) {
                if (hu) D.add_arc(u, v);
                if (hv) D.add_arc(v, u);
            }
        }
        if (!is_alpha_le2(D)) continue;
        bool sf = true;
        for (int v = 0; v < n; v++) if (D.in[v] == 0) sf = false;
        if (!sf) continue;
        bool indom = false;
        for (int w = 0; w < n; w++)
            for (int v = 0; v < n; v++)
                if (D.has_arc(w, v) && (D.in[w] & ~D.in[v]) == 0) indom = true;
        if (indom) continue;

        auto qks = D.all_qks();
        uint16_t uq = 0;
        for (uint16_t q : qks) uq |= q;
        if (uq == D.all_mask) continue;

        found_out++;
        vector<uint16_t> dq;
        if (solve_dh_qk(D, dq)) out_dh_ok++;
        vector<uint16_t> covs;
        for (uint16_t q : qks) covs.push_back(D.closed_out(q));
        sort(covs.begin(), covs.end());
        covs.erase(unique(covs.begin(), covs.end()), covs.end());
        bool okv = false;
        for (int v = 0; v < n; v++) if (test_rl_flex(D, (1u << v), covs)) { okv = true; break; }
        if (okv) out_sv_ok++;
    }
    cout << "Blocked alpha<=2 with vertex outside union(Q(D)): found=" << found_out
         << " DH=" << out_dh_ok << "/" << found_out
         << " single-vertex RL=" << out_sv_ok << "/" << found_out << "\n";
    return 0;
}
