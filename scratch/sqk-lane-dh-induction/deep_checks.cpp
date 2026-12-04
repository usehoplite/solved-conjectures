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

// Check if ANY DH assignment on D[R] lifts via Qstar={v} to a valid flex-A DH on D!
pair<int, int> check_all_dr_dh_single_vertex_rl(const Digraph& D, int v) {
    uint16_t Qstar = (1u << v);
    uint16_t A = D.closed_out(Qstar);
    uint16_t R = D.all_mask & ~A;
    vector<int> n2o;
    Digraph DR = D.induced(R, n2o);

    auto qks_D = D.all_qks();
    vector<uint16_t> covs_D;
    for (uint16_t q : qks_D) covs_D.push_back(D.closed_out(q));
    sort(covs_D.begin(), covs_D.end());
    covs_D.erase(unique(covs_D.begin(), covs_D.end()), covs_D.end());

    auto qks_R = DR.all_qks();
    vector<uint16_t> covs_R(qks_R.size());
    for (size_t i = 0; i < qks_R.size(); i++) covs_R[i] = DR.closed_out(qks_R[i]);

    int nr = DR.n;
    vector<vector<int>> domR(nr);
    for (int i = 0; i < nr; i++)
        for (size_t j = 0; j < qks_R.size(); j++)
            if ((covs_R[j] >> i) & 1) domR[i].push_back((int)j);

    vector<int> a_verts;
    for (int x = 0; x < D.n; x++) if ((A >> x) & 1) a_verts.push_back(x);
    int na = (int)a_verts.size();

    int total_dr_dh = 0, success_rl = 0;
    vector<int> chosenR(nr, -1);

    auto test_this_dr = [&]() -> bool {
        vector<uint16_t> lift_cov(D.n, 0);
        for (int i = 0; i < nr; i++) {
            int r = n2o[i];
            uint16_t qr_old = 0;
            for (int j = 0; j < nr; j++) if ((qks_R[chosenR[i]] >> j) & 1) qr_old |= (1u << n2o[j]);
            uint16_t qtilde = qr_old | (Qstar & ~D.open_out(qr_old));
            lift_cov[r] = D.closed_out(qtilde);
        }
        vector<vector<int>> domA(na);
        for (int i = 0; i < na; i++) {
            int x = a_verts[i];
            uint16_t req = (1u << x);
            for (int r = 0; r < D.n; r++) if ((R >> r) & 1) {
                if (!((lift_cov[r] >> x) & 1)) req |= (1u << r);
            }
            for (size_t c = 0; c < covs_D.size(); c++)
                if ((covs_D[c] & req) == req) domA[i].push_back((int)c);
            if (domA[i].empty()) return false;
        }
        vector<int> chA(na, -1);
        auto btA = [&](auto& self, int idx) -> bool {
            if (idx == na) return true;
            for (int cid : domA[idx]) {
                uint16_t mc = covs_D[cid];
                int x = a_verts[idx];
                bool ok = true;
                for (int j = 0; j < idx; j++) {
                    int y = a_verts[j];
                    if (!((mc >> y) & 1) && !((covs_D[chA[j]] >> x) & 1)) { ok = false; break; }
                }
                if (ok) { chA[idx] = cid; if (self(self, idx + 1)) return true; chA[idx] = -1; }
            }
            return false;
        };
        return btA(btA, 0);
    };

    auto btR = [&](auto& self, int idx) -> void {
        if (total_dr_dh >= 50000) return;
        if (idx == nr) {
            total_dr_dh++;
            if (test_this_dr()) success_rl++;
            return;
        }
        for (int cid : domR[idx]) {
            bool ok = true;
            for (int j = 0; j < idx; j++) {
                if (!((covs_R[cid] >> j) & 1) && !((covs_R[chosenR[j]] >> idx) & 1)) { ok = false; break; }
            }
            if (ok) {
                chosenR[idx] = cid;
                self(self, idx + 1);
                chosenR[idx] = -1;
                if (success_rl > 0) return;
            }
        }
    };
    btR(btR, 0);
    return {total_dr_dh, success_rl};
}

// Deep DH solver returning {ok, sols_capped}
pair<bool, int> solve_dh_count(const Digraph& D, int cap = 5) {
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
        if (dom[x].empty()) return {false, 0};
    }
    vector<int> chosen(n, -1);
    int sols = 0;
    auto bt = [&](auto& self, vector<vector<int>>& cur_dom, int cnt) -> bool {
        if (cnt == n) { sols++; return sols >= cap; }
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
            if (ok && self(self, nd, cnt + 1)) { chosen[bx] = -1; return true; }
            chosen[bx] = -1;
        }
        return false;
    };
    bt(bt, dom, 0);
    return {sols > 0, sols};
}

int main() {
    // 1. Check ALL DH assignments on D[R] for C_9(1,4) and C_11(1,3,4,5)
    {
        Digraph C9(9);
        for (int u = 0; u < 9; u++) { C9.add_arc(u, (u + 1) % 9); C9.add_arc(u, (u + 4) % 9); }
        auto [tot, ok] = check_all_dr_dh_single_vertex_rl(C9, 0);
        cout << "C_9(1,4) single-vertex RL over ALL D[R] DH assignments: checked=" << tot << " succeeded=" << ok << "\n";
    }
    {
        Digraph C11(11);
        for (int u = 0; u < 11; u++) for (int j : {1, 3, 4, 5}) C11.add_arc(u, (u + j) % 11);
        auto [tot, ok] = check_all_dr_dh_single_vertex_rl(C11, 0);
        cout << "C_11(1,3,4,5) single-vertex RL over ALL D[R] DH assignments: checked=" << tot << " succeeded=" << ok << "\n";
    }

    // 2. Hardcore DH SA on n = 10, 11, 12, 13 (perturbing Paley/circulants and random dense/sparse)
    mt19937_64 rng(31415926);
    for (int n : {10, 11, 12, 13}) {
        int tested = 0, fail = 0, sols1 = 0;
        int restarts = (n <= 11 ? 25 : 10);
        int steps = (n <= 11 ? 250 : 120);
        for (int r = 0; r < restarts && !fail; r++) {
            Digraph D(n);
            if (r % 3 == 0 && n == 11) {
                // Start near Paley_11 or C_11(1,3,4,5)
                for (int u = 0; u < 11; u++) for (int j : {1, 3, 4, 5}) D.add_arc(u, (u + j) % 11);
            } else {
                int dens = 50 + (r % 4) * 12; // 50%, 62%, 74%, 86%
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if ((int)(rng() % 100) < dens) {
                            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
            }
            auto [ok0, s0] = solve_dh_count(D, 10);
            tested++;
            if (!ok0) { fail++; break; }
            int cur = s0;
            for (int st = 0; st < steps; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                int op = rng() % 3;
                D2.rem_arc(u, v); D2.rem_arc(v, u);
                if (op == 1) D2.add_arc(u, v);
                else if (op == 2) D2.add_arc(v, u);
                auto [ok, s] = solve_dh_count(D2, 10);
                tested++;
                if (!ok) {
                    fail++;
                    cout << "!!! FOUND DH COUNTEREXAMPLE ON n=" << n << " !!!\n";
                    for (int a = 0; a < n; a++) {
                        cout << a << ":";
                        for (int b = 0; b < n; b++) if (D2.has_arc(a, b)) cout << " " << b;
                        cout << "\n";
                    }
                    break;
                }
                if (s == 1) sols1++;
                if (s <= cur || (rng() % 100) < 10) { D = D2; cur = s; }
            }
        }
        cout << "Deep DH SA n=" << n << ": tested=" << tested << " fail=" << fail << " sols==1_hits=" << sols1 << "\n";
    }
    return 0;
}
