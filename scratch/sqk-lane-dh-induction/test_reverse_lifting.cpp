#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint16_t out[16] = {};
    uint16_t in[16] = {};
    uint16_t all_mask = 0;

    Digraph(int n_) : n(n_), all_mask((1u << n_) - 1) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }

    vector<uint16_t> all_qks() const {
        uint16_t npp[16];
        for (int v = 0; v < n; v++) {
            uint16_t s = out[v] | (1u << v);
            uint16_t tmp = out[v];
            while (tmp) {
                int w = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                s |= out[w];
            }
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

    uint16_t closed_out(uint16_t S) const {
        uint16_t res = S;
        uint16_t tmp = S;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            res |= out[v];
        }
        return res;
    }

    uint16_t open_out(uint16_t S) const {
        uint16_t res = 0;
        uint16_t tmp = S;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            res |= out[v];
        }
        return res;
    }

    Digraph induced(uint16_t mask, vector<int>& old_to_new, vector<int>& new_to_old) const {
        old_to_new.assign(n, -1);
        new_to_old.clear();
        for (int v = 0; v < n; v++) {
            if ((mask >> v) & 1) {
                old_to_new[v] = (int)new_to_old.size();
                new_to_old.push_back(v);
            }
        }
        Digraph H((int)new_to_old.size());
        for (int i = 0; i < H.n; i++) {
            int u = new_to_old[i];
            for (int j = 0; j < H.n; j++) {
                int v = new_to_old[j];
                if (has_arc(u, v)) H.add_arc(i, j);
            }
        }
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

pair<bool, bool> test_reverse_lift_indset(const Digraph& D, uint16_t Qstar, const vector<uint16_t>& all_q, const vector<uint16_t>& all_cov) {
    uint16_t A = D.closed_out(Qstar);
    uint16_t R = D.all_mask & ~A;
    vector<int> o2n, n2o;
    Digraph DR = D.induced(R, o2n, n2o);
    vector<uint16_t> dr_q;
    if (!solve_dh_qk(DR, dr_q)) return {false, false};

    vector<uint16_t> lift_cov(D.n, 0);
    for (int i = 0; i < DR.n; i++) {
        int r = n2o[i];
        uint16_t qr_old = 0;
        for (int j = 0; j < DR.n; j++) if ((dr_q[i] >> j) & 1) qr_old |= (1u << n2o[j]);
        uint16_t qtilde = qr_old | (Qstar & ~D.open_out(qr_old));
        lift_cov[r] = D.closed_out(qtilde);
    }

    bool is_qk = (find(all_q.begin(), all_q.end(), Qstar) != all_q.end());
    bool naive_ok = is_qk;
    if (naive_ok) {
        for (int x = 0; x < D.n && naive_ok; x++) if ((A >> x) & 1) {
            for (int r = 0; r < D.n; r++) if ((R >> r) & 1) {
                if (!((lift_cov[r] >> x) & 1)) { naive_ok = false; break; }
            }
        }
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
        if (dom[i].empty()) return {naive_ok, false};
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
    bool flex_ok = bt(bt, 0);
    return {naive_ok, flex_ok};
}

int main() {
    mt19937_64 rng(42);
    for (int mode = 0; mode < 2; mode++) {
        int n = 8;
        int N_TRIALS = 200;
        int sv_exists_flex = 0;
        int sv_all_flex = 0;
        int sv_min_indeg_flex = 0;
        int sv_max_outdeg_flex = 0;
        int qk_exists_naive = 0;
        int qk_exists_flex = 0;
        int c1_4col_flex = 0;

        for (int t = 0; t < N_TRIALS; t++) {
            Digraph D(n);
            vector<int> col(n);
            for (int i = 0; i < n; i++) col[i] = i % 4;
            while (true) {
                D = Digraph(n);
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (mode == 1 && col[i] == col[j]) continue;
                        int p = rng() % 100;
                        if (p < 38) D.add_arc(i, j);
                        else if (p < 76) D.add_arc(j, i);
                    }
                }
                bool sf = true;
                for (int i = 0; i < n; i++) if (D.in[i] == 0) sf = false;
                if (sf) break;
            }
            auto all_q = D.all_qks();
            vector<uint16_t> all_cov(all_q.size());
            for (size_t i = 0; i < all_q.size(); i++) all_cov[i] = D.closed_out(all_q[i]);

            bool any_sv = false, all_sv = true;
            int min_in = 1e9, arg_min_in = 0, max_out = -1, arg_max_out = 0;
            for (int v = 0; v < n; v++) {
                int id = __builtin_popcount(D.in[v]);
                int od = __builtin_popcount(D.out[v]);
                if (id < min_in) { min_in = id; arg_min_in = v; }
                if (od > max_out) { max_out = od; arg_max_out = v; }
            }
            for (int v = 0; v < n; v++) {
                auto [na, fl] = test_reverse_lift_indset(D, (1u << v), all_q, all_cov);
                if (fl) any_sv = true; else all_sv = false;
                if (v == arg_min_in && fl) sv_min_indeg_flex++;
                if (v == arg_max_out && fl) sv_max_outdeg_flex++;
            }
            if (any_sv) sv_exists_flex++;
            if (all_sv) sv_all_flex++;

            bool any_qk_naive = false, any_qk_flex = false;
            for (uint16_t q : all_q) {
                auto [na, fl] = test_reverse_lift_indset(D, q, all_q, all_cov);
                if (na) any_qk_naive = true;
                if (fl) any_qk_flex = true;
                if (any_qk_naive && any_qk_flex) break;
            }
            if (any_qk_naive) qk_exists_naive++;
            if (any_qk_flex) qk_exists_flex++;

            if (mode == 1) {
                bool ok4 = false;
                for (int c = 0; c < 4; c++) {
                    uint16_t C = 0;
                    for (int i = 0; i < n; i++) if (col[i] == c) C |= (1u << i);
                    auto [na, fl] = test_reverse_lift_indset(D, C, all_q, all_cov);
                    if (fl) { ok4 = true; break; }
                }
                if (ok4) c1_4col_flex++;
            }
        }
        cout << (mode == 0 ? "=== Oriented sf n=8 ===" : "=== 4-colorable sf n=8 ===") << " (trials=" << N_TRIALS << ")\n";
        cout << "  single-vertex RL flex-A exists:     " << sv_exists_flex << "/" << N_TRIALS << "\n";
        cout << "  single-vertex RL flex-A ALL v:      " << sv_all_flex << "/" << N_TRIALS << "\n";
        cout << "  single-vertex RL flex-A min-indeg:  " << sv_min_indeg_flex << "/" << N_TRIALS << "\n";
        cout << "  single-vertex RL flex-A max-outdeg: " << sv_max_outdeg_flex << "/" << N_TRIALS << "\n";
        cout << "  QK RL naive exists:                 " << qk_exists_naive << "/" << N_TRIALS << "\n";
        cout << "  QK RL flex-A exists:                " << qk_exists_flex << "/" << N_TRIALS << "\n";
        if (mode == 1)
            cout << "  4-col color-class RL flex-A exists: " << c1_4col_flex << "/" << N_TRIALS << "\n";
    }
    return 0;
}
