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
    bool is_oriented() const {
        for (int i = 0; i < n; i++) if ((out[i] & (1u << i)) || (out[i] & in[i])) return false;
        return true;
    }
    int max_in_deg() const {
        int m = 0; for (int i = 0; i < n; i++) m = max(m, __builtin_popcount(in[i])); return m;
    }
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
    bool is_2acyclic() const {
        uint32_t all = (1u << n) - 1u;
        int half = 1 << (n - 1);
        for (int s = 0; s < half; s++) {
            uint32_t a1 = (s << 1) | 1u, a2 = all ^ a1;
            if (is_acyclic(a1) && is_acyclic(a2)) return true;
        }
        return false;
    }
    void get_all_qks(vector<pair<uint32_t, uint32_t>>& qks, int limit = 100000) const {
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
    int count_2covers(const vector<pair<uint32_t, uint32_t>>& qks, pair<uint32_t,uint32_t>* wit=nullptr) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        int cnt = 0, m = (int)qks.size();
        for (int i = 0; i < m; i++) {
            uint32_t q1 = qks[i].first, c1 = qks[i].second;
            for (int j = i + 1; j < m; j++) {
                if ((q1 & qks[j].first) == 0 && ((c1 | qks[j].second) == all)) {
                    if (cnt == 0 && wit) *wit = {q1, qks[j].first};
                    cnt++;
                }
            }
        }
        return cnt;
    }
};

void print_mask(uint32_t m) {
    cout << "{";
    bool first = true;
    while (m) {
        int v = __builtin_ctz(m); m &= m - 1;
        if (!first) cout << ",";
        cout << v; first = false;
    }
    cout << "}";
}

int main() {
    // 1. Inspect Circ(9, {1, 4, 6})
    {
        Digraph D(9);
        int st[3] = {1, 4, 6};
        for (int i = 0; i < 9; i++) for (int s : st) D.add_arc(i, (i+s)%9);
        vector<pair<uint32_t, uint32_t>> qks;
        D.get_all_qks(qks);
        pair<uint32_t, uint32_t> wit;
        int c2 = D.count_2covers(qks, &wit);
        cout << "Circ(9,{1,4,6}): has_out_kernel=" << D.has_out_kernel((1u<<9)-1)
             << ", 2acyc=" << D.is_2acyclic() << ", #QKs=" << qks.size() << ", #2covers=" << c2 << endl;
        cout << "  All QKs (size):";
        for (auto [q, c] : qks) {
            cout << " "; print_mask(q); cout << "(cov=" << __builtin_popcount(c) << ")";
        }
        cout << endl;
        cout << "  Sample 2-cover: Q1="; print_mask(wit.first); cout << ", Q2="; print_mask(wit.second); cout << endl;
    }

    // 2. Two copies of Circ(9, {1, 4, 6}) linked by 1-switch (n=18, 3-regular, oriented, SC!)
    {
        Digraph D(18);
        int st[3] = {1, 4, 6};
        for (int c = 0; c < 2; c++)
            for (int i = 0; i < 9; i++)
                for (int s : st) D.add_arc(9*c + i, 9*c + (i+s)%9);
        D.del_arc(0, 1); D.del_arc(9, 10);
        D.add_arc(0, 10); D.add_arc(9, 1);
        vector<pair<uint32_t, uint32_t>> qks;
        D.get_all_qks(qks, 50000);
        int c2 = D.count_2covers(qks);
        cout << "\nTwo_Circ9_1switch (n=18, 3-reg, ori=" << D.is_oriented() << ", sc=" << D.is_sc()
             << "): has_out_kernel=" << D.has_out_kernel((1u<<18)-1)
             << ", #QKs=" << qks.size() << ", #2covers=" << c2 << endl;
    }

    // 3. Test: among 3-in-regular oriented SC digraphs (n=8,9,10), how many have NO out-kernel?
    // And for ALL of them, do they have a 2-cover, AND does EVERY such graph have a QK Q1
    // whose partner Q2 is an out-kernel of some subdigraph, or does Q1 = out-kernel exist?
    mt19937 rng(12345);
    cout << "\n=== 3. 3-IN-REGULAR ORIENTED SC DIGRAPHS (n=8..12) ===" << endl;
    for (int n = 8; n <= 12; n++) {
        int tot = 0, no_ok = 0, no_2cov = 0, non2acyc = 0, no_ok_and_non2acyc = 0;
        int min_2cov = 1e9;
        Digraph sample_no_ok;
        bool has_no_ok = false;
        int trials = (n <= 10 ? 20000 : 5000);
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            vector<int> perm(n);
            iota(perm.begin(), perm.end(), 0);
            bool ok_build = true;
            for (int v = 0; v < n; v++) {
                shuffle(perm.begin(), perm.end(), rng);
                int deg = 0;
                for (int u : perm) {
                    if (u == v || D.has_arc(v, u) || D.has_arc(u, v)) continue;
                    D.add_arc(u, v);
                    if (++deg == 3) break;
                }
                if (deg < 3) { ok_build = false; break; }
            }
            if (!ok_build || !D.is_sc()) continue;
            tot++;
            bool has_ok = D.has_out_kernel((1u << n) - 1);
            if (!has_ok) {
                no_ok++;
                if (!has_no_ok) { sample_no_ok = D; has_no_ok = true; }
            }
            bool is2a = (n <= 10) ? D.is_2acyclic() : true;
            if (!is2a) non2acyc++;
            if (!has_ok && !is2a) no_ok_and_non2acyc++;
            // Check 2-cover for all no_ok or non2acyc, plus first 1000
            if (!has_ok || !is2a || tot <= 1000) {
                vector<pair<uint32_t, uint32_t>> qks;
                D.get_all_qks(qks, 20000);
                int c2 = D.count_2covers(qks);
                if (c2 == 0) {
                    no_2cov++;
                    cout << "  [!!! NO 2-COVER at n=" << n << " !!!]" << endl;
                }
                if (c2 < min_2cov) min_2cov = c2;
            }
        }
        cout << "  n=" << n << ": 3-in-reg SC=" << tot << ", no_out_kernel=" << no_ok
             << ", non2acyc=" << non2acyc << ", both=" << no_ok_and_non2acyc
             << ", no_2cover=" << no_2cov << ", min_#2covers=" << min_2cov << endl;
        if (has_no_ok && n == 8) {
            vector<pair<uint32_t, uint32_t>> qks;
            sample_no_ok.get_all_qks(qks);
            pair<uint32_t, uint32_t> wit;
            int c2 = sample_no_ok.count_2covers(qks, &wit);
            cout << "    Sample n=8 no_out_kernel: 2acyc=" << sample_no_ok.is_2acyclic()
                 << ", #QKs=" << qks.size() << ", #2covers=" << c2 << endl;
            cout << "    2-cover witness: Q1="; print_mask(wit.first);
            cout << ", Q2="; print_mask(wit.second); cout << endl;
        }
    }

    // 4. Deep SA specifically on 3-IN-REGULAR oriented SC digraphs (n=8..14), minimizing #2covers!
    cout << "\n=== 4. DEEP SA ON 3-IN-REGULAR ORIENTED SC (n=8..14) ===" << endl;
    for (int n = 8; n <= 14; n++) {
        int best_c2 = 1e9, evals = 0;
        Digraph best_D;
        int restarts = (n <= 11 ? 50 : 25);
        int steps = (n <= 11 ? 600 : 300);
        for (int r = 0; r < restarts; r++) {
            Digraph D(n);
            bool init_ok = false;
            for (int tries = 0; tries < 200; tries++) {
                D = Digraph(n);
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
                if (okb && D.is_sc()) { init_ok = true; break; }
            }
            if (!init_ok) continue;
            auto eval = [&](const Digraph& G) -> int {
                vector<pair<uint32_t, uint32_t>> qks;
                G.get_all_qks(qks, 5000);
                if (qks.size() >= 5000) return 100000;
                return G.count_2covers(qks);
            };
            int cur = eval(D); evals++;
            if (cur < best_c2) { best_c2 = cur; best_D = D; }
            if (cur == 0) break;
            for (int s = 0; s < steps; s++) {
                Digraph cand = D;
                int v = rng() % n;
                // Replace one in-arc of v with another valid in-arc
                vector<int> ins;
                uint32_t m = cand.in[v];
                while (m) { ins.push_back(__builtin_ctz(m)); m &= m - 1; }
                int w = ins[rng() % ins.size()];
                int u = rng() % n;
                if (u == v || cand.has_arc(u, v) || cand.has_arc(v, u)) continue;
                cand.del_arc(w, v);
                cand.add_arc(u, v);
                if (!cand.is_sc()) continue;
                int nc = eval(cand); evals++;
                if (nc < best_c2) { best_c2 = nc; best_D = cand; }
                if (nc == 0) { cur = 0; D = cand; break; }
                double temp = max(0.3, 4.0 * (1.0 - (double)s / steps));
                if (nc <= cur || exp((cur - nc) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = cand; cur = nc;
                }
            }
            if (best_c2 == 0) break;
        }
        cout << "  n=" << n << ": evals=" << evals << ", min_#2covers=" << best_c2;
        if (best_c2 < 100000) {
            cout << ", has_ok=" << best_D.has_out_kernel((1u<<n)-1);
            if (n <= 10) cout << ", 2acyc=" << best_D.is_2acyclic();
        }
        cout << endl;
        if (best_c2 == 0) {
            cout << "  [!!! FOUND 0 2-COVER 3-IN-REG AT n=" << n << " !!!]" << endl;
            for (int i = 0; i < n; i++) {
                cout << "    " << i << " ->";
                for (int j = 0; j < n; j++) if (best_D.has_arc(i, j)) cout << " " << j;
                cout << endl;
            }
        }
    }
    return 0;
}
