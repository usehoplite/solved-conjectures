#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in[32];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    inline void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        return vis == all;
    }
    bool is_acyclic(uint32_t mask) const {
        uint32_t rem = mask;
        while (rem) {
            uint32_t sources = 0;
            uint32_t m = rem;
            while (m) {
                int u = __builtin_ctz(m);
                m &= m - 1;
                if ((in[u] & rem) == 0) sources |= (1u << u);
            }
            if (!sources) return false;
            rem &= ~sources;
        }
        return true;
    }
    bool has_out_kernel(uint32_t mask) const {
        function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t cov, uint32_t avail) -> bool {
            uint32_t uncov = mask & ~cov;
            if (!uncov) return true;
            int best_cnt = 100;
            uint32_t best_cands = 0;
            uint32_t m = uncov;
            while (m) {
                int u = __builtin_ctz(m);
                m &= m - 1;
                uint32_t cands = avail & (in[u] | (1u << u));
                int cnt = __builtin_popcount(cands);
                if (cnt == 0) return false;
                if (cnt < best_cnt) {
                    best_cnt = cnt;
                    best_cands = cands;
                    if (cnt == 1) break;
                }
            }
            while (best_cands) {
                int v = __builtin_ctz(best_cands);
                best_cands &= best_cands - 1;
                uint32_t ncov = cov | (1u << v) | (out[v] & mask);
                uint32_t navail = avail & ~((1u << v) | out[v] | in[v]);
                if (dfs(ncov, navail)) return true;
            }
            return false;
        };
        return dfs(0, mask);
    }
    bool is_2acyclic() const {
        uint32_t all = (1u << n) - 1u;
        int half = 1 << (n - 1);
        for (int s = 0; s < half; s++) {
            uint32_t a1 = (s << 1) | 1u;
            uint32_t a2 = all ^ a1;
            if (is_acyclic(a1) && is_acyclic(a2)) return true;
        }
        return false;
    }
    bool is_2okp() const {
        uint32_t all = (1u << n) - 1u;
        int N = 1 << n;
        vector<uint8_t> okp(N, 0);
        okp[0] = 1;
        for (int mask = 1; mask < N; mask++) {
            bool sub_ok = true;
            int m = mask;
            while (m) {
                int b = m & -m;
                if (!okp[mask ^ b]) { sub_ok = false; break; }
                m ^= b;
            }
            if (!sub_ok) continue;
            if (is_acyclic(mask) || has_out_kernel(mask)) okp[mask] = 1;
        }
        int half = 1 << (n - 1);
        for (int s = 0; s < half; s++) {
            uint32_t a1 = (s << 1) | 1u;
            uint32_t a2 = all ^ a1;
            if (okp[a1] && okp[a2]) return true;
        }
        return false;
    }

    // Enumerate ALL QKs (including non-minimal ones!) without duplicates.
    void get_all_qks(vector<pair<uint32_t, uint32_t>>& qks, int limit = 100000) const {
        qks.clear();
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t reach2[32], rev2[32];
        memset(rev2, 0, sizeof(rev2));
        for (int i = 0; i < n; i++) {
            uint32_t r = (1u << i) | out[i];
            uint32_t m = out[i];
            while (m) {
                int u = __builtin_ctz(m);
                m &= m - 1;
                r |= out[u];
            }
            reach2[i] = r;
            uint32_t mm = r;
            while (mm) {
                int v = __builtin_ctz(mm);
                mm &= mm - 1;
                rev2[v] |= (1u << i);
            }
        }
        // Once cov2 == all, enumerate all independent subsets of avail
        function<void(uint32_t, uint32_t, uint32_t)> enum_indep =
            [&](uint32_t Q, uint32_t cov1, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            qks.push_back({Q, cov1});
            while (avail) {
                int v = __builtin_ctz(avail);
                avail &= avail - 1;
                enum_indep(Q | (1u << v), cov1 | (1u << v) | out[v], avail & ~(out[v] | in[v]));
            }
        };
        function<void(uint32_t, uint32_t, uint32_t, uint32_t)> dfs =
            [&](uint32_t Q, uint32_t cov1, uint32_t cov2, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            uint32_t uncov = all & ~cov2;
            if (!uncov) {
                enum_indep(Q, cov1, avail);
                return;
            }
            int best_cnt = 100;
            uint32_t best_cands = 0;
            uint32_t m = uncov;
            while (m) {
                int u = __builtin_ctz(m);
                m &= m - 1;
                uint32_t cands = avail & rev2[u];
                int cnt = __builtin_popcount(cands);
                if (cnt == 0) return;
                if (cnt < best_cnt) {
                    best_cnt = cnt;
                    best_cands = cands;
                    if (cnt == 1) break;
                }
            }
            uint32_t rem_avail = avail;
            while (best_cands) {
                int v = __builtin_ctz(best_cands);
                best_cands &= best_cands - 1;
                uint32_t nQ = Q | (1u << v);
                uint32_t ncov1 = cov1 | (1u << v) | out[v];
                uint32_t ncov2 = cov2 | reach2[v];
                uint32_t navail = rem_avail & ~((1u << v) | out[v] | in[v]);
                dfs(nQ, ncov1, ncov2, navail);
                rem_avail &= ~(1u << v);
            }
        };
        dfs(0, 0, 0, all);
    }

    // Fast exact check for 2-Disjoint-QK N^+-Cover using ALL QKs (or for larger n, find a partner Q2 directly)
    bool has_2cover_from_list(const vector<pair<uint32_t, uint32_t>>& qks, int* out_cnt = nullptr) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        int m = (int)qks.size();
        int cnt = 0;
        for (int i = 0; i < m; i++) {
            uint32_t q1 = qks[i].first, c1 = qks[i].second;
            for (int j = i + 1; j < m; j++) {
                if ((q1 & qks[j].first) == 0 && ((c1 | qks[j].second) == all)) {
                    if (!out_cnt) return true;
                    cnt++;
                }
            }
        }
        if (out_cnt) *out_cnt = cnt;
        return cnt > 0;
    }

    // Direct exact check for existence of a partner Q2 for a given (Q1, cov1):
    // Q2 subset V \ Q1, independent, QK of D, and N^+[Q2] covers (all & ~cov1).
    bool has_partner_for_q1(uint32_t Q1, uint32_t cov1, const uint32_t* reach2, const uint32_t* rev2) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t need1 = all & ~cov1;
        function<bool(uint32_t, uint32_t, uint32_t)> dfs =
            [&](uint32_t c1, uint32_t c2, uint32_t avail) -> bool {
            uint32_t u1 = need1 & ~c1;
            uint32_t u2 = all & ~c2;
            if (!u1 && !u2) return true;
            // Prioritize u1 (tighter: must be covered in 1 step!)
            int best_cnt = 100;
            uint32_t best_cands = 0;
            uint32_t m = u1;
            while (m) {
                int u = __builtin_ctz(m);
                m &= m - 1;
                uint32_t cands = avail & (in[u] | (1u << u));
                int cnt = __builtin_popcount(cands);
                if (cnt == 0) return false;
                if (cnt < best_cnt) {
                    best_cnt = cnt; best_cands = cands;
                    if (cnt == 1) break;
                }
            }
            if (best_cnt > 1) {
                m = u2;
                while (m) {
                    int u = __builtin_ctz(m);
                    m &= m - 1;
                    uint32_t cands = avail & rev2[u];
                    int cnt = __builtin_popcount(cands);
                    if (cnt == 0) return false;
                    if (cnt < best_cnt) {
                        best_cnt = cnt; best_cands = cands;
                        if (cnt == 1) break;
                    }
                }
            }
            uint32_t rem = avail;
            while (best_cands) {
                int v = __builtin_ctz(best_cands);
                best_cands &= best_cands - 1;
                if (dfs(c1 | (1u << v) | out[v], c2 | reach2[v], rem & ~((1u << v) | out[v] | in[v])))
                    return true;
                rem &= ~(1u << v);
            }
            return false;
        };
        return dfs(0, 0, all & ~Q1);
    }
};

Digraph make_circulant(int n, int a, int b, int c) {
    Digraph D(n);
    int steps[3] = {a, b, c};
    for (int i = 0; i < n; i++) {
        for (int s : steps) D.add_arc(i, (i + s) % n);
    }
    return D;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    // 1. Exhaustive check of ALL oriented SC 3-regular circulants Cay(Z_n, {a,b,c}) for n = 7..18
    cout << "=== 1. EXHAUSTIVE 3-REGULAR ORIENTED SC CIRCULANTS n=7..18 (ALL QKs) ===" << endl;
    int circ_total = 0, circ_fail = 0;
    for (int n = 7; n <= 18; n++) {
        int n_tot = 0, n_fail = 0;
        for (int a = 1; a < n; a++) {
            if (2 * a == n) continue;
            for (int b = a + 1; b < n; b++) {
                if (2 * b == n || a + b == n) continue;
                for (int c = b + 1; c < n; c++) {
                    if (2 * c == n || a + c == n || b + c == n) continue;
                    if (__gcd(n, __gcd(a, __gcd(b, c))) != 1) continue;
                    Digraph D = make_circulant(n, a, b, c);
                    n_tot++;
                    vector<pair<uint32_t, uint32_t>> qks;
                    D.get_all_qks(qks, 20000);
                    bool ok = D.has_2cover_from_list(qks);
                    if (!ok) {
                        n_fail++;
                        cout << "  [CIRC NO 2-COVER] n=" << n << " steps={" << a << "," << b << "," << c
                             << "} #allQKs=" << qks.size() << (qks.size() >= 20000 ? "+" : "") << endl;
                    }
                }
            }
        }
        circ_total += n_tot;
        circ_fail += n_fail;
        cout << "  n=" << n << ": tested=" << n_tot << ", no_2cover=" << n_fail << endl;
    }
    cout << "Circulants total=" << circ_total << ", no_2cover=" << circ_fail << endl;

    // 2. Non-2-OKP oriented SC Delta^-<=3 at n=8..10
    cout << "\n=== 2. NON-2-OKP ORIENTED SC Delta^-<=3 (n=8..10, ALL QKs) ===" << endl;
    mt19937 rng(42);
    for (int n = 8; n <= 9; n++) {
        int found_non2acyc = 0, found_non2okp = 0, no_2cover = 0;
        int min_2covers = 1e9;
        Digraph tightest;
        bool has_tight = false;
        int trials = (n == 8 ? 60000 : 40000);
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            vector<int> perm(n);
            iota(perm.begin(), perm.end(), 0);
            for (int v = 0; v < n; v++) {
                shuffle(perm.begin(), perm.end(), rng);
                int target = (t % 2 == 0) ? 3 : (2 + (rng() % 2));
                int deg = 0;
                for (int u : perm) {
                    if (u == v || D.has_arc(v, u) || D.has_arc(u, v)) continue;
                    D.add_arc(u, v);
                    if (++deg >= target) break;
                }
            }
            if (!D.is_sc()) continue;
            if (!D.is_2acyclic()) {
                found_non2acyc++;
                if (!D.is_2okp()) {
                    found_non2okp++;
                    vector<pair<uint32_t, uint32_t>> qks;
                    D.get_all_qks(qks);
                    int cnt = 0;
                    bool ok = D.has_2cover_from_list(qks, &cnt);
                    if (!ok) {
                        no_2cover++;
                        cout << "  [!!! TRUE NO 2-COVER at n=" << n << " !!!]" << endl;
                    }
                    if (cnt < min_2covers) {
                        min_2covers = cnt;
                        tightest = D;
                        has_tight = true;
                    }
                }
            }
        }
        cout << "  n=" << n << ": non2acyc=" << found_non2acyc << ", non2okp=" << found_non2okp
             << ", no_2cover=" << no_2cover << ", min_#2covers=" << min_2covers << endl;
        if (has_tight) {
            vector<pair<uint32_t, uint32_t>> qks;
            tightest.get_all_qks(qks);
            cout << "    Tightest non-2-OKP n=" << n << ": #allQKs=" << qks.size()
                 << ", #2covers=" << min_2covers << endl;
            cout << "    in_degs=[";
            for (int i = 0; i < n; i++) cout << __builtin_popcount(tightest.in[i]) << (i+1<n?",":"");
            cout << "], out_degs=[";
            for (int i = 0; i < n; i++) cout << __builtin_popcount(tightest.out[i]) << (i+1<n?",":"");
            cout << "]" << endl;
            cout << "    Arcs:";
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) if (tightest.has_arc(i, j)) cout << " " << i << "->" << j;
            cout << endl;
        }
    }

    // 3. Adversarial SA minimizing #2-Disjoint-QK N^+-Covers (ALL QKs) on oriented SC Delta^-<=3 (n=8..16)
    cout << "\n=== 3. ADVERSARIAL SA FOR 0 2-DISJOINT-QK N^+-COVERS (ALL QKs, n=8..16) ===" << endl;
    for (int n = 8; n <= 16; n++) {
        int best_covers = 1e9;
        int total_evals = 0;
        int restarts = (n <= 12 ? 40 : (n <= 14 ? 20 : 10));
        int steps = (n <= 12 ? 500 : (n <= 14 ? 300 : 150));
        for (int r = 0; r < restarts; r++) {
            Digraph D(n);
            bool init_ok = false;
            for (int tries = 0; tries < 200; tries++) {
                D = Digraph(n);
                vector<int> perm(n);
                iota(perm.begin(), perm.end(), 0);
                for (int v = 0; v < n; v++) {
                    shuffle(perm.begin(), perm.end(), rng);
                    int target = (r % 2 == 0) ? 3 : (2 + (rng() % 2));
                    int deg = 0;
                    for (int u : perm) {
                        if (u == v || D.has_arc(v, u) || D.has_arc(u, v)) continue;
                        D.add_arc(u, v);
                        if (++deg >= target) break;
                    }
                }
                if (D.is_sc()) { init_ok = true; break; }
            }
            if (!init_ok) continue;

            auto eval = [&](const Digraph& G) -> int {
                vector<pair<uint32_t, uint32_t>> qks;
                G.get_all_qks(qks, 5000);
                if (qks.size() >= 5000) return 100000;
                int cnt = 0;
                G.has_2cover_from_list(qks, &cnt);
                return cnt;
            };
            int cur_cnt = eval(D);
            total_evals++;
            if (cur_cnt < best_covers) best_covers = cur_cnt;
            if (cur_cnt == 0) {
                cout << "  [!!! SA FOUND 0 2-COVER at n=" << n << " !!!]" << endl;
                for (int i = 0; i < n; i++) {
                    cout << "    " << i << " ->";
                    for (int j = 0; j < n; j++) if (D.has_arc(i, j)) cout << " " << j;
                    cout << endl;
                }
                break;
            }
            for (int s = 0; s < steps; s++) {
                Digraph cand = D;
                int op = rng() % 3;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (op == 0) {
                    if (!cand.has_arc(u, v) && !cand.has_arc(v, u) && __builtin_popcount(cand.in[v]) < 3)
                        cand.add_arc(u, v);
                    else continue;
                } else if (op == 1) {
                    if (cand.has_arc(u, v) && __builtin_popcount(cand.in[v]) > 1)
                        cand.del_arc(u, v);
                    else continue;
                } else {
                    if (cand.in[v] == 0 || cand.has_arc(u, v) || cand.has_arc(v, u)) continue;
                    vector<int> ins;
                    uint32_t m = cand.in[v];
                    while (m) { ins.push_back(__builtin_ctz(m)); m &= m - 1; }
                    int w = ins[rng() % ins.size()];
                    cand.del_arc(w, v);
                    cand.add_arc(u, v);
                }
                if (!cand.is_sc()) continue;
                int ncnt = eval(cand);
                total_evals++;
                if (ncnt < best_covers) best_covers = ncnt;
                if (ncnt == 0) {
                    cout << "  [!!! SA FOUND 0 2-COVER at n=" << n << " !!!]" << endl;
                    for (int i = 0; i < n; i++) {
                        cout << "    " << i << " ->";
                        for (int j = 0; j < n; j++) if (cand.has_arc(i, j)) cout << " " << j;
                        cout << endl;
                    }
                    D = cand; cur_cnt = 0; break;
                }
                double temp = max(0.5, 5.0 * (1.0 - (double)s / steps));
                if (ncnt <= cur_cnt || exp((cur_cnt - ncnt) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = cand; cur_cnt = ncnt;
                }
            }
            if (best_covers == 0) break;
        }
        cout << "  n=" << n << ": evals=" << total_evals << ", min_#2covers=" << best_covers << endl;
    }
    return 0;
}
