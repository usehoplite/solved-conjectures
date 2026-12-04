#include <bits/stdc++.h>
using namespace std;

// Fast bitmask digraph for n <= 32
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
    bool is_oriented() const {
        for (int i = 0; i < n; i++) {
            if (out[i] & (1u << i)) return false;
            if (out[i] & in[i]) return false;
        }
        return true;
    }
    int max_in_deg() const {
        int m = 0;
        for (int i = 0; i < n; i++) m = max(m, __builtin_popcount(in[i]));
        return m;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        // BFS from 0 in out
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != all) return false;
        // BFS from 0 in in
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
    // Check if induced subdigraph on mask has an out-kernel
    bool has_out_kernel_rec(uint32_t rem, uint32_t forbidden) const {
        // rem = vertices not yet covered by N^+[K]
        // Actually simpler: standard branch on uncovered vertex?
        // Wait: K must be independent in mask, and N^+[K] >= mask.
        // We track: cov = N^+[K], avail = vertices in mask with no arc to or from K.
        return false;
    }
    // Exact check if D[mask] has an out-kernel
    bool has_out_kernel(uint32_t mask) const {
        // Branch on vertex in mask \ cov with fewest in-neighbors in avail (including itself if in avail)
        function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t cov, uint32_t avail) -> bool {
            uint32_t uncov = mask & ~cov;
            if (!uncov) return true;
            // Pick u in uncov minimizing candidates in avail cap N^-[u]
            int best_u = -1, best_cnt = 100;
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
                    best_u = u;
                    best_cands = cands;
                    if (cnt == 1) break;
                }
            }
            while (best_cands) {
                int v = __builtin_ctz(best_cands);
                best_cands &= best_cands - 1;
                uint32_t ncov = cov | (1u << v) | (out[v] & mask);
                uint32_t navail = avail & ~( (1u << v) | out[v] | in[v] );
                if (dfs(ncov, navail)) return true;
            }
            return false;
        };
        return dfs(0, mask);
    }
    // Check if D[mask] is OKP (for small mask, say <= 12)
    // Actually for oriented digraphs, every induced odd cycle without chords fails OKP,
    // and in general we check all subsets of mask? For n<=12, 2^n <= 4096, very fast!
    bool is_okp(uint32_t mask) const {
        if (is_acyclic(mask)) return true;
        // Check all non-empty subsets of mask
        for (uint32_t sub = mask; sub; sub = (sub - 1) & mask) {
            if (!has_out_kernel(sub)) return false;
        }
        return true;
    }
    // Check if D is 2-acyclic (dichiromatic number <= 2)
    bool is_2acyclic() const {
        uint32_t all = (1u << n) - 1u;
        // Fix vertex 0 in A1 to cut symmetry by 2
        int half = 1 << (n - 1);
        for (int s = 0; s < half; s++) {
            uint32_t a1 = (s << 1) | 1u;
            uint32_t a2 = all ^ a1;
            if (is_acyclic(a1) && is_acyclic(a2)) return true;
        }
        return false;
    }
    // Check if D is 2-OKP (for n <= 12)
    bool is_2okp() const {
        uint32_t all = (1u << n) - 1u;
        // Precompute is_okp for all subsets? Better: only check subsets of size <= n
        // Actually for n <= 12, precomputing okp[sub] takes < 1ms!
        int N = 1 << n;
        vector<uint8_t> okp(N, 0);
        okp[0] = 1;
        for (int mask = 1; mask < N; mask++) {
            // If any proper subset of size |mask|-1 is not okp, then mask is not okp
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
    // Enumerate all QKs (as pairs (Q_mask, Nplus_closed_mask))
    // Fast branch-and-bound for n <= 24
    void get_qks(vector<pair<uint32_t, uint32_t>>& qks, int limit = 200000) const {
        qks.clear();
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t reach2[32];
        for (int i = 0; i < n; i++) {
            uint32_t r = (1u << i) | out[i];
            uint32_t m = out[i];
            while (m) {
                int u = __builtin_ctz(m);
                m &= m - 1;
                r |= out[u];
            }
            reach2[i] = r;
        }
        // Reverse reach2: who can reach v in <= 2 steps
        uint32_t rev2[32];
        for (int i = 0; i < n; i++) rev2[i] = 0;
        for (int i = 0; i < n; i++) {
            uint32_t m = reach2[i];
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                rev2[v] |= (1u << i);
            }
        }
        function<void(uint32_t, uint32_t, uint32_t, uint32_t)> dfs =
            [&](uint32_t Q, uint32_t cov1, uint32_t cov2, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            uint32_t uncov = all & ~cov2;
            if (!uncov) {
                qks.push_back({Q, cov1});
                return;
            }
            // Pick u in uncov with fewest candidates in avail & rev2[u]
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
            // Branch: try each candidate v in best_cands, and exclude previously tried candidates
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
    // Check if D has a 2-Disjoint-QK N^+-Cover; return (has_cover, min_uncovered, num_covers)
    tuple<bool, int, int> check_2cover(const vector<pair<uint32_t, uint32_t>>& qks) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        int min_uncov = n;
        int covers = 0;
        int m = (int)qks.size();
        for (int i = 0; i < m; i++) {
            uint32_t q1 = qks[i].first, c1 = qks[i].second;
            for (int j = i + 1; j < m; j++) {
                if (q1 & qks[j].first) continue;
                uint32_t uncov = all & ~(c1 | qks[j].second);
                int uc = __builtin_popcount(uncov);
                if (uc < min_uncov) min_uncov = uc;
                if (uc == 0) covers++;
            }
        }
        return {covers > 0, min_uncov, covers};
    }
    // Fast check if D has ANY 2-Disjoint-QK N^+-Cover (early exit)
    bool has_2cover_fast(const vector<pair<uint32_t, uint32_t>>& qks) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        int m = (int)qks.size();
        for (int i = 0; i < m; i++) {
            uint32_t q1 = qks[i].first, c1 = qks[i].second;
            for (int j = i + 1; j < m; j++) {
                if ((q1 & qks[j].first) == 0 && ((c1 | qks[j].second) == all)) return true;
            }
        }
        return false;
    }
};

Digraph make_circulant(int n, int a, int b, int c) {
    Digraph D(n);
    int steps[3] = {a, b, c};
    for (int i = 0; i < n; i++) {
        for (int s : steps) {
            D.add_arc(i, (i + s) % n);
        }
    }
    return D;
}

bool is_P7(const Digraph& D) {
    if (D.n != 7) return false;
    int arcs = 0;
    for (int i = 0; i < 7; i++) {
        if (__builtin_popcount(D.in[i]) != 3 || __builtin_popcount(D.out[i]) != 3) return false;
        arcs += __builtin_popcount(D.out[i]);
    }
    if (arcs != 21) return false;
    // Check if every vertex is a king and no 2-cover
    vector<pair<uint32_t, uint32_t>> qks;
    D.get_qks(qks);
    return qks.size() == 7; // Unique tournament on 7 vertices where all QKs are singletons is P_7!
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    // 1. Exhaustive check of ALL oriented SC 3-regular circulants Cay(Z_n, {a,b,c}) for n = 7..22
    cout << "=== 1. EXHAUSTIVE 3-REGULAR ORIENTED SC CIRCULANTS n=7..22 ===" << endl;
    int circ_total = 0, circ_fail = 0, circ_non2acyc = 0;
    for (int n = 7; n <= 22; n++) {
        int n_tot = 0, n_fail = 0, n_non2 = 0;
        for (int a = 1; a < n; a++) {
            if (2 * a == n) continue;
            for (int b = a + 1; b < n; b++) {
                if (2 * b == n || a + b == n) continue;
                for (int c = b + 1; c < n; c++) {
                    if (2 * c == n || a + c == n || b + c == n) continue;
                    // gcd(n, a, b, c) == 1 for SC
                    if (__gcd(n, __gcd(a, __gcd(b, c))) != 1) continue;
                    Digraph D = make_circulant(n, a, b, c);
                    n_tot++;
                    vector<pair<uint32_t, uint32_t>> qks;
                    D.get_qks(qks, 50000);
                    bool ok = D.has_2cover_fast(qks);
                    if (!ok) {
                        n_fail++;
                        cout << "  [CIRC NO 2-COVER] n=" << n << " steps={" << a << "," << b << "," << c
                             << "} #QKs=" << qks.size() << (qks.size() >= 50000 ? "+" : "") << endl;
                    }
                    if (n <= 13 && !D.is_2acyclic()) {
                        n_non2++;
                    }
                }
            }
        }
        circ_total += n_tot;
        circ_fail += n_fail;
        circ_non2acyc += n_non2;
        if (n <= 13 || n_fail > 0 || n == 22) {
            cout << "  n=" << n << ": tested=" << n_tot << ", no_2cover=" << n_fail;
            if (n <= 13) cout << ", non_2acyclic=" << n_non2;
            cout << endl;
        }
    }
    cout << "Circulants total=" << circ_total << ", no_2cover=" << circ_fail << endl;

    // 2. Search for non-2-OKP and non-2-acyclic oriented SC Delta^-<=3 digraphs at n=7..11
    cout << "\n=== 2. SEARCH FOR NON-2-OKP ORIENTED SC Delta^-<=3 (n=8..11) ===" << endl;
    mt19937 rng(42);
    for (int n = 8; n <= 10; n++) {
        int found_non2acyc = 0, found_non2okp = 0, no_2cover = 0;
        int found_non2okp_not_2acyc_plus1 = 0;
        int found_non2okp_has_din2 = 0;
        Digraph sample_non2okp;
        bool has_sample = false;
        int trials = (n == 8 ? 50000 : (n == 9 ? 30000 : 10000));
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            // Generate random oriented Delta^-<=3, biased towards high in-degree (2 or 3)
            vector<int> perm(n);
            iota(perm.begin(), perm.end(), 0);
            for (int v = 0; v < n; v++) {
                shuffle(perm.begin(), perm.end(), rng);
                int target = (t % 3 == 0) ? 3 : (2 + (rng() % 2));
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
                bool okp2 = (n <= 10) ? D.is_2okp() : true;
                if (!okp2) {
                    found_non2okp++;
                    bool has_din2 = false;
                    for (int i = 0; i < n; i++) if (__builtin_popcount(D.in[i]) <= 2) has_din2 = true;
                    if (has_din2) found_non2okp_has_din2++;
                    // Check if exists vertex v such that D - v is 2-acyclic
                    bool plus1 = false;
                    uint32_t all = (1u << n) - 1u;
                    for (int v = 0; v < n && !plus1; v++) {
                        uint32_t rem = all ^ (1u << v);
                        // test 2-acyclic on rem
                        int first = (v == 0 ? 1 : 0);
                        uint32_t rest = rem ^ (1u << first);
                        for (uint32_t sub = rest; ; sub = (sub - 1) & rest) {
                            uint32_t a1 = sub | (1u << first);
                            uint32_t a2 = rem ^ a1;
                            if (D.is_acyclic(a1) && D.is_acyclic(a2)) { plus1 = true; break; }
                            if (sub == 0) break;
                        }
                    }
                    if (!plus1) found_non2okp_not_2acyc_plus1++;
                    if (!has_sample) { sample_non2okp = D; has_sample = true; }
                    vector<pair<uint32_t, uint32_t>> qks;
                    D.get_qks(qks);
                    if (!D.has_2cover_fast(qks)) {
                        no_2cover++;
                        cout << "  [!!! FOUND NO 2-COVER at n=" << n << " !!!]" << endl;
                    }
                }
            }
        }
        cout << "  n=" << n << ": non2acyc=" << found_non2acyc
             << ", non2okp=" << found_non2okp
             << " (with d^-<=2: " << found_non2okp_has_din2
             << ", not 2-acyc+1v: " << found_non2okp_not_2acyc_plus1
             << ", no_2cover: " << no_2cover << ")" << endl;
        if (has_sample) {
            vector<pair<uint32_t, uint32_t>> qks;
            sample_non2okp.get_qks(qks);
            auto [ok, min_uc, cnt] = sample_non2okp.check_2cover(qks);
            cout << "    Sample non-2-OKP n=" << n << ": #QKs=" << qks.size()
                 << ", #2covers=" << cnt << ", in_degs=[";
            for (int i = 0; i < n; i++) cout << __builtin_popcount(sample_non2okp.in[i]) << (i+1<n?",":"");
            cout << "], out_degs=[";
            for (int i = 0; i < n; i++) cout << __builtin_popcount(sample_non2okp.out[i]) << (i+1<n?",":"");
            cout << "]" << endl;
            cout << "    Arcs:";
            for (int i = 0; i < n; i++) {
                for (int j = 0; j < n; j++) if (sample_non2okp.has_arc(i, j)) cout << " " << i << "->" << j;
            }
            cout << endl;
        }
    }

    // 3. Adversarial SA minimizing #2-Disjoint-QK N^+-Covers on oriented SC Delta^-<=3 (n=8..16)
    cout << "\n=== 3. ADVERSARIAL SA FOR 0 2-DISJOINT-QK N^+-COVERS (n=8..16) ===" << endl;
    for (int n = 8; n <= 16; n++) {
        int best_covers = 1e9;
        int best_min_uc = 0;
        int total_evals = 0;
        int restarts = (n <= 12 ? 40 : (n <= 14 ? 20 : 10));
        int steps = (n <= 12 ? 400 : (n <= 14 ? 250 : 120));
        for (int r = 0; r < restarts; r++) {
            // Initialize random oriented SC Delta^-<=3 (half 3-in-regular, half general)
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

            auto eval = [&](const Digraph& G) -> pair<int, int> {
                vector<pair<uint32_t, uint32_t>> qks;
                G.get_qks(qks, 3000);
                if (qks.size() >= 3000) return {100000, 0};
                auto [ok, muc, cnt] = G.check_2cover(qks);
                return {cnt, muc};
            };
            auto [cur_cnt, cur_muc] = eval(D);
            total_evals++;
            if (cur_cnt < best_covers) { best_covers = cur_cnt; best_min_uc = cur_muc; }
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
                    // Add arc u->v if oriented and indeg(v)<3
                    if (!cand.has_arc(u, v) && !cand.has_arc(v, u) && __builtin_popcount(cand.in[v]) < 3) {
                        cand.add_arc(u, v);
                    } else continue;
                } else if (op == 1) {
                    // Delete arc u->v
                    if (cand.has_arc(u, v) && __builtin_popcount(cand.in[v]) > 1) {
                        cand.del_arc(u, v);
                    } else continue;
                } else {
                    // Swap an in-arc of v: delete w->v, add u->v
                    if (cand.in[v] == 0 || cand.has_arc(u, v) || cand.has_arc(v, u)) continue;
                    vector<int> ins;
                    uint32_t m = cand.in[v];
                    while (m) { ins.push_back(__builtin_ctz(m)); m &= m - 1; }
                    int w = ins[rng() % ins.size()];
                    cand.del_arc(w, v);
                    cand.add_arc(u, v);
                }
                if (!cand.is_sc()) continue;
                auto [ncnt, nmuc] = eval(cand);
                total_evals++;
                if (ncnt < best_covers) { best_covers = ncnt; best_min_uc = nmuc; }
                if (ncnt == 0) {
                    cout << "  [!!! SA FOUND 0 2-COVER at n=" << n << " !!!]" << endl;
                    for (int i = 0; i < n; i++) {
                        cout << "    " << i << " ->";
                        for (int j = 0; j < n; j++) if (cand.has_arc(i, j)) cout << " " << j;
                        cout << endl;
                    }
                    D = cand;
                    cur_cnt = 0;
                    break;
                }
                double temp = max(0.5, 5.0 * (1.0 - (double)s / steps));
                if (ncnt <= cur_cnt || exp((cur_cnt - ncnt) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = cand;
                    cur_cnt = ncnt;
                }
            }
            if (best_covers == 0) break;
        }
        cout << "  n=" << n << ": evals=" << total_evals << ", min_#2covers=" << best_covers << endl;
    }
    return 0;
}
