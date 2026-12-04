#include <bits/stdc++.h>
using namespace std;

// Fast bitmask QK solver for n <= 20
struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in_mask[20];
    int in_deg[20];
    int out_deg[20];

    void init(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) {
            out[i] = 0;
            in_mask[i] = 0;
            in_deg[i] = 0;
            out_deg[i] = 0;
        }
    }

    void add_arc(int u, int v) {
        if (!(out[u] & (1u << v))) {
            out[u] |= (1u << v);
            in_mask[v] |= (1u << u);
            out_deg[u]++;
            in_deg[v]++;
        }
    }

    void rem_arc(int u, int v) {
        if (out[u] & (1u << v)) {
            out[u] &= ~(1u << v);
            in_mask[v] &= ~(1u << u);
            out_deg[u]--;
            in_deg[v]--;
        }
    }

    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in_deg[i] == 0) return false;
        return true;
    }

    bool is_functional() const {
        for (int i = 0; i < n; ++i) if (in_deg[i] != 1) return false;
        return true;
    }

    int count_digons() const {
        int d = 0;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((out[u] & (1u << v)) && (out[v] & (1u << u))) d++;
        return d;
    }
};

// Naive 2^n brute-force QK solver for independent unit testing (n <= 12)
int gamma_qk_bruteforce(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    int best = n + 1;
    for (uint32_t S = 1; S < (1u << n); ++S) {
        int sz = __builtin_popcount(S);
        if (sz >= best) continue;
        bool indep = true;
        uint32_t cov = S;
        for (int u = 0; u < n; ++u) {
            if (!(S & (1u << u))) continue;
            if (D.out[u] & S) { indep = false; break; }
            uint32_t n1 = D.out[u];
            cov |= n1;
            for (int w = 0; w < n; ++w) {
                if (n1 & (1u << w)) cov |= D.out[w];
            }
        }
        if (indep && cov == all) best = sz;
    }
    return best;
}

int gamma_qk(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t cov[20];
    uint32_t adj[20];
    for (int i = 0; i < n; ++i) {
        uint32_t n1 = D.out[i];
        uint32_t n2 = 0;
        uint32_t m = n1;
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            n2 |= D.out[j];
        }
        cov[i] = (1u << i) | n1 | n2;
        adj[i] = (1u << i) | D.out[i] | D.in_mask[i];
    }

    int best = n + 1;
    auto dfs = [&](auto& self, int idx, uint32_t cur_cov, uint32_t forbid, int sz) -> void {
        if (cur_cov == all) {
            if (sz < best) best = sz;
            return;
        }
        if (sz + 1 >= best) return;
        uint32_t rem_cov = cur_cov;
        for (int i = idx; i < n; ++i) {
            if (!(forbid & (1u << i))) rem_cov |= cov[i];
        }
        if (rem_cov != all) return;

        for (int i = idx; i < n; ++i) {
            if (!(forbid & (1u << i))) {
                self(self, i + 1, cur_cov | cov[i], forbid | adj[i], sz + 1);
            }
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    return best;
}

bool has_qk_le(const Digraph& D, int limit, uint32_t* witness = nullptr) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t cov[20];
    uint32_t adj[20];
    for (int i = 0; i < n; ++i) {
        uint32_t n1 = D.out[i];
        uint32_t n2 = 0;
        uint32_t m = n1;
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            n2 |= D.out[j];
        }
        cov[i] = (1u << i) | n1 | n2;
        adj[i] = (1u << i) | D.out[i] | D.in_mask[i];
    }

    bool found = false;
    uint32_t found_mask = 0;
    auto dfs = [&](auto& self, int idx, uint32_t cur_cov, uint32_t forbid, uint32_t cur_set, int sz) -> void {
        if (found) return;
        if (cur_cov == all) {
            found = true;
            found_mask = cur_set;
            return;
        }
        if (sz >= limit) return;
        uint32_t rem_cov = cur_cov;
        for (int i = idx; i < n; ++i) {
            if (!(forbid & (1u << i))) rem_cov |= cov[i];
        }
        if (rem_cov != all) return;

        for (int i = idx; i < n; ++i) {
            if (!(forbid & (1u << i))) {
                self(self, i + 1, cur_cov | cov[i], forbid | adj[i], cur_set | (1u << i), sz + 1);
                if (found) return;
            }
        }
    };
    dfs(dfs, 0, 0, 0, 0, 0);
    if (found && witness) *witness = found_mask;
    return found;
}

// Count QKs of size <= limit, capped at max_count (for smooth SA gradient)
int count_qk_le(const Digraph& D, int limit, int max_count) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t cov[20];
    uint32_t adj[20];
    for (int i = 0; i < n; ++i) {
        uint32_t n1 = D.out[i];
        uint32_t n2 = 0;
        uint32_t m = n1;
        while (m) {
            int j = __builtin_ctz(m);
            m &= m - 1;
            n2 |= D.out[j];
        }
        cov[i] = (1u << i) | n1 | n2;
        adj[i] = (1u << i) | D.out[i] | D.in_mask[i];
    }

    int cnt = 0;
    auto dfs = [&](auto& self, int idx, uint32_t cur_cov, uint32_t forbid, int sz) -> void {
        if (cnt >= max_count) return;
        if (cur_cov == all) {
            cnt++;
            return;
        }
        if (sz >= limit) return;
        uint32_t rem_cov = cur_cov;
        for (int i = idx; i < n; ++i) {
            if (!(forbid & (1u << i))) rem_cov |= cov[i];
        }
        if (rem_cov != all) return;

        for (int i = idx; i < n; ++i) {
            if (!(forbid & (1u << i))) {
                self(self, i + 1, cur_cov | cov[i], forbid | adj[i], sz + 1);
                if (cnt >= max_count) return;
            }
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    return cnt;
}

void run_unit_tests() {
    mt19937_64 rng(424242);
    int tested = 0;
    for (int n = 3; n <= 10; ++n) {
        int trials = (n <= 8) ? 300 : 100;
        for (int t = 0; t < trials; ++t) {
            Digraph D;
            D.init(n);
            bool digons = (t % 2 == 0);
            int prob = 20 + (t % 60);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if ((int)(rng() % 100) < prob) {
                        if (digons) {
                            int st = rng() % 3;
                            if (st == 0) D.add_arc(u, v);
                            else if (st == 1) D.add_arc(v, u);
                            else { D.add_arc(u, v); D.add_arc(v, u); }
                        } else {
                            if (rng() & 1) D.add_arc(u, v);
                            else D.add_arc(v, u);
                        }
                    }
                }
            }
            int g_fast = gamma_qk(D);
            int g_bf = gamma_qk_bruteforce(D);
            if (g_fast != g_bf) {
                cerr << "UNIT TEST FAILED: n=" << n << " g_fast=" << g_fast << " g_bf=" << g_bf << "\n";
                exit(1);
            }
            for (int lim = 1; lim <= n / 2 + 1; ++lim) {
                bool h = has_qk_le(D, lim);
                bool exp_h = (g_bf <= lim);
                if (h != exp_h) {
                    cerr << "UNIT TEST FAILED (has_qk_le): n=" << n << " lim=" << lim << "\n";
                    exit(1);
                }
                int c = count_qk_le(D, lim, 5);
                if ((c > 0) != exp_h) {
                    cerr << "UNIT TEST FAILED (count_qk_le): n=" << n << " lim=" << lim << "\n";
                    exit(1);
                }
            }
            tested++;
        }
    }
    cout << "UNIT TESTS PASSED: " << tested << " random digraphs (n=3..10) matched 2^n brute force.\n";
}

string arcs_to_str(const Digraph& D) {
    string s = "[";
    bool first = true;
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.out[u] & (1u << v)) {
                if (!first) s += ",";
                s += "(" + to_string(u) + "," + to_string(v) + ")";
                first = false;
            }
        }
    }
    s += "]";
    return s;
}

string exact_canon(const Digraph& D) {
    int n = D.n;
    vector<int> p(n);
    iota(p.begin(), p.end(), 0);
    string best;
    do {
        string s(n * n, '0');
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) {
                if (D.out[p[u]] & (1u << p[v])) s[u * n + v] = '1';
            }
        }
        if (best.empty() || s < best) best = s;
    } while (next_permutation(p.begin(), p.end()));
    return best;
}

bool is_tight_arc_critical(Digraph& D) {
    int k = D.n / 2;
    if (has_qk_le(D, k - 1)) return false;
    if (!has_qk_le(D, k)) return false;
    for (int u = 0; u < D.n; ++u) {
        uint32_t m = D.out[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if (D.in_deg[v] >= 2) {
                D.rem_arc(u, v);
                bool ok = has_qk_le(D, k - 1);
                D.add_arc(u, v);
                if (!ok) return false;
            }
        }
    }
    return true;
}

void run_exhaustive(int n, bool allow_digons) {
    cout << "\n=== EXHAUSTIVE n=" << n << (allow_digons ? " (with digons)" : " (oriented)") << " ===\n";
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            pairs.push_back({i, j});
    int P = pairs.size();
    int base = allow_digons ? 4 : 3;
    long long total = 1;
    for (int i = 0; i < P; ++i) total *= base;

    long long sf_count = 0;
    long long tight_count = 0;
    long long tight_ac_count = 0;
    long long tight_ac_nonfunc_count = 0;
    long long jump_dplus1_count = 0;
    long long jump_dplus1_tight_count = 0;
    long long jump_trans_count = 0;
    long long jump_trans_tight_count = 0;
    long long sqk_ce_count = 0;

    set<string> unique_tac_nonfunc;
    vector<Digraph> tac_nonfunc_examples;
    Digraph ex_dplus1, ex_dplus1_tight, ex_trans, ex_trans_tight;
    pair<int,int> ex_dplus1_arc, ex_dplus1_tight_arc, ex_trans_arc, ex_trans_tight_arc;
    bool has_ex_dplus1 = false, has_ex_dplus1_tight = false, has_ex_trans = false, has_ex_trans_tight = false;

    int k = n / 2;

    Digraph D;
    for (long long mask = 0; mask < total; ++mask) {
        D.init(n);
        long long x = mask;
        for (int idx = 0; idx < P; ++idx) {
            int state = x % base;
            x /= base;
            int u = pairs[idx].first, v = pairs[idx].second;
            if (state == 1) D.add_arc(u, v);
            else if (state == 2) D.add_arc(v, u);
            else if (state == 3) { D.add_arc(u, v); D.add_arc(v, u); }
        }
        if (!D.source_free()) continue;
        sf_count++;

        int g = gamma_qk(D);
        if (g > k) sqk_ce_count++;
        if (g == k) tight_count++;

        for (int u = 0; u < n; ++u) {
            uint32_t m = D.out[u];
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                if (D.in_deg[v] >= 2) {
                    bool is_dplus1 = (D.out_deg[v] == 1);
                    bool is_trans = ((D.out[u] & D.in_mask[v]) != 0);
                    if (is_dplus1 || is_trans) {
                        D.rem_arc(u, v);
                        bool dropped = has_qk_le(D, g - 1);
                        D.add_arc(u, v);
                        if (dropped) {
                            if (is_dplus1) {
                                jump_dplus1_count++;
                                if (!has_ex_dplus1) { has_ex_dplus1 = true; ex_dplus1 = D; ex_dplus1_arc = {u, v}; }
                                if (g == k) {
                                    jump_dplus1_tight_count++;
                                    if (!has_ex_dplus1_tight) { has_ex_dplus1_tight = true; ex_dplus1_tight = D; ex_dplus1_tight_arc = {u, v}; }
                                }
                            }
                            if (is_trans) {
                                jump_trans_count++;
                                if (!has_ex_trans) { has_ex_trans = true; ex_trans = D; ex_trans_arc = {u, v}; }
                                if (g == k) {
                                    jump_trans_tight_count++;
                                    if (!has_ex_trans_tight) { has_ex_trans_tight = true; ex_trans_tight = D; ex_trans_tight_arc = {u, v}; }
                                }
                            }
                        }
                    }
                }
            }
        }

        if (g == k && is_tight_arc_critical(D)) {
            tight_ac_count++;
            if (!D.is_functional()) {
                tight_ac_nonfunc_count++;
                string c = exact_canon(D);
                if (unique_tac_nonfunc.insert(c).second) {
                    tac_nonfunc_examples.push_back(D);
                }
            }
        }
    }

    cout << "sf=" << sf_count << " sqk_ce=" << sqk_ce_count
         << " tight(g=" << k << ")=" << tight_count
         << " tight_ac=" << tight_ac_count
         << " tight_ac_nonfunc=" << tight_ac_nonfunc_count
         << " (unique=" << unique_tac_nonfunc.size() << ")\n";
    cout << "jumps: d+(v)=1: total=" << jump_dplus1_count << " tight=" << jump_dplus1_tight_count
         << " | trans: total=" << jump_trans_count << " tight=" << jump_trans_tight_count << "\n";

    if (has_ex_dplus1) {
        cout << "  ex jump d+(v)=1: arc=(" << ex_dplus1_arc.first << "," << ex_dplus1_arc.second
             << ") g=" << gamma_qk(ex_dplus1) << " arcs=" << arcs_to_str(ex_dplus1) << "\n";
    }
    if (has_ex_dplus1_tight) {
        cout << "  ex jump d+(v)=1 TIGHT: arc=(" << ex_dplus1_tight_arc.first << "," << ex_dplus1_tight_arc.second
             << ") g=" << gamma_qk(ex_dplus1_tight) << " arcs=" << arcs_to_str(ex_dplus1_tight) << "\n";
    }
    if (has_ex_trans_tight) {
        cout << "  ex jump TRANS TIGHT: arc=(" << ex_trans_tight_arc.first << "," << ex_trans_tight_arc.second
             << ") g=" << gamma_qk(ex_trans_tight) << " arcs=" << arcs_to_str(ex_trans_tight) << "\n";
    }

    for (size_t i = 0; i < min<size_t>(tac_nonfunc_examples.size(), 20); ++i) {
        const auto& G = tac_nonfunc_examples[i];
        int max_indeg = 0, min_outdeg = n;
        int dplus1_dminus2 = 0;
        int digons = G.count_digons();
        for (int v = 0; v < n; ++v) {
            max_indeg = max(max_indeg, G.in_deg[v]);
            min_outdeg = min(min_outdeg, G.out_deg[v]);
            if (G.out_deg[v] == 1 && G.in_deg[v] >= 2) dplus1_dminus2++;
        }
        cout << "  TAC_NF[" << i << "] max_d-=" << max_indeg << " min_d+=" << min_outdeg
             << " (d+=1,d->=2)=" << dplus1_dminus2 << " digons=" << digons
             << " arcs=" << arcs_to_str(G) << "\n";
    }
}

// Exact exhaustive check for n=6 digraphs containing at least one digon {0,1} with d-(0)=d-(1)=1.
// By Digon-Arc Monotonicity, every tight arc-critical n=6 digraph with >=1 digon is isomorphic to one here.
void run_exhaustive_n6_with_initial_digon() {
    cout << "\n=== EXHAUSTIVE n=6 WITH INITIAL DIGON {0,1} (d-(0)=d-(1)=1) ===\n";
    // Arcs between {0,1} and {2,3,4,5}: only outgoing from {0,1} -> 2^8 = 256
    // Arcs inside {2,3,4,5}: 6 pairs * 4 states = 4096
    vector<pair<int,int>> inner_pairs;
    for (int i = 2; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j)
            inner_pairs.push_back({i, j});

    long long sf_count = 0, sqk_ce = 0, tight_count = 0, tac_count = 0, tac_nf_count = 0;
    set<string> unique_tac_nf;
    vector<Digraph> examples;

    Digraph D;
    for (int out_mask = 0; out_mask < 256; ++out_mask) {
        for (int in_mask = 0; in_mask < 4096; ++in_mask) {
            D.init(6);
            D.add_arc(0, 1);
            D.add_arc(1, 0);
            for (int b = 0; b < 8; ++b) {
                if (out_mask & (1 << b)) {
                    int u = b / 4;
                    int v = 2 + (b % 4);
                    D.add_arc(u, v);
                }
            }
            int x = in_mask;
            for (int idx = 0; idx < 6; ++idx) {
                int st = x & 3;
                x >>= 2;
                int u = inner_pairs[idx].first, v = inner_pairs[idx].second;
                if (st == 1) D.add_arc(u, v);
                else if (st == 2) D.add_arc(v, u);
                else if (st == 3) { D.add_arc(u, v); D.add_arc(v, u); }
            }
            if (!D.source_free()) continue;
            sf_count++;
            int g = gamma_qk(D);
            if (g > 3) sqk_ce++;
            if (g == 3) {
                tight_count++;
                if (is_tight_arc_critical(D)) {
                    tac_count++;
                    if (!D.is_functional()) {
                        tac_nf_count++;
                        string c = exact_canon(D);
                        if (unique_tac_nf.insert(c).second) examples.push_back(D);
                    }
                }
            }
        }
    }
    cout << "sf=" << sf_count << " sqk_ce=" << sqk_ce << " tight(g=3)=" << tight_count
         << " tight_ac=" << tac_count << " tight_ac_nonfunc=" << tac_nf_count
         << " (unique=" << unique_tac_nf.size() << ")\n";
    for (size_t i = 0; i < min<size_t>(examples.size(), 10); ++i) {
        cout << "  N6_DIGON_TAC_NF[" << i << "] arcs=" << arcs_to_str(examples[i]) << "\n";
    }
}

Digraph make_high_gamma_seed(int n, bool allow_digons, mt19937_64& rng) {
    Digraph D;
    D.init(n);
    vector<int> perm(n);
    iota(perm.begin(), perm.end(), 0);
    shuffle(perm.begin(), perm.end(), rng);

    int mode = rng() % 3;
    if (mode == 0) {
        // Disjoint 2-cycles (if digons) or 4-cycles + remainder cycle
        int idx = 0;
        if (allow_digons) {
            while (idx + 2 <= n) {
                D.add_arc(perm[idx], perm[idx + 1]);
                D.add_arc(perm[idx + 1], perm[idx]);
                idx += 2;
            }
            if (idx < n) {
                D.add_arc(perm[0], perm[idx]);
                D.add_arc(perm[idx], perm[1]);
            }
        } else {
            while (idx + 4 <= n && (n - idx != 5) && (n - idx != 6)) {
                for (int j = 0; j < 4; ++j)
                    D.add_arc(perm[idx + j], perm[idx + (j + 1) % 4]);
                idx += 4;
            }
            int rem = n - idx;
            if (rem >= 3) {
                for (int j = 0; j < rem; ++j)
                    D.add_arc(perm[idx + j], perm[idx + (j + 1) % rem]);
            } else if (rem > 0) {
                for (int j = 0; j < rem; ++j)
                    D.add_arc(perm[j], perm[idx + j]);
            }
        }
    } else if (mode == 1) {
        // Disjoint 3-cycles + remainder
        int idx = 0;
        while (idx + 3 <= n && (n - idx != 4) && (n - idx != 5)) {
            for (int j = 0; j < 3; ++j)
                D.add_arc(perm[idx + j], perm[idx + (j + 1) % 3]);
            idx += 3;
        }
        int rem = n - idx;
        for (int j = 0; j < rem; ++j)
            D.add_arc(perm[idx + j], perm[idx + (j + 1) % rem]);
    } else {
        // Single Hamiltonian cycle
        for (int i = 0; i < n; ++i)
            D.add_arc(perm[i], perm[(i + 1) % n]);
    }

    int extra = rng() % (n + 2) + 1;
    for (int e = 0; e < extra; ++e) {
        int u = rng() % n, v = rng() % n;
        if (u == v) continue;
        if (!allow_digons && (D.out[v] & (1u << u))) continue;
        D.add_arc(u, v);
    }
    return D;
}

void run_sa_tac(int n, bool allow_digons, int restarts, int steps_per_restart, uint64_t seed) {
    mt19937_64 rng(seed);
    int k = n / 2;
    cout << "\n=== SA TIGHT ARC-CRITICAL n=" << n << " (k=" << k << ", "
         << (allow_digons ? "digons" : "oriented") << ") ===\n";

    int found_tac_nf = 0;
    int found_sqk_ce = 0;
    int found_dplus1_in_tac = 0;
    int reached_tight = 0;
    vector<Digraph> found_examples;

    // Smooth gradient energy:
    //   - if not source_free: 100000
    //   - if QKs of size <= k-1 exist: 100 + count_qk_le(D, k-1, 400)
    //   - if gamma_QK(D) >= k: bad_arcs * 10 + (del_arcs == 0 ? 50 : 0)
    auto eval = [&](Digraph& D) -> tuple<int, int, int, int> {
        if (!D.source_free()) return {100000, 0, 0, 0};
        int qk_small = count_qk_le(D, k - 1, 400);
        if (qk_small > 0) return {100 + qk_small, 0, 0, qk_small};
        int del_arcs = 0;
        int bad_arcs = 0;
        for (int u = 0; u < n; ++u) {
            uint32_t m = D.out[u];
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                if (D.in_deg[v] >= 2) {
                    del_arcs++;
                    D.rem_arc(u, v);
                    bool drops = has_qk_le(D, k - 1);
                    D.add_arc(u, v);
                    if (!drops) bad_arcs++;
                }
            }
        }
        int pen = bad_arcs * 10;
        if (del_arcs == 0) pen += 50;
        return {pen, del_arcs, bad_arcs, 0};
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph D = make_high_gamma_seed(n, allow_digons, rng);
        auto [cur_pen, cur_del, cur_bad, cur_small] = eval(D);
        bool hit_tight = (cur_small == 0);

        for (int st = 0; st < steps_per_restart; ++st) {
            if (cur_pen == 0) break;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool had_uv = (D.out[u] & (1u << v)) != 0;
            bool had_vu = (D.out[v] & (1u << u)) != 0;

            Digraph D2 = D;
            if (had_uv) {
                D2.rem_arc(u, v);
                if (rng() % 3 == 0 && !had_vu) D2.add_arc(v, u);
            } else {
                if (!allow_digons && had_vu) {
                    D2.rem_arc(v, u);
                    D2.add_arc(u, v);
                } else {
                    D2.add_arc(u, v);
                }
            }
            if (!D2.source_free()) continue;

            auto [pen2, del2, bad2, small2] = eval(D2);
            double temp = 8.0 * (1.0 - (double)st / steps_per_restart) + 0.15;
            if (pen2 <= cur_pen || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_pen - pen2) / temp)) {
                D = D2;
                cur_pen = pen2;
                cur_del = del2;
                cur_bad = bad2;
                cur_small = small2;
                if (cur_small == 0) hit_tight = true;
            }
        }
        if (hit_tight) reached_tight++;

        if (cur_pen == 0) {
            // Exact post-verification: check gamma_QK(D) == k (or > k!)
            int g_exact = gamma_qk(D);
            if (g_exact > k) {
                found_sqk_ce++;
                cout << "  !!! SQK COUNTEREXAMPLE FOUND n=" << n << " g=" << g_exact
                     << " arcs=" << arcs_to_str(D) << "\n";
            } else if (g_exact == k && is_tight_arc_critical(D) && !D.is_functional()) {
                found_tac_nf++;
                bool has_d1 = false;
                for (int v = 0; v < n; ++v) if (D.out_deg[v] == 1 && D.in_deg[v] >= 2) has_d1 = true;
                if (has_d1) found_dplus1_in_tac++;
                if (found_examples.size() < 8) found_examples.push_back(D);
            }
        }
    }

    cout << "restarts=" << restarts << " reached_tight=" << reached_tight
         << " sqk_ce=" << found_sqk_ce << " found_tac_nf=" << found_tac_nf
         << " with_(d+=1,d->=2)=" << found_dplus1_in_tac << "\n";
    for (size_t i = 0; i < found_examples.size(); ++i) {
        const auto& G = found_examples[i];
        int del_arcs = 0, dplus1 = 0;
        for (int v = 0; v < n; ++v) {
            if (G.in_deg[v] >= 2) del_arcs += G.in_deg[v];
            if (G.out_deg[v] == 1 && G.in_deg[v] >= 2) dplus1++;
        }
        cout << "  SA_TAC_NF[" << i << "] del_arcs=" << del_arcs
             << " (d+=1,d->=2)=" << dplus1 << " digons=" << G.count_digons()
             << " arcs=" << arcs_to_str(G) << "\n";
    }
}

// Dedicated SA searcher for single-arc jumps gamma_QK(D) > gamma_QK(D - e)
// mode 0: d+(v)=1, d-(v)>=2; mode 1: transitive arc (u,v); mode 2: any arc with d-(v)>=2
void run_sa_jumps(int n, bool allow_digons, int target_g, int mode, int restarts, int steps_per_restart, uint64_t seed) {
    mt19937_64 rng(seed);
    const char* mname = (mode == 0 ? "d+(v)=1" : (mode == 1 ? "transitive" : "any"));
    cout << "  [SA JUMP n=" << n << " g>=" << target_g << " " << mname
         << " " << (allow_digons ? "digons" : "oriented") << "] ";

    int found = 0;
    Digraph exD;
    pair<int,int> exArc = {-1, -1};

    auto find_matching_jump = [&](Digraph& D) -> pair<int,int> {
        for (int u = 0; u < n; ++u) {
            uint32_t m = D.out[u];
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                if (D.in_deg[v] < 2) continue;
                if (mode == 0 && D.out_deg[v] != 1) continue;
                if (mode == 1 && ((D.out[u] & D.in_mask[v]) == 0)) continue;
                D.rem_arc(u, v);
                bool drops = has_qk_le(D, target_g - 1);
                D.add_arc(u, v);
                if (drops) return {u, v};
            }
        }
        return {-1, -1};
    };

    auto eval = [&](Digraph& D) -> int {
        if (!D.source_free()) return 100000;
        // Encourage at least one eligible arc
        bool has_elig = false;
        for (int u = 0; u < n && !has_elig; ++u) {
            uint32_t m = D.out[u];
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                if (D.in_deg[v] >= 2) {
                    if (mode == 0 && D.out_deg[v] == 1) { has_elig = true; break; }
                    if (mode == 1 && (D.out[u] & D.in_mask[v])) { has_elig = true; break; }
                    if (mode == 2) { has_elig = true; break; }
                }
            }
        }
        int qk_small = count_qk_le(D, target_g - 1, 300);
        if (qk_small > 0) return 20 + qk_small + (has_elig ? 0 : 15);
        if (!has_elig) return 15;
        auto jp = find_matching_jump(D);
        if (jp.first != -1) return 0;
        return 5;
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph D = make_high_gamma_seed(n, allow_digons, rng);
        int cur = eval(D);
        for (int st = 0; st < steps_per_restart; ++st) {
            if (cur == 0) break;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool had_uv = (D.out[u] & (1u << v)) != 0;
            bool had_vu = (D.out[v] & (1u << u)) != 0;
            Digraph D2 = D;
            if (had_uv) {
                D2.rem_arc(u, v);
                if (rng() % 3 == 0 && !had_vu) D2.add_arc(v, u);
            } else {
                if (!allow_digons && had_vu) { D2.rem_arc(v, u); D2.add_arc(u, v); }
                else D2.add_arc(u, v);
            }
            if (!D2.source_free()) continue;
            int e2 = eval(D2);
            double temp = 5.0 * (1.0 - (double)st / steps_per_restart) + 0.1;
            if (e2 <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - e2) / temp)) {
                D = D2;
                cur = e2;
            }
        }
        if (cur == 0) {
            auto jp = find_matching_jump(D);
            if (jp.first != -1) {
                int gD = gamma_qk(D);
                D.rem_arc(jp.first, jp.second);
                int gDm = gamma_qk(D);
                D.add_arc(jp.first, jp.second);
                if (gD >= target_g && gDm < gD) {
                    found++;
                    if (exArc.first == -1) { exD = D; exArc = jp; }
                }
            }
        }
    }
    cout << "found=" << found << "/" << restarts;
    if (exArc.first != -1) {
        int gD = gamma_qk(exD);
        exD.rem_arc(exArc.first, exArc.second);
        int gDm = gamma_qk(exD);
        exD.add_arc(exArc.first, exArc.second);
        cout << " | ex arc=(" << exArc.first << "," << exArc.second << ") g:"
             << gDm << "->" << gD << " arcs=" << arcs_to_str(exD);
    }
    cout << "\n";
}

int main() {
    run_unit_tests();

    run_exhaustive(4, true);
    run_exhaustive(5, true);
    run_exhaustive(6, false);
    run_exhaustive_n6_with_initial_digon();

    cout << "\n=== SA SINGLE-ARC JUMP SEARCH (g >= 3 and tight g = floor(n/2)) ===\n";
    for (int n : {7, 8, 9, 10}) {
        run_sa_jumps(n, false, 3, 0, 200, 1200, 3000 + n);
        run_sa_jumps(n, false, 3, 1, 200, 1200, 3100 + n);
        if (n >= 8) {
            run_sa_jumps(n, false, n / 2, 0, 200, 1500, 3200 + n);
            run_sa_jumps(n, false, n / 2, 1, 200, 1500, 3300 + n);
        }
    }
    run_sa_jumps(8, true, 4, 0, 200, 1500, 3408);
    run_sa_jumps(8, true, 4, 1, 200, 1500, 3508);

    for (int n = 7; n <= 14; ++n) {
        int restarts = (n <= 10) ? 250 : (n <= 12 ? 120 : 60);
        int steps = (n <= 10) ? 1500 : 1200;
        run_sa_tac(n, false, restarts, steps, 1000 + n);
        if (n % 2 == 0) {
            run_sa_tac(n, true, restarts / 2, steps, 2000 + n);
        }
    }
    return 0;
}
