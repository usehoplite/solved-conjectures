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
};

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
        int digons = 0;
        for (int v = 0; v < n; ++v) {
            max_indeg = max(max_indeg, G.in_deg[v]);
            min_outdeg = min(min_outdeg, G.out_deg[v]);
            if (G.out_deg[v] == 1 && G.in_deg[v] >= 2) dplus1_dminus2++;
            for (int u = v + 1; u < n; ++u)
                if ((G.out[u] & (1u << v)) && (G.out[v] & (1u << u))) digons++;
        }
        cout << "  TAC_NF[" << i << "] max_d-=" << max_indeg << " min_d+=" << min_outdeg
             << " (d+=1,d->=2)=" << dplus1_dminus2 << " digons=" << digons
             << " arcs=" << arcs_to_str(G) << "\n";
    }
}

void run_sa_tac(int n, bool allow_digons, int restarts, int steps_per_restart, uint64_t seed) {
    mt19937_64 rng(seed);
    int k = n / 2;
    cout << "\n=== SA TIGHT ARC-CRITICAL n=" << n << " (k=" << k << ", "
         << (allow_digons ? "digons" : "oriented") << ") ===\n";

    int found_tac_nf = 0;
    int found_dplus1_in_tac = 0;
    vector<Digraph> found_examples;

    auto eval = [&](Digraph& D) -> tuple<int, int, int> {
        if (!D.source_free()) return {1000, 0, 0};
        if (has_qk_le(D, k - 1)) return {200, 0, 0};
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
        return {pen, del_arcs, bad_arcs};
    };

    for (int r = 0; r < restarts; ++r) {
        Digraph D;
        D.init(n);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < n; ++i) {
            D.add_arc(perm[i], perm[(i + 1) % n]);
        }
        int extra = rng() % (n + 4) + 1;
        for (int e = 0; e < extra; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (!allow_digons && (D.out[v] & (1u << u))) continue;
            D.add_arc(u, v);
        }

        auto [cur_pen, cur_del, cur_bad] = eval(D);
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

            auto [pen2, del2, bad2] = eval(D2);
            double temp = 5.0 * (1.0 - (double)st / steps_per_restart) + 0.1;
            if (pen2 <= cur_pen || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_pen - pen2) / temp)) {
                D = D2;
                cur_pen = pen2;
                cur_del = del2;
                cur_bad = bad2;
            }
        }

        if (cur_pen == 0) {
            found_tac_nf++;
            bool has_d1 = false;
            for (int v = 0; v < n; ++v) if (D.out_deg[v] == 1 && D.in_deg[v] >= 2) has_d1 = true;
            if (has_d1) found_dplus1_in_tac++;
            if (found_examples.size() < 5) found_examples.push_back(D);
        }
    }

    cout << "restarts=" << restarts << " found_tac_nf=" << found_tac_nf
         << " with_(d+=1,d->=2)=" << found_dplus1_in_tac << "\n";
    for (size_t i = 0; i < found_examples.size(); ++i) {
        const auto& G = found_examples[i];
        int del_arcs = 0, dplus1 = 0;
        for (int v = 0; v < n; ++v) {
            if (G.in_deg[v] >= 2) del_arcs += G.in_deg[v];
            if (G.out_deg[v] == 1 && G.in_deg[v] >= 2) dplus1++;
        }
        cout << "  SA_TAC_NF[" << i << "] del_arcs=" << del_arcs
             << " (d+=1,d->=2)=" << dplus1 << " arcs=" << arcs_to_str(G) << "\n";
    }
}

int main() {
    run_exhaustive(4, true);
    run_exhaustive(5, true);
    run_exhaustive(6, false);

    run_sa_tac(7, false, 400, 1500, 1001);
    run_sa_tac(8, false, 400, 2000, 1002);
    run_sa_tac(9, false, 300, 2000, 1003);
    run_sa_tac(10, false, 300, 2500, 1004);
    run_sa_tac(8, true, 300, 2000, 2002);
    run_sa_tac(10, true, 200, 2500, 2004);
    return 0;
}
