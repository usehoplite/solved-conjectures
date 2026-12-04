#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in[32];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    int d_out(int u) const { return __builtin_popcount(out[u]); }
    int d_in(int u) const { return __builtin_popcount(in[u]); }
};

bool is_acyclic_mask(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        bool found = false;
        uint32_t m = rem;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if ((D.in[u] & rem) == 0) {
                rem ^= (1u << u);
                found = true;
                break;
            }
        }
        if (!found) return false;
    }
    return true;
}

bool is_2_acyclic(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t half = 1u << (D.n - 1);
    for (uint32_t s = 0; s < half; ++s) {
        uint32_t c0 = (s << 1) | 1u;
        uint32_t c1 = full ^ c0;
        if (is_acyclic_mask(D, c0) && is_acyclic_mask(D, c1)) return true;
    }
    return false;
}

bool forces_distinct_colors(const Digraph& D, int u, int v) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t base = (1u << u) | (1u << v);
    uint32_t rest = full ^ base;
    for (uint32_t sub = rest; ; sub = (sub - 1) & rest) {
        uint32_t c0 = base | sub;
        uint32_t c1 = full ^ c0;
        if (is_acyclic_mask(D, c0) && is_acyclic_mask(D, c1)) return false;
        if (sub == 0) break;
    }
    return true;
}

bool is_strongly_connected(const Digraph& D) {
    if (D.n <= 1) return true;
    auto reach = [&](bool rev) {
        uint32_t vis = 1u;
        uint32_t q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = (rev ? D.in[u] : D.out[u]) & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        return vis == ((1u << D.n) - 1);
    };
    return reach(false) && reach(true);
}

uint32_t closed_out(const Digraph& D, uint32_t mask) {
    uint32_t res = mask;
    uint32_t m = mask;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        res |= D.out[u];
    }
    return res;
}

vector<uint32_t> all_out_kernels(const Digraph& D, uint32_t sub) {
    vector<uint32_t> res;
    function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t cur, uint32_t cov, uint32_t avail) {
        uint32_t uncov = sub & ~cov;
        if (!uncov) {
            res.push_back(cur);
            return;
        }
        int best_u = -1, best_cnt = 100;
        uint32_t m = uncov;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            uint32_t cands = ((1u << u) | D.in[u]) & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_u = u;
            }
        }
        uint32_t cands = ((1u << best_u) | D.in[best_u]) & avail;
        while (cands) {
            int w = __builtin_ctz(cands);
            cands &= cands - 1;
            uint32_t ban = (1u << w) | D.out[w] | D.in[w];
            dfs(cur | (1u << w), cov | (1u << w) | (D.out[w] & sub), avail & ~ban);
            avail &= ~(1u << w);
        }
    };
    dfs(0, 0, sub);
    return res;
}

void enum_qks_dfs(const Digraph& D, uint32_t cur, uint32_t avail, uint32_t full, vector<uint32_t>& out_qks, int limit) {
    if ((int)out_qks.size() >= limit) return;
    uint32_t r1 = closed_out(D, cur);
    uint32_t r2 = closed_out(D, r1);
    if (r2 == full) {
        out_qks.push_back(cur);
    }
    uint32_t uncov = full & ~r2;
    if (!uncov) return;
    int best_u = -1, best_cnt = 100;
    uint32_t m = uncov;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        uint32_t r_in2 = (1u << u) | D.in[u];
        uint32_t mm = D.in[u];
        while (mm) {
            int x = __builtin_ctz(mm);
            mm &= mm - 1;
            r_in2 |= D.in[x];
        }
        uint32_t cands = r_in2 & avail;
        int cnt = __builtin_popcount(cands);
        if (cnt == 0) return;
        if (cnt < best_cnt) {
            best_cnt = cnt;
            best_u = u;
        }
    }
    uint32_t r_in2 = (1u << best_u) | D.in[best_u];
    uint32_t mm = D.in[best_u];
    while (mm) {
        int x = __builtin_ctz(mm);
        mm &= mm - 1;
        r_in2 |= D.in[x];
    }
    uint32_t cands = r_in2 & avail;
    while (cands) {
        int w = __builtin_ctz(cands);
        cands &= cands - 1;
        uint32_t ban = (1u << w) | D.out[w] | D.in[w];
        enum_qks_dfs(D, cur | (1u << w), avail & ~ban, full, out_qks, limit);
        avail &= ~(1u << w);
        if ((int)out_qks.size() >= limit) return;
    }
}

bool can_extend_K2_to_QK(const Digraph& D, uint32_t K2, uint32_t L1, uint32_t& out_Q2) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t ban = 0;
    uint32_t m = K2;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        ban |= (1u << u) | D.out[u] | D.in[u];
    }
    uint32_t R1 = L1 & ~ban;
    function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t cur, uint32_t avail) -> bool {
        uint32_t r1 = closed_out(D, cur);
        uint32_t r2 = closed_out(D, r1);
        if (r2 == full) {
            out_Q2 = cur;
            return true;
        }
        uint32_t uncov = full & ~r2;
        int best_u = -1, best_cnt = 100;
        uint32_t mm = uncov;
        while (mm) {
            int u = __builtin_ctz(mm);
            mm &= mm - 1;
            uint32_t r_in2 = (1u << u) | D.in[u];
            uint32_t m2 = D.in[u];
            while (m2) {
                int x = __builtin_ctz(m2);
                m2 &= m2 - 1;
                r_in2 |= D.in[x];
            }
            uint32_t cands = r_in2 & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return false;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_u = u;
            }
        }
        uint32_t r_in2 = (1u << best_u) | D.in[best_u];
        uint32_t m2 = D.in[best_u];
        while (m2) {
            int x = __builtin_ctz(m2);
            m2 &= m2 - 1;
            r_in2 |= D.in[x];
        }
        uint32_t cands = r_in2 & avail;
        while (cands) {
            int w = __builtin_ctz(cands);
            cands &= cands - 1;
            uint32_t wban = (1u << w) | D.out[w] | D.in[w];
            if (dfs(cur | (1u << w), avail & ~wban)) return true;
            avail &= ~(1u << w);
        }
        return false;
    };
    return dfs(K2, R1);
}

string canon5(const Digraph& D) {
    int p[5] = {0, 1, 2, 3, 4};
    uint32_t best = ~0u;
    do {
        uint32_t code = 0;
        int bit = 0;
        for (int i = 0; i < 5; ++i) {
            for (int j = 0; j < 5; ++j) {
                if (i == j) continue;
                if (D.has_arc(p[i], p[j])) code |= (1u << bit);
                bit++;
            }
        }
        if (code < best) best = code;
    } while (next_permutation(p, p + 5));
    return to_string(best);
}

void audit_lane136_thmB_case3() {
    cout << "=== AUDIT: Lane 136 Theorem B (Case 3 Unpruned Exhaustion) ===" << endl;
    vector<Digraph> G5_list;
    unordered_set<string> seen;
    vector<pair<int,int>> pairs;
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j)
            pairs.push_back({i, j});
    int p3[11]; p3[0] = 1;
    for (int i = 1; i <= 10; ++i) p3[i] = p3[i-1] * 3;
    for (int mask = 0; mask < p3[10]; ++mask) {
        Digraph D(5);
        int tmp = mask;
        bool ok = true;
        for (int e = 0; e < 10; ++e) {
            int st = tmp % 3; tmp /= 3;
            int u = pairs[e].first, v = pairs[e].second;
            if (st == 1) {
                D.add_arc(u, v);
                if (D.d_in(v) > 3) { ok = false; break; }
            } else if (st == 2) {
                D.add_arc(v, u);
                if (D.d_in(u) > 3) { ok = false; break; }
            }
        }
        if (!ok) continue;
        if (is_acyclic_mask(D, 31u)) continue;
        string key = canon5(D);
        if (seen.insert(key).second) {
            G5_list.push_back(D);
        }
    }
    cout << "Non-isomorphic non-acyclic 5-vertex oriented Delta^-<=3 digraphs: " << G5_list.size() << endl;

    long long total_H_leaves = 0;
    long long forced_H_count = 0;
    long long non2ac_C8_count = 0;

    for (const auto& G5 : G5_list) {
        Digraph H0(7);
        for (int i = 0; i < 5; ++i)
            for (int j = 0; j < 5; ++j)
                if (G5.has_arc(i, j)) H0.add_arc(i + 2, j + 2);

        for (int e01 = 0; e01 < 3; ++e01) {
            for (int m0 = 0; m0 < 243; ++m0) {
                Digraph H1 = H0;
                if (e01 == 1) H1.add_arc(0, 1);
                else if (e01 == 2) H1.add_arc(1, 0);
                int tmp = m0;
                bool ok0 = true;
                for (int i = 2; i <= 6; ++i) {
                    int st = tmp % 3; tmp /= 3;
                    if (st == 1) {
                        H1.add_arc(0, i);
                        if (H1.d_in(i) > 3) { ok0 = false; break; }
                    } else if (st == 2) {
                        H1.add_arc(i, 0);
                    }
                }
                if (!ok0) continue;
                int din0 = H1.d_in(0);
                int dout0 = H1.d_out(0);
                if (din0 < 1 || din0 > 2 || dout0 < 2) continue;

                for (int m1 = 0; m1 < 243; ++m1) {
                    Digraph H = H1;
                    int tmp1 = m1;
                    bool ok1 = true;
                    for (int i = 2; i <= 6; ++i) {
                        int st = tmp1 % 3; tmp1 /= 3;
                        if (st == 1) {
                            H.add_arc(1, i);
                            if (H.d_in(i) > 3) { ok1 = false; break; }
                        } else if (st == 2) {
                            H.add_arc(i, 1);
                        }
                    }
                    if (!ok1) continue;
                    int din1 = H.d_in(1);
                    int dout1 = H.d_out(1);
                    if (din1 < 1 || din1 > 2 || dout1 < 2) continue;
                    bool ok_deg = true;
                    for (int i = 2; i <= 6; ++i) {
                        if (H.d_in(i) < 2) { ok_deg = false; break; }
                        if (H.d_out(i) < 1) { ok_deg = false; break; }
                    }
                    if (!ok_deg) continue;
                    total_H_leaves++;

                    if (forces_distinct_colors(H, 0, 1)) {
                        forced_H_count++;
                        for (int smask = 0; smask < 32; ++smask) {
                            int sz = __builtin_popcount(smask);
                            if (sz < 2 || sz > 3) continue;
                            Digraph C(8);
                            for (int i = 0; i < 7; ++i)
                                for (int j = 0; j < 7; ++j)
                                    if (H.has_arc(i, j)) C.add_arc(i, j);
                            C.add_arc(7, 0);
                            C.add_arc(7, 1);
                            for (int i = 0; i < 5; ++i) {
                                if ((smask >> i) & 1) C.add_arc(i + 2, 7);
                            }
                            bool okC = true;
                            for (int i = 0; i < 8; ++i) {
                                if (C.d_in(i) < 2 || C.d_out(i) < 2) { okC = false; break; }
                            }
                            if (!okC) continue;
                            if (!is_2_acyclic(C)) {
                                non2ac_C8_count++;
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "Total unpruned H_7 leaves: " << total_H_leaves << endl;
    cout << "Forced-distinct-color H_7 count: " << forced_H_count << endl;
    cout << "Non-2-acyclic Case-3 C_8 extensions: " << non2ac_C8_count << endl;
}

Digraph gen_random_3inreg_sc(int n, mt19937& rng) {
    for (int tries = 0; tries < 500; ++tries) {
        Digraph D(n);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        bool ok = true;
        for (int v = 0; v < n; ++v) {
            shuffle(perm.begin(), perm.end(), rng);
            int added = 0;
            for (int u : perm) {
                if (u == v) continue;
                if (D.has_arc(v, u) || D.has_arc(u, v)) continue;
                D.add_arc(u, v);
                added++;
                if (added == 3) break;
            }
            if (added < 3) { ok = false; break; }
        }
        if (ok && is_strongly_connected(D)) return D;
    }
    return Digraph(0);
}

void probe_k2_extension() {
    cout << "\n=== PROBE: QK-Layer K2-Extension on Oriented SC Delta^-<=3 (n = 9..16) ===" << endl;
    mt19937 rng(139001);
    for (int n : {9, 10, 11, 12, 14, 16}) {
        int tested = 0;
        int all_Q1_fail_K2ext = 0;
        int all_maxQ1_fail_K2ext = 0;
        int total_Q1_checked = 0;
        int total_Q1_no_K2 = 0;
        int total_Q1_has_K2_but_all_K2_fail_ext = 0;
        int total_maxQ1_checked = 0;
        int total_maxQ1_no_K2 = 0;
        int total_maxQ1_has_K2_but_all_K2_fail_ext = 0;

        int N_SAMPLES = (n <= 12) ? 1500 : 300;
        for (int it = 0; it < N_SAMPLES; ++it) {
            Digraph D = gen_random_3inreg_sc(n, rng);
            if (D.n == 0) continue;
            tested++;
            vector<uint32_t> qks;
            uint32_t full = (1u << n) - 1;
            enum_qks_dfs(D, 0, full, full, qks, (n <= 12 ? 200 : 40));

            bool graph_has_K2ext = false;
            bool graph_has_maxQ1_K2ext = false;

            for (uint32_t Q1 : qks) {
                total_Q1_checked++;
                uint32_t r1 = closed_out(D, Q1);
                uint32_t L1 = r1 & ~Q1;
                uint32_t L2 = full & ~r1;

                uint32_t banQ1 = r1;
                uint32_t m = Q1;
                while (m) { int u = __builtin_ctz(m); m &= m - 1; banQ1 |= D.in[u]; }
                bool is_max_is = (banQ1 == full);
                if (is_max_is) total_maxQ1_checked++;

                auto K2s = all_out_kernels(D, L2);
                if (K2s.empty()) {
                    total_Q1_no_K2++;
                    if (is_max_is) total_maxQ1_no_K2++;
                    continue;
                }
                bool some_K2_ext = false;
                for (uint32_t K2 : K2s) {
                    uint32_t Q2 = 0;
                    if (can_extend_K2_to_QK(D, K2, L1, Q2)) {
                        some_K2_ext = true;
                        break;
                    }
                }
                if (some_K2_ext) {
                    graph_has_K2ext = true;
                    if (is_max_is) graph_has_maxQ1_K2ext = true;
                } else {
                    total_Q1_has_K2_but_all_K2_fail_ext++;
                    if (is_max_is) total_maxQ1_has_K2_but_all_K2_fail_ext++;
                }
            }
            if (!graph_has_K2ext) all_Q1_fail_K2ext++;
            if (!graph_has_maxQ1_K2ext) all_maxQ1_fail_K2ext++;
        }
        cout << "n=" << n << " tested=" << tested
             << " | Q1s=" << total_Q1_checked
             << " (no_K2=" << total_Q1_no_K2
             << ", K2_fail_ext=" << total_Q1_has_K2_but_all_K2_fail_ext << ")"
             << " | maxQ1s=" << total_maxQ1_checked
             << " (no_K2=" << total_maxQ1_no_K2
             << ", K2_fail_ext=" << total_maxQ1_has_K2_but_all_K2_fail_ext << ")"
             << " | all_Q1_fail=" << all_Q1_fail_K2ext
             << " all_maxQ1_fail=" << all_maxQ1_fail_K2ext << endl;
    }
}

int main() {
    audit_lane136_thmB_case3();
    probe_k2_extension();
    return 0;
}
