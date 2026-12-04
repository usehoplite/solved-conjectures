#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32];
    u32 in[32];
    int col[32];
    u32 cmask[3];
    u32 all_mask;

    void init(int n_, const vector<int>& c) {
        n = n_;
        all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        for (int i = 0; i < n; ++i) { out[i] = in[i] = 0; col[i] = c[i]; }
        cmask[0] = cmask[1] = cmask[2] = 0;
        for (int i = 0; i < n; ++i) cmask[col[i]] |= (1u << i);
    }
    void add_arc(int u, int v) {
        if (u == v || col[u] == col[v]) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void toggle_arc(int u, int v) {
        if (u == v || col[u] == col[v]) return;
        out[u] ^= (1u << v);
        in[v] ^= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 Nplus(u32 S) const {
        u32 res = 0;
        for (u32 m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    u32 Nplus_closed(u32 S) const { return S | Nplus(S); }
};

void enum_qks(const Digraph& D, vector<u32>& qks, bool all_not_just_min = true, int limit = 4096) {
    qks.clear();
    function<void(u32, u32)> extend_indep = [&](u32 Q, u32 avail) {
        if ((int)qks.size() >= limit) return;
        qks.push_back(Q);
        if (!all_not_just_min) return;
        u32 cur = avail;
        while (cur) {
            int u = __builtin_ctz(cur);
            cur &= ~(1u << u);
            extend_indep(Q | (1u << u), cur & ~((1u << u) | D.out[u] | D.in[u]));
        }
    };
    function<void(u32, u32, u32)> dfs = [&](u32 Q, u32 dom1, u32 avail) {
        if ((int)qks.size() >= limit) return;
        u32 dom2 = dom1 | D.Nplus(dom1);
        if (dom2 == D.all_mask) {
            extend_indep(Q, avail);
            return;
        }
        u32 uncov = D.all_mask & ~dom2;
        u32 best_cands = 0;
        int best_cnt = 1e9;
        for (u32 m = uncov; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            u32 reach = (1u << v) | D.in[v];
            for (u32 w = D.in[v]; w; w &= w - 1) reach |= D.in[__builtin_ctz(w)];
            u32 cands = reach & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_cands = cands;
                if (cnt == 1) break;
            }
        }
        u32 cur_avail = avail;
        for (u32 c = best_cands; c; c &= c - 1) {
            int u = __builtin_ctz(c);
            dfs(Q | (1u << u), dom1 | (1u << u) | D.out[u],
                cur_avail & ~((1u << u) | D.out[u] | D.in[u]));
            cur_avail &= ~(1u << u);
        }
    };
    dfs(0, 0, D.all_mask);
}

Digraph random_3col_sf(int n, double p, bool oriented, mt19937& rng) {
    vector<int> c(n);
    for (int i = 0; i < n; ++i) c[i] = i % 3;
    Digraph D;
    D.init(n, c);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (c[i] == c[j]) continue;
            if (oriented) {
                if (U(rng) < p) {
                    if (U(rng) < 0.5) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            } else {
                if (U(rng) < p) D.add_arc(i, j);
                if (U(rng) < p) D.add_arc(j, i);
            }
        }
    }
    for (int v = 0; v < n; ++v) {
        if (D.in[v] == 0) {
            vector<int> cands;
            for (int u = 0; u < n; ++u)
                if (c[u] != c[v] && (!oriented || !D.has_arc(v, u))) cands.push_back(u);
            if (cands.empty()) {
                for (int u = 0; u < n; ++u) if (c[u] != c[v]) cands.push_back(u);
                int u = cands[rng() % cands.size()];
                if (oriented && D.has_arc(v, u)) D.toggle_arc(v, u);
                D.add_arc(u, v);
            } else {
                int u = cands[rng() % cands.size()];
                D.add_arc(u, v);
            }
        }
    }
    return D;
}

// For H+, two QKs Q_{S1}, Q_{S2} are disjoint iff (S1 & S2)==0 AND (N+[S1] | N+[S2])==all_mask.
// Objective: MINIMIZE number of valid disjoint pairs (target 0!).
pair<int, int> count_disjoint_pairs(const Digraph& D, const vector<u32>& qks, bool for_H_plus) {
    int m = (int)qks.size();
    vector<u32> dom(m);
    if (for_H_plus) {
        for (int i = 0; i < m; ++i) dom[i] = D.Nplus_closed(qks[i]);
    }
    int cnt = 0;
    int min_ov = 1e9;
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            int ov = __builtin_popcount(qks[i] & qks[j]);
            if (for_H_plus) {
                ov += __builtin_popcount(D.all_mask & ~(dom[i] | dom[j]));
            }
            if (ov == 0) cnt++;
            if (ov < min_ov) min_ov = ov;
        }
    }
    return {cnt, min_ov};
}

void search_no_disjoint(int n, bool oriented, bool for_H_plus, int restarts, int steps, mt19937& rng) {
    int found = 0;
    int best_cnt = 1e9;
    int best_min_ov = 0;
    Digraph best_D;
    bool have_found = false;

    for (int r = 0; r < restarts; ++r) {
        double p = 0.4 + 0.5 * ((double)(r % 4) / 3.0);
        Digraph D = random_3col_sf(n, p, oriented, rng);
        vector<u32> qks;
        enum_qks(D, qks, for_H_plus);
        auto [cur_cnt, cur_ov] = count_disjoint_pairs(D, qks, for_H_plus);
        double cur_score = (cur_cnt == 0) ? -1000.0 - cur_ov : (double)cur_cnt;

        for (int s = 0; s < steps; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.col[u] == D.col[v]) continue;
            bool rev_was = false;
            if (oriented) {
                if (D.has_arc(u, v)) {
                    D.toggle_arc(u, v);
                    if (!D.is_source_free()) { D.toggle_arc(u, v); continue; }
                } else if (D.has_arc(v, u)) {
                    D.toggle_arc(v, u);
                    D.add_arc(u, v);
                    rev_was = true;
                    if (!D.is_source_free()) { D.toggle_arc(u, v); D.add_arc(v, u); continue; }
                } else {
                    D.add_arc(u, v);
                }
            } else {
                D.toggle_arc(u, v);
                if (!D.is_source_free()) { D.toggle_arc(u, v); continue; }
            }
            enum_qks(D, qks, for_H_plus);
            if ((int)qks.size() >= 4096) {
                // too many QKs, reject
                if (oriented) {
                    if (rev_was) { D.toggle_arc(u, v); D.add_arc(v, u); }
                    else D.toggle_arc(u, v);
                } else D.toggle_arc(u, v);
                continue;
            }
            auto [nxt_cnt, nxt_ov] = count_disjoint_pairs(D, qks, for_H_plus);
            double nxt_score = (nxt_cnt == 0) ? -1000.0 - nxt_ov : (double)nxt_cnt;
            double temp = 2.0 * (1.0 - (double)s / steps) + 0.05;
            uniform_real_distribution<double> U(0.0, 1.0);
            if (nxt_score <= cur_score || U(rng) < exp((cur_score - nxt_score) / temp)) {
                cur_score = nxt_score;
                cur_cnt = nxt_cnt;
                cur_ov = nxt_ov;
                if (cur_cnt < best_cnt || (cur_cnt == 0 && cur_ov > best_min_ov)) {
                    best_cnt = cur_cnt;
                    best_min_ov = cur_ov;
                    best_D = D;
                }
                if (cur_cnt == 0) {
                    found++;
                    have_found = true;
                    break;
                }
            } else {
                if (oriented) {
                    if (rev_was) { D.toggle_arc(u, v); D.add_arc(v, u); }
                    else D.toggle_arc(u, v);
                } else D.toggle_arc(u, v);
            }
        }
    }
    cout << "[3col " << (for_H_plus ? "H+" : "D ") << " n=" << n << " ori=" << oriented << "] "
         << "found_no_disj=" << found << "/" << restarts
         << " best_cnt=" << best_cnt << " best_min_ov=" << best_min_ov << "\n";
    if (have_found) {
        vector<u32> qks;
        enum_qks(best_D, qks, for_H_plus);
        cout << "  FOUND! |Q(H)|=" << qks.size() << " n=" << best_D.n << "\n";
        for (int i = 0; i < best_D.n; ++i) {
            cout << "    " << i << "(c" << best_D.col[i] << "):";
            for (int j = 0; j < best_D.n; ++j) if (best_D.has_arc(i, j)) cout << " " << j;
            cout << "\n";
        }
    }
}

int main() {
    mt19937 rng(12345);
    cout << "=== Searching for 3-colorable H+ with NO two disjoint QKs ===\n";
    for (int n : {6, 7, 8, 9, 10, 12}) {
        for (bool ori : {true, false}) {
            search_no_disjoint(n, ori, true, 30, 3000, rng);
        }
    }
    cout << "=== Searching for 3-colorable D with NO two disjoint QKs ===\n";
    for (int n : {7, 8, 9, 10, 11, 12}) {
        for (bool ori : {true, false}) {
            search_no_disjoint(n, ori, false, 30, 3000, rng);
        }
    }
    return 0;
}
