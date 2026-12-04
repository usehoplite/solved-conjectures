#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <string>
#include <vector>

using namespace std;

static constexpr int MAXN = 20;

struct Digraph {
    int n;
    uint32_t out[MAXN];
    uint32_t in[MAXN];

    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < MAXN; ++i) out[i] = in[i] = 0;
    }

    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }

    inline void remove_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }

    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }

    inline uint32_t all_mask() const {
        return (n == 32) ? ~0u : ((1u << n) - 1u);
    }

    bool is_source_free() const {
        for (int i = 0; i < n; ++i) {
            if (in[i] == 0) return false;
        }
        return true;
    }

    bool is_oriented() const {
        for (int i = 0; i < n; ++i) {
            if (out[i] & in[i]) return false;
        }
        return true;
    }

    // Strong in-domination: u -> v and N^-(u) subseteq N^-(v)
    bool has_strong_indom() const {
        for (int u = 0; u < n; ++u) {
            uint32_t m = out[u];
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                if ((in[u] & ~in[v]) == 0) return true;
            }
        }
        return false;
    }

    // Weak in-domination: u != v and N^-(u) subseteq N^-(v)
    bool has_weak_indom() const {
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) {
                if (u != v && (in[u] & ~in[v]) == 0) return true;
            }
        }
        return false;
    }

    inline uint32_t out_set(uint32_t S) const {
        uint32_t r = 0;
        while (S) {
            int u = __builtin_ctz(S);
            S &= S - 1;
            r |= out[u];
        }
        return r;
    }

    inline uint32_t in_set(uint32_t S) const {
        uint32_t r = 0;
        while (S) {
            int u = __builtin_ctz(S);
            S &= S - 1;
            r |= in[u];
        }
        return r;
    }

    inline bool is_independent(uint32_t S) const {
        return (out_set(S) & S) == 0;
    }

    inline uint32_t reach2(uint32_t S) const {
        uint32_t o1 = out_set(S);
        uint32_t o2 = out_set(o1);
        return S | o1 | o2;
    }

    inline bool is_unblocked(uint32_t S) const {
        uint32_t r2 = reach2(S);
        uint32_t ns = in_set(S);
        return (ns & ~r2) == 0;
    }

    // Returns {delta, delta_star} for a valid nonempty unblocked independent set S.
    pair<int, int> compute_deficits(uint32_t S) const {
        uint32_t ALL = all_mask();
        uint32_t oS = out_set(S);
        uint32_t iS = in_set(S);
        uint32_t r2 = S | oS | out_set(oS);
        uint32_t X = S | oS | iS;
        uint32_t J = ALL & ~X;

        // Sources of J not in reach2(S)
        uint32_t U = 0;
        uint32_t m = J;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if ((in[v] & J) == 0 && !((r2 >> v) & 1u)) {
                U |= (1u << v);
            }
        }
        uint32_t A = out_set(U) & J;
        uint32_t F = J & ~(U | A);

        uint32_t I = 0;
        m = F;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if (((out[v] | in[v]) & F) == 0) {
                I |= (1u << v);
            }
        }

        int s_cnt = __builtin_popcount(S);
        int x_cnt = __builtin_popcount(X);
        int u_cnt = __builtin_popcount(U);
        int a_cnt = __builtin_popcount(A);
        int i_cnt = __builtin_popcount(I);
        int delta = 2 * s_cnt - x_cnt + u_cnt - a_cnt - i_cnt;

        // Iterated source-peeling deficit delta_star
        int p_cnt = s_cnt + u_cnt;
        uint32_t H = F & ~I;
        while (H) {
            bool removed_iso = true;
            while (removed_iso && H) {
                removed_iso = false;
                uint32_t hm = H;
                while (hm) {
                    int v = __builtin_ctz(hm);
                    hm &= hm - 1;
                    if (((out[v] | in[v]) & H) == 0) {
                        H &= ~(1u << v);
                        removed_iso = true;
                    }
                }
            }
            if (!H) break;
            int best_b = -1;
            int best_deg = -1;
            uint32_t hm = H;
            while (hm) {
                int v = __builtin_ctz(hm);
                hm &= hm - 1;
                if ((in[v] & H) == 0) {
                    int deg = __builtin_popcount(out[v] & H);
                    if (deg > best_deg) {
                        best_deg = deg;
                        best_b = v;
                    }
                }
            }
            if (best_b == -1) break;
            p_cnt += 1;
            uint32_t del = (1u << best_b) | (out[best_b] & H);
            H &= ~del;
        }
        int delta_star = 2 * p_cnt - (n - __builtin_popcount(H));
        return {delta, delta_star};
    }

    string to_edge_string() const {
        string s = "[";
        bool first = true;
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) {
                if (has_arc(u, v)) {
                    if (!first) s += ",";
                    first = false;
                    s += "(" + to_string(u) + "," + to_string(v) + ")";
                }
            }
        }
        s += "]";
        return s;
    }
};

struct SeedSummary {
    int n;
    int thresh;
    int num_kings = 0;
    int min_d1 = 999, min_d1_star = 999;
    int min_d2 = 999, min_d2_star = 999;
    int min_d3 = 999, min_d3_star = 999;
    int min_d_nonqk = 999, min_d_nonqk_star = 999;
    int min_d_any_le3_nonqk = 999, min_d_any_le3_nonqk_star = 999;
};

SeedSummary evaluate(const Digraph& D, bool check_all_nonqk = false) {
    SeedSummary res;
    res.n = D.n;
    res.thresh = 1 - (D.n % 2);
    uint32_t ALL = D.all_mask();

    for (int b = 0; b < D.n; ++b) {
        uint32_t S = (1u << b);
        if (D.is_unblocked(S)) {
            res.num_kings++;
            auto [d, ds] = D.compute_deficits(S);
            res.min_d1 = min(res.min_d1, d);
            res.min_d1_star = min(res.min_d1_star, ds);
            res.min_d2 = min(res.min_d2, d);
            res.min_d2_star = min(res.min_d2_star, ds);
            res.min_d3 = min(res.min_d3, d);
            res.min_d3_star = min(res.min_d3_star, ds);
            if (D.reach2(S) != ALL) {
                res.min_d_any_le3_nonqk = min(res.min_d_any_le3_nonqk, d);
                res.min_d_any_le3_nonqk_star = min(res.min_d_any_le3_nonqk_star, ds);
            }
        }
    }

    for (int i = 0; i < D.n; ++i) {
        for (int j = i + 1; j < D.n; ++j) {
            if (D.has_arc(i, j) || D.has_arc(j, i)) continue;
            uint32_t S = (1u << i) | (1u << j);
            if (D.is_unblocked(S)) {
                auto [d, ds] = D.compute_deficits(S);
                res.min_d2 = min(res.min_d2, d);
                res.min_d2_star = min(res.min_d2_star, ds);
                res.min_d3 = min(res.min_d3, d);
                res.min_d3_star = min(res.min_d3_star, ds);
                if (D.reach2(S) != ALL) {
                    res.min_d_any_le3_nonqk = min(res.min_d_any_le3_nonqk, d);
                    res.min_d_any_le3_nonqk_star = min(res.min_d_any_le3_nonqk_star, ds);
                }
            }
        }
    }

    for (int i = 0; i < D.n; ++i) {
        for (int j = i + 1; j < D.n; ++j) {
            if (D.has_arc(i, j) || D.has_arc(j, i)) continue;
            for (int k = j + 1; k < D.n; ++k) {
                if (D.has_arc(i, k) || D.has_arc(k, i) || D.has_arc(j, k) || D.has_arc(k, j)) continue;
                uint32_t S = (1u << i) | (1u << j) | (1u << k);
                if (D.is_unblocked(S)) {
                    auto [d, ds] = D.compute_deficits(S);
                    res.min_d3 = min(res.min_d3, d);
                    res.min_d3_star = min(res.min_d3_star, ds);
                    if (D.reach2(S) != ALL) {
                        res.min_d_any_le3_nonqk = min(res.min_d_any_le3_nonqk, d);
                        res.min_d_any_le3_nonqk_star = min(res.min_d_any_le3_nonqk_star, ds);
                    }
                }
            }
        }
    }

    if (check_all_nonqk && D.n <= 15) {
        auto dfs = [&](auto& self, int idx, uint32_t S, uint32_t forbid) -> void {
            if (S != 0) {
                if (D.is_unblocked(S) && D.reach2(S) != ALL) {
                    auto [d, ds] = D.compute_deficits(S);
                    res.min_d_nonqk = min(res.min_d_nonqk, d);
                    res.min_d_nonqk_star = min(res.min_d_nonqk_star, ds);
                }
            }
            for (int v = idx; v < D.n; ++v) {
                if ((forbid >> v) & 1u) continue;
                self(self, v + 1, S | (1u << v), forbid | D.out[v] | D.in[v] | (1u << v));
            }
        };
        dfs(dfs, 0, 0, 0);
    }
    return res;
}

Digraph make_circulant(int n, const vector<int>& jumps) {
    Digraph D(n);
    for (int i = 0; i < n; ++i) {
        for (int j : jumps) {
            D.add_arc(i, (i + j) % n);
        }
    }
    return D;
}

Digraph make_blowup(const Digraph& B, const Digraph& F) {
    Digraph D(B.n * F.n);
    for (int i = 0; i < B.n; ++i) {
        for (int a = 0; a < F.n; ++a) {
            for (int b = 0; b < F.n; ++b) {
                if (F.has_arc(a, b)) D.add_arc(i * F.n + a, i * F.n + b);
            }
        }
        for (int j = 0; j < B.n; ++j) {
            if (B.has_arc(i, j)) {
                for (int a = 0; a < F.n; ++a) {
                    for (int b = 0; b < F.n; ++b) {
                        D.add_arc(i * F.n + a, j * F.n + b);
                    }
                }
            }
        }
    }
    return D;
}

void print_summary(const string& name, const Digraph& D, bool check_all_nonqk = true) {
    auto s = evaluate(D, check_all_nonqk);
    cout << left << setw(18) << name
         << " n=" << setw(2) << D.n
         << " thr=" << s.thresh
         << " kings=" << setw(2) << s.num_kings
         << " strID=" << D.has_strong_indom()
         << " wkID=" << D.has_weak_indom()
         << " d1=" << setw(3) << s.min_d1 << "(" << s.min_d1_star << ")"
         << " d2=" << setw(3) << s.min_d2 << "(" << s.min_d2_star << ")"
         << " d3=" << setw(3) << s.min_d3 << "(" << s.min_d3_star << ")"
         << " nonQK=" << setw(3) << s.min_d_nonqk << "(" << s.min_d_nonqk_star << ")"
         << "\n";
}

void run_exhaustive() {
    cout << "=== EXHAUSTIVE CHECKS ===\n";
    {
        int n = 4;
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
        int total_sf = 0, sf_no_str = 0;
        int fail_d1_with_king = 0, fail_d1_allblocked = 0;
        int fail_d2 = 0, fail_d2_star = 0;
        int total = 1 << (2 * (int)pairs.size());
        for (int mask = 0; mask < total; ++mask) {
            Digraph D(n);
            for (int p = 0; p < (int)pairs.size(); ++p) {
                int st = (mask >> (2 * p)) & 3;
                if (st & 1) D.add_arc(pairs[p].first, pairs[p].second);
                if (st & 2) D.add_arc(pairs[p].second, pairs[p].first);
            }
            if (!D.is_source_free()) continue;
            total_sf++;
            bool str = D.has_strong_indom();
            if (!str) sf_no_str++;
            auto s = evaluate(D, true);
            if (s.num_kings == 0) {
                fail_d1_allblocked++;
            } else if (s.min_d1 > s.thresh) {
                fail_d1_with_king++;
            }
            if (s.min_d2 > s.thresh) fail_d2++;
            if (s.min_d2_star > s.thresh) fail_d2_star++;
        }
        cout << "n=4 ALL general: sf=" << total_sf << " sf_nostr=" << sf_no_str
             << " allblocked=" << fail_d1_allblocked
             << " fail_d1_with_king=" << fail_d1_with_king
             << " fail_d2=" << fail_d2 << " fail_d2*=" << fail_d2_star << "\n";
    }

    {
        int n = 5;
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
        int total_sf = 0, sf_no_str = 0;
        int allblocked = 0, allblocked_nostr = 0;
        int fail_d1_with_king = 0, fail_d1_with_king_nostr = 0;
        int fail_d2 = 0, fail_d2_star = 0, fail_d2_nostr = 0;
        int fail_d3 = 0;
        Digraph witness_king_fail, witness_d2_fail;
        bool has_kf = false, has_d2f = false;

        int total = 1;
        for (int p = 0; p < (int)pairs.size(); ++p) total *= 3;
        for (int code = 0; code < total; ++code) {
            Digraph D(n);
            int c = code;
            for (int p = 0; p < (int)pairs.size(); ++p) {
                int st = c % 3; c /= 3;
                if (st == 1) D.add_arc(pairs[p].first, pairs[p].second);
                else if (st == 2) D.add_arc(pairs[p].second, pairs[p].first);
            }
            if (!D.is_source_free()) continue;
            total_sf++;
            bool str = D.has_strong_indom();
            if (!str) sf_no_str++;
            auto s = evaluate(D, false);
            if (s.num_kings == 0) {
                allblocked++;
                if (!str) allblocked_nostr++;
            } else if (s.min_d1 > s.thresh) {
                fail_d1_with_king++;
                if (!str) {
                    fail_d1_with_king_nostr++;
                    if (!has_kf) { witness_king_fail = D; has_kf = true; }
                }
            }
            if (s.min_d2 > s.thresh) {
                fail_d2++;
                if (!str) {
                    fail_d2_nostr++;
                    if (!has_d2f) { witness_d2_fail = D; has_d2f = true; }
                }
            }
            if (s.min_d2_star > s.thresh) fail_d2_star++;
            if (s.min_d3 > s.thresh) fail_d3++;
        }
        cout << "n=5 ALL oriented: sf=" << total_sf << " sf_nostr=" << sf_no_str
             << " allblocked=" << allblocked << "(nostr=" << allblocked_nostr << ")"
             << " fail_d1_with_king=" << fail_d1_with_king << "(nostr=" << fail_d1_with_king_nostr << ")"
             << " fail_d2=" << fail_d2 << "(nostr=" << fail_d2_nostr << ", d2*=" << fail_d2_star << ")"
             << " fail_d3=" << fail_d3 << "\n";
        if (has_kf) {
            cout << "  Witness n=5 oriented king-fail (nostr): " << witness_king_fail.to_edge_string() << "\n";
        }
        if (has_d2f) {
            cout << "  Witness n=5 oriented d2-fail (nostr): " << witness_d2_fail.to_edge_string() << "\n";
        }
    }
}

enum SearchMode {
    MODE_C1_KING_FAIL,
    MODE_C1_STAR_KING_FAIL,
    MODE_ALL_BLOCKED,
    MODE_C2_PAIR_FAIL,
    MODE_C2_STAR_FAIL,
    MODE_C3_LE3_FAIL,
    MODE_C3_NONQK_FAIL
};

void run_sa(int n, bool oriented, bool forbid_strong_indom, SearchMode mode, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int thresh = 1 - (n % 2);
    int best_score = -1000000;
    Digraph best_D(n);
    bool found = false;

    auto score_fn = [&](const Digraph& D) -> int {
        if (!D.is_source_free()) return -10000;
        if (forbid_strong_indom && D.has_strong_indom()) return -5000;
        bool check_nonqk = (mode == MODE_C3_NONQK_FAIL);
        auto s = evaluate(D, check_nonqk);
        switch (mode) {
            case MODE_C1_KING_FAIL:
                if (s.num_kings == 0) return -100;
                return (s.min_d1 - thresh) * 100 - s.num_kings;
            case MODE_C1_STAR_KING_FAIL:
                if (s.num_kings == 0) return -100;
                return (s.min_d1_star - thresh) * 100 - s.num_kings;
            case MODE_ALL_BLOCKED:
                if (s.num_kings > 0) return -100 * s.num_kings;
                return (s.min_d2 - thresh) * 100 + (s.min_d2_star - thresh) * 10;
            case MODE_C2_PAIR_FAIL:
                return (s.min_d2 - thresh) * 100 + (s.min_d2_star - thresh) * 10;
            case MODE_C2_STAR_FAIL:
                return (s.min_d2_star - thresh) * 100 + (s.min_d2 - thresh) * 10;
            case MODE_C3_LE3_FAIL:
                return (s.min_d3 - thresh) * 100 + (s.min_d3_star - thresh) * 10;
            case MODE_C3_NONQK_FAIL:
                return (s.min_d_nonqk - thresh) * 100 + (s.min_d_nonqk_star - thresh) * 10;
        }
        return -10000;
    };

    auto is_hit = [&](const Digraph& D) -> bool {
        if (!D.is_source_free()) return false;
        if (forbid_strong_indom && D.has_strong_indom()) return false;
        bool check_nonqk = (mode == MODE_C3_NONQK_FAIL);
        auto s = evaluate(D, check_nonqk);
        switch (mode) {
            case MODE_C1_KING_FAIL: return s.num_kings > 0 && s.min_d1 > thresh;
            case MODE_C1_STAR_KING_FAIL: return s.num_kings > 0 && s.min_d1_star > thresh;
            case MODE_ALL_BLOCKED: return s.num_kings == 0 && s.min_d2 > thresh;
            case MODE_C2_PAIR_FAIL: return s.min_d2 > thresh;
            case MODE_C2_STAR_FAIL: return s.min_d2_star > thresh;
            case MODE_C3_LE3_FAIL: return s.min_d3 > thresh;
            case MODE_C3_NONQK_FAIL: return s.min_d_nonqk > thresh;
        }
        return false;
    };

    for (int r = 0; r < restarts && !found; ++r) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        double p = 0.15 + 0.35 * ((r % 5) / 4.0);
        uniform_real_distribution<double> U01(0.0, 1.0);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (D.has_arc(i, j) || D.has_arc(j, i)) continue;
                if (oriented) {
                    double x = U01(rng);
                    if (x < p * 0.5) D.add_arc(i, j);
                    else if (x < p) D.add_arc(j, i);
                } else {
                    if (U01(rng) < p) D.add_arc(i, j);
                    if (U01(rng) < p) D.add_arc(j, i);
                }
            }
        }
        int cur = score_fn(D);
        if (cur > best_score) { best_score = cur; best_D = D; }
        if (is_hit(D)) { found = true; best_D = D; break; }

        for (int st = 0; st < steps; ++st) {
            int u = rng() % n;
            int v = rng() % (n - 1);
            if (v >= u) v++;
            Digraph next = D;
            if (oriented) {
                bool uv = next.has_arc(u, v), vu = next.has_arc(v, u);
                int choice = rng() % 3;
                next.remove_arc(u, v);
                next.remove_arc(v, u);
                if (choice == 1) next.add_arc(u, v);
                else if (choice == 2) next.add_arc(v, u);
                if (next.has_arc(u, v) == uv && next.has_arc(v, u) == vu) continue;
            } else {
                if (next.has_arc(u, v)) next.remove_arc(u, v);
                else next.add_arc(u, v);
            }
            if (!next.is_source_free()) continue;
            int ns = score_fn(next);
            double temp = max(1.0, 80.0 * (1.0 - (double)st / steps));
            if (ns >= cur || U01(rng) < exp((ns - cur) / temp)) {
                D = next;
                cur = ns;
                if (cur > best_score) { best_score = cur; best_D = D; }
                if (is_hit(D)) { found = true; best_D = D; break; }
            }
        }
    }

    auto s = evaluate(best_D, mode == MODE_C3_NONQK_FAIL);
    cout << "SA mode=" << mode << " n=" << n << (oriented ? " ori" : " gen")
         << (forbid_strong_indom ? " noStrID" : " anySF  ")
         << " HIT=" << (found ? "YES" : "NO ")
         << " kings=" << s.num_kings
         << " d1=" << s.min_d1 << "(" << s.min_d1_star << ")"
         << " d2=" << s.min_d2 << "(" << s.min_d2_star << ")"
         << " d3=" << s.min_d3 << "(" << s.min_d3_star << ")"
         << " nonQK=" << s.min_d_nonqk << "(" << s.min_d_nonqk_star << ")"
         << " thr=" << thresh << "\n";
    if (found) {
        cout << "  WITNESS: n=" << best_D.n << " edges=" << best_D.to_edge_string() << "\n";
    }
}

int main() {
    cout << "=== NAMED DIGRAPHS ===\n";
    print_summary("C4", make_circulant(4, {1}));
    print_summary("C5", make_circulant(5, {1}));
    print_summary("C6", make_circulant(6, {1}));
    print_summary("C7", make_circulant(7, {1}));
    print_summary("C8", make_circulant(8, {1}));
    print_summary("Paley7", make_circulant(7, {1, 2, 4}));
    print_summary("C9(1,4)", make_circulant(9, {1, 4}));
    print_summary("C11(1,3,4,5,9)", make_circulant(11, {1, 3, 4, 5, 9}));
    print_summary("C4[E2]", make_blowup(make_circulant(4, {1}), Digraph(2)));
    print_summary("C4[C3]", make_blowup(make_circulant(4, {1}), make_circulant(3, {1})));
    print_summary("C5[E2]", make_blowup(make_circulant(5, {1}), Digraph(2)));

    run_exhaustive();

    cout << "\n=== SA TARGET 1 & 2 ===\n";
    for (int n : {5, 6, 7, 8, 9, 10}) {
        run_sa(n, true, true, MODE_C1_KING_FAIL, 40, 1500, 1000 + n);
    }
    for (int n : {6, 7, 8, 9, 10}) {
        run_sa(n, true, true, MODE_C1_STAR_KING_FAIL, 40, 1500, 2000 + n);
    }
    for (int n : {5, 6, 7, 8, 9, 10, 11, 12}) {
        run_sa(n, true, true, MODE_ALL_BLOCKED, 50, 2000, 3000 + n);
    }
    for (int n : {6, 7, 8, 9, 10, 11, 12}) {
        run_sa(n, true, true, MODE_C2_PAIR_FAIL, 60, 2000, 4000 + n);
    }
    for (int n : {6, 7, 8, 9, 10}) {
        run_sa(n, false, true, MODE_C2_PAIR_FAIL, 60, 2000, 5000 + n);
    }
    for (int n : {7, 8, 9, 10, 11, 12}) {
        run_sa(n, true, true, MODE_C2_STAR_FAIL, 60, 2000, 6000 + n);
    }
    for (int n : {7, 8, 9, 10, 11, 12}) {
        run_sa(n, true, true, MODE_C3_LE3_FAIL, 60, 2000, 7000 + n);
    }
    for (int n : {6, 7, 8, 9, 10, 11}) {
        run_sa(n, true, true, MODE_C3_NONQK_FAIL, 50, 1500, 8000 + n);
    }
    return 0;
}
