#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

struct EvalRes {
    int min_margin;
    int deficit_sum;
    int weak_min;
    int v0v1_min;
};

// Evaluate Theorem 2.1+ (exact), Weak 2.1 (|S_v| >= d^+ + 2 + e), and V0/V1 relaxation
EvalRes eval_all(const Digraph& D) {
    int n = D.n;
    int e = (n % 2 == 0) ? 1 : 0;
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    int min_m = 1e9, def_sum = 0, wmin = 1e9, v01min = 1e9;
    for (int v = 0; v < n; v++) {
        int dplus = __builtin_popcountll(D.out[v]);
        if (dplus == 0) continue;
        uint64_t rem = all & ~(D.out[v] | (1ULL << v));
        uint64_t Sv = 0;
        for (uint64_t m = rem; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            if ((D.in[x] & rem) == 0) Sv |= (1ULL << x);
        }
        int sv_cnt = __builtin_popcountll(Sv);
        int Q0_cnt = 0, R0_cnt = 0;
        while (true) {
            int picked = -1;
            for (uint64_t m = rem; m; m &= m - 1) {
                int x = __builtin_ctzll(m);
                if ((D.in[x] & rem) == 0 && (D.out[x] & rem) != 0) {
                    picked = x;
                    break;
                }
            }
            if (picked == -1) break;
            uint64_t del = (1ULL << picked) | (D.out[picked] & rem);
            Q0_cnt += 1;
            R0_cnt += __builtin_popcountll(del);
            rem &= ~del;
        }
        int S_iso = 0, I_cov = 0;
        for (uint64_t m = rem; m; m &= m - 1) {
            int x = __builtin_ctzll(m);
            if ((D.in[x] & rem) == 0 && (D.out[x] & rem) == 0) {
                if ((Sv >> x) & 1ULL) S_iso++;
                else I_cov++;
            }
        }
        int m21p = S_iso - (dplus + 2 + e + (R0_cnt - 2 * Q0_cnt) + I_cov);
        int mw = sv_cnt - (dplus + 2 + e);
        int mv01 = sv_cnt - (dplus + 2 + e + (Q0_cnt > 0 ? 1 : 0));
        if (Q0_cnt == 0 && dplus == 1) mv01 = min(mv01, -10);
        min_m = min(min_m, m21p);
        if (m21p < 0) def_sum += -m21p;
        wmin = min(wmin, mw);
        v01min = min(v01min, mv01);
    }
    return {min_m, def_sum, wmin, v01min};
}

// Check if a digraph is oriented, source-free, sink-free, and return (max_din, max_dout)
pair<int,int> check_valid(const Digraph& D) {
    int max_in = 0, max_out = 0;
    for (int v = 0; v < D.n; v++) {
        if (D.out[v] & D.in[v]) return {-1, -1}; // digon
        int di = __builtin_popcountll(D.in[v]);
        int do_ = __builtin_popcountll(D.out[v]);
        if (di == 0 || do_ == 0) return {-1, -1};
        max_in = max(max_in, di);
        max_out = max(max_out, do_);
    }
    return {max_in, max_out};
}

// Test 2-orbit hub/leaf cyclic constructions for odd n and Din <= 6
void probe_structured_din6_odd() {
    int tested = 0;
    int best_21p = -1e9, best_v01 = -1e9, best_w = -1e9;
    int v01_pass = 0, w_pass = 0, t21p_pass = 0;
    // k cyclic hubs, L leaves per hub -> n = k*(1+L) odd => k odd and L even (e.g. L=2,4)
    for (int k : {3, 5, 7, 9, 11}) {
        for (int L : {2, 4}) {
            int n = k * (1 + L);
            if (n > 63 || n % 2 == 0) continue;
            // Hubs: 0..k-1. Leaves of hub c: k + c*L + t.
            // Hub c -> Hub (c+s) for s in H_shifts (subset of 1..(k-1)/2)
            // Hub c -> its L leaves
            // Leaf (c,t) -> Hub (c+s) for s in L_shifts (subset of 1..k-1)
            // Also optionally Leaf -> Leaf? No, keep it general with random sampling of shift sets
            mt19937 rng(42 + k * 100 + L);
            for (int trial = 0; trial < 3000; trial++) {
                Digraph D(n);
                // Pick hub-to-hub shifts (oriented: no s and k-s)
                vector<int> hshifts;
                for (int s = 1; s <= (k - 1) / 2; s++) {
                    int r = rng() % 3;
                    if (r == 1) hshifts.push_back(s);
                    else if (r == 2) hshifts.push_back(k - s);
                }
                // Pick leaf-to-hub shifts (must not contain 0 since hub->leaf!)
                vector<int> lshifts;
                for (int s = 1; s < k; s++) {
                    if (rng() % 3 == 0) lshifts.push_back(s);
                }
                if (lshifts.empty()) lshifts.push_back(1 + rng() % (k - 1));
                int hub_din = (int)hshifts.size() + L * (int)lshifts.size();
                if (hub_din > 6 || hub_din == 0) continue;
                for (int c = 0; c < k; c++) {
                    for (int s : hshifts) D.add_arc(c, (c + s) % k);
                    for (int t = 0; t < L; t++) {
                        int lf = k + c * L + t;
                        D.add_arc(c, lf);
                        for (int s : lshifts) D.add_arc(lf, (c + s) % k);
                    }
                }
                auto vd = check_valid(D);
                if (vd.first < 0 || vd.first > 6) continue;
                tested++;
                auto res = eval_all(D);
                best_21p = max(best_21p, res.min_margin);
                best_v01 = max(best_v01, res.v0v1_min);
                best_w = max(best_w, res.weak_min);
                if (res.weak_min >= 0) w_pass++;
                if (res.v0v1_min >= 0) {
                    v01_pass++;
                    if (v01_pass <= 3) {
                        cout << "  [V0/V1 PASS on odd Din<=6!] n=" << n << " k=" << k << " L=" << L
                             << " Din=" << vd.first << " Dout=" << vd.second
                             << " weak=" << res.weak_min << " v01=" << res.v0v1_min << " thm21+=" << res.min_margin << "\n";
                    }
                }
                if (res.min_margin >= 0) t21p_pass++;
            }
        }
    }
    cout << "Structured 2-orbit odd Din<=6: tested=" << tested
         << " weak_pass=" << w_pass << " v01_pass=" << v01_pass << " thm21+_pass=" << t21p_pass
         << " | best: weak=" << best_w << " v01=" << best_v01 << " thm21+=" << best_21p << "\n";
}

// Also test SA on V0/V1 relaxation for odd Din <= 6!
void sa_v01_din6_odd(int n, int restarts, int steps) {
    mt19937_64 rng(999 + n);
    int best_def = 1e9, best_min = -1e9;
    int best_21p = -1e9;
    for (int r = 0; r < restarts; r++) {
        Digraph D(n);
        for (int v = 0; v < n; v++) D.add_arc(v, (v + 1) % n);
        for (int t = 0; t < n * 4; t++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || D.has_arc(u, v) || D.has_arc(v, u)) continue;
            if (__builtin_popcountll(D.in[v]) >= 6) continue;
            D.add_arc(u, v);
        }
        auto eval_v01_def = [&](const Digraph& G) -> pair<int,int> {
            int e = (G.n % 2 == 0) ? 1 : 0;
            uint64_t all = (G.n == 64) ? ~0ULL : ((1ULL << G.n) - 1ULL);
            int def = 0, mn = 1e9;
            for (int v = 0; v < G.n; v++) {
                int dplus = __builtin_popcountll(G.out[v]);
                uint64_t rem = all & ~(G.out[v] | (1ULL << v));
                uint64_t Sv = 0;
                bool has_noniso = false;
                for (uint64_t m = rem; m; m &= m - 1) {
                    int x = __builtin_ctzll(m);
                    if ((G.in[x] & rem) == 0) {
                        Sv |= (1ULL << x);
                        if ((G.out[x] & rem) != 0) has_noniso = true;
                    }
                }
                int sv_cnt = __builtin_popcountll(Sv);
                int mv = sv_cnt - (dplus + 2 + e + (has_noniso ? 1 : 0));
                if (!has_noniso && dplus == 1) mv = min(mv, -5);
                mn = min(mn, mv);
                if (mv < 0) def += -mv;
            }
            return {def, mn};
        };
        auto cur = eval_v01_def(D);
        double T = 2.5;
        for (int st = 0; st < steps; st++) {
            if (cur.first == 0) {
                auto full = eval_all(D);
                cout << "  !!! SA FOUND V0/V1 WITNESS n=" << n << " v01=" << full.v0v1_min << " thm21+=" << full.min_margin << " !!!\n";
                return;
            }
            int op = rng() % 3;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool ch = false; int act = 0;
            if (op == 0 && !D.has_arc(u, v) && !D.has_arc(v, u) && __builtin_popcountll(D.in[v]) < 6) {
                D.add_arc(u, v); ch = true; act = 1;
            } else if (op == 1 && D.has_arc(u, v) && __builtin_popcountll(D.out[u]) > 1 && __builtin_popcountll(D.in[v]) > 1) {
                D.del_arc(u, v); ch = true; act = 2;
            } else if (op == 2 && D.has_arc(u, v) && __builtin_popcountll(D.out[u]) > 1 && __builtin_popcountll(D.in[v]) > 1 && __builtin_popcountll(D.in[u]) < 6) {
                D.del_arc(u, v); D.add_arc(v, u); ch = true; act = 3;
            }
            if (!ch) continue;
            auto nxt = eval_v01_def(D);
            int dE = nxt.first - cur.first;
            if (dE <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-dE / T)) {
                cur = nxt;
                if (cur.first < best_def) { best_def = cur.first; best_min = cur.second; }
            } else {
                if (act == 1) D.del_arc(u, v);
                else if (act == 2) D.add_arc(u, v);
                else { D.del_arc(v, u); D.add_arc(u, v); }
            }
            T = max(0.05, T * 0.9996);
        }
    }
    cout << "SA V0/V1 odd Din<=6 n=" << n << ": best_v01_def=" << best_def << " best_v01_min=" << best_min << "\n";
}

int main() {
    probe_structured_din6_odd();
    for (int n : {15, 19, 25, 31, 39}) {
        sa_v01_din6_odd(n, 10, 15000);
    }
    return 0;
}
