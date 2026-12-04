#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void set_pair(int u, int v, int mode) {
        out[u] &= ~(1ULL << v); in[v] &= ~(1ULL << u);
        out[v] &= ~(1ULL << u); in[u] &= ~(1ULL << v);
        if (mode == 0) add_arc(u, v);
        else if (mode == 1) add_arc(v, u);
        else if (mode == 2) { add_arc(u, v); add_arc(v, u); }
    }
    uint64_t reach2(uint64_t S) const {
        uint64_t r = S, n1 = 0;
        for (uint64_t m = S; m; m &= m - 1) n1 |= out[__builtin_ctzll(m)];
        r |= n1;
        for (uint64_t m = n1; m; m &= m - 1) r |= out[__builtin_ctzll(m)];
        return r;
    }
    uint64_t nplus_open(uint64_t S) const {
        uint64_t r = 0;
        for (uint64_t m = S; m; m &= m - 1) r |= out[__builtin_ctzll(m)];
        return r & ~S;
    }
    uint64_t nplus_closed(uint64_t S) const {
        return S | nplus_open(S);
    }
    bool is_alpha_le_2() const {
        uint64_t all = (1ULL << n) - 1;
        for (int i = 0; i < n; i++) {
            uint64_t mi = all & ~(1ULL << i) & ~out[i] & ~in[i];
            for (uint64_t m1 = mi; m1; m1 &= m1 - 1) {
                int j = __builtin_ctzll(m1);
                if (j <= i) continue;
                uint64_t common = mi & ~out[j] & ~in[j] & ~(1ULL << j);
                if (common >> (j + 1)) return false;
            }
        }
        return true;
    }
    bool is_sc() const {
        uint64_t all = (1ULL << n) - 1;
        for (int s = 0; s < n; s++) {
            uint64_t vis = 1ULL << s, q = 1ULL << s;
            while (q) {
                int u = __builtin_ctzll(q); q &= q - 1;
                uint64_t nxt = out[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            if (vis != all) return false;
        }
        return true;
    }
};

struct EvalA2 {
    bool heavy_is_ok;
    bool safe_his_ok;
    bool phi_sok_ok;
    bool locked_ok;
    double max_qk_ratio;
    double F_ratio;
    double max_phi_sok;
    double min_his_margin;
    int sok_cnt;
    int qk_cnt;
};

EvalA2 eval_a2(const Digraph& D, const vector<int>& w) {
    int n = D.n;
    uint64_t all = (1ULL << n) - 1;
    long long W = 0, W2 = 0;
    for (int x : w) { W += x; W2 += 1LL * x * x; }
    if (W == 0) return {false, false, false, false, 1.0, 0.5, 1.0, -1.0, 0, 0};

    auto wmask = [&](uint64_t mask) {
        long long s = 0;
        for (uint64_t m = mask; m; m &= m - 1) s += w[__builtin_ctzll(m)];
        return s;
    };

    bool his_ok = true, safe_ok = true, locked_ok = true;
    double min_his = 1e9;

    auto check_IS = [&](uint64_t S) {
        uint64_t npo = D.nplus_open(S);
        uint64_t npc = S | npo;
        long long wS = wmask(S), wN = wmask(npo);
        double margin = double(wN - wS) / W;
        min_his = min(min_his, margin);
        if (wN <= wS) his_ok = false;

        uint64_t Dprime = all & ~npc;
        uint64_t S_safe = 0;
        if (Dprime != 0) {
            for (uint64_t m = S; m; m &= m - 1) {
                int s = __builtin_ctzll(m);
                if ((D.in[s] & Dprime) == 0) S_safe |= (1ULL << s);
            }
            uint64_t U_safe = D.nplus_open(S_safe) & npo;
            uint64_t U_risk = npo & ~U_safe;
            if (wmask(U_risk) <= wS + wmask(U_safe)) safe_ok = false;
        }

        uint64_t r2 = D.reach2(S);
        uint64_t BS = all & ~r2;
        if (BS != 0) {
            uint64_t inS = 0;
            for (uint64_t m = S; m; m &= m - 1) inS |= D.in[__builtin_ctzll(m)];
            if ((inS & BS) == 0) {
                uint64_t n2only = r2 & ~npc;
                if (wmask(n2only) <= wmask(npc)) locked_ok = false;
            }
        }
    };

    for (int i = 0; i < n; i++) {
        check_IS(1ULL << i);
        uint64_t mi = all & ~(1ULL << i) & ~D.out[i] & ~D.in[i];
        for (uint64_t m = mi; m; m &= m - 1) {
            int j = __builtin_ctzll(m);
            if (j <= i) continue;
            check_IS((1ULL << i) | (1ULL << j));
        }
    }

    bool phi_ok = true;
    double max_phi = 0.0;
    int sok_cnt = 0, qk_cnt = 0;
    long long best_qk_w = -1;

    for (int v = 0; v < n; v++) {
        uint64_t r2 = D.reach2(1ULL << v);
        uint64_t np = D.nplus_closed(1ULL << v);
        if (r2 == all) {
            sok_cnt++; qk_cnt++;
            uint64_t mv = all & ~np & ~D.in[v];
            long long phi2 = 2 * wmask(np) + wmask(mv);
            double r = double(phi2) / (2.0 * W);
            max_phi = max(max_phi, r);
            if (phi2 >= W) phi_ok = false;
            best_qk_w = max(best_qk_w, wmask(np));
        }
        uint64_t mv = all & ~np & ~D.in[v];
        for (uint64_t m = mv; m; m &= m - 1) {
            int u = __builtin_ctzll(m);
            if (u <= v) continue;
            uint64_t S = (1ULL << v) | (1ULL << u);
            if (D.reach2(S) == all) {
                qk_cnt++;
                best_qk_w = max(best_qk_w, wmask(D.nplus_closed(S)));
            }
        }
    }

    double F_ratio = 0.5 + double(W2) / (2.0 * double(W) * double(W));
    return {his_ok, safe_ok, phi_ok, locked_ok, double(best_qk_w) / W, F_ratio, max_phi, min_his, sok_cnt, qk_cnt};
}

int main() {
    mt19937_64 rng(2026120499ULL);
    for (int n : {6, 7, 8, 9, 10, 12, 14}) {
        int found_all = 0;
        double min_qk_all = 1.0;
        double min_qk_unconstrained = 1.0;
        double min_gap_F = 1.0;
        Digraph bestD(n);
        vector<int> bestW(n, 1);

        int trials = (n <= 10) ? 350 : 180;
        int steps = (n <= 10) ? 1200 : 800;
        for (int tr = 0; tr < trials; tr++) {
            Digraph D(n);
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    int r = rng() % 100;
                    if (r < 45) D.add_arc(i, j);
                    else if (r < 90) D.add_arc(j, i);
                    else { D.add_arc(i, j); D.add_arc(j, i); }
                }
            }
            int drops = rng() % (n * 3);
            for (int d = 0; d < drops; d++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                D2.set_pair(u, v, 3);
                if (D2.is_alpha_le_2()) D = D2;
            }
            vector<int> w(n);
            for (int i = 0; i < n; i++) w[i] = 1 + (rng() % 30);

            bool enforce = (tr % 2 == 0);
            auto score = [&](const Digraph& G, const vector<int>& wt) {
                auto e = eval_a2(G, wt);
                double pen = 0.0;
                if (enforce) {
                    if (e.min_his_margin <= 0) pen += 4.0 * (0.01 - e.min_his_margin);
                    if (e.max_phi_sok >= 0.5) pen += 4.0 * (e.max_phi_sok - 0.49);
                    if (!e.safe_his_ok) pen += 0.3;
                    if (!e.locked_ok) pen += 0.3;
                }
                return pen + e.max_qk_ratio;
            };

            double cur = score(D, w);
            for (int st = 0; st < steps; st++) {
                Digraph D2 = D;
                vector<int> w2 = w;
                if (rng() % 2 == 0) {
                    int i = rng() % n;
                    int delta = (int)(rng() % 15) - 7;
                    w2[i] = max(0, min(200, w2[i] + delta));
                    if (accumulate(w2.begin(), w2.end(), 0) == 0) w2[i] = 1;
                } else {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    D2.set_pair(u, v, rng() % 4);
                    if (!D2.is_alpha_le_2()) continue;
                }
                double nxt = score(D2, w2);
                double T = 0.04 * pow(0.005, double(st) / steps);
                if (nxt <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / T)) {
                    D = D2; w = w2; cur = nxt;
                }
            }
            auto e = eval_a2(D, w);
            if (D.is_sc()) {
                min_qk_unconstrained = min(min_qk_unconstrained, e.max_qk_ratio);
                min_gap_F = min(min_gap_F, e.max_qk_ratio - e.F_ratio);
                if (e.heavy_is_ok && e.safe_his_ok && e.phi_sok_ok && e.locked_ok) {
                    found_all++;
                    if (e.max_qk_ratio < min_qk_all) {
                        min_qk_all = e.max_qk_ratio;
                        bestD = D; bestW = w;
                    }
                }
            }
        }
        cout << "n=" << n
             << " found(ALL_4_CONSTR+SC)=" << found_all
             << " min_maxQK(ALL_4)=" << fixed << setprecision(5) << min_qk_all
             << " min_maxQK(SC_any)=" << min_qk_unconstrained
             << " min(maxQK-F)=" << min_gap_F << "\n";
        if (found_all > 0 && (n == 8 || n == 10)) {
            auto e = eval_a2(bestD, bestW);
            cout << "  Tightest n=" << n << ": sok=" << e.sok_cnt
                 << " qk_cnt=" << e.qk_cnt
                 << " max_qk=" << e.max_qk_ratio
                 << " F=" << e.F_ratio
                 << " min_his=" << e.min_his_margin
                 << " max_phi=" << e.max_phi_sok << "\n";
            if (n == 8) {
                cout << "  W8_A2_w=[";
                for (int i = 0; i < n; i++) cout << bestW[i] << (i+1<n?",":"");
                cout << "]\n  W8_A2_arcs=[";
                bool first = true;
                for (int i = 0; i < n; i++)
                    for (int j = 0; j < n; j++)
                        if ((bestD.out[i] >> j) & 1ULL) {
                            if (!first) cout << ",";
                            cout << "(" << i << "," << j << ")";
                            first = false;
                        }
                cout << "]\n";
            }
        }
    }
    return 0;
}
