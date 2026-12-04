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
    uint64_t reach2(uint64_t S) const {
        uint64_t r = S, n1 = 0;
        for (uint64_t m = S; m; m &= m - 1) n1 |= out[__builtin_ctzll(m)];
        r |= n1;
        for (uint64_t m = n1; m; m &= m - 1) r |= out[__builtin_ctzll(m)];
        return r;
    }
    uint64_t nplus_closed(uint64_t S) const {
        uint64_t r = S;
        for (uint64_t m = S; m; m &= m - 1) r |= out[__builtin_ctzll(m)];
        return r;
    }
    bool is_alpha_le_2() const {
        for (int i = 0; i < n; i++) {
            uint64_t mi = ((1ULL << n) - 1) & ~(1ULL << i) & ~out[i] & ~in[i];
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

struct EvalResult {
    bool heavy_is_ok;
    bool phi_sok_ok;
    bool locked_ok;
    double max_qk_ratio;
    double max_phi_sok;
    double min_his_margin;
    int sok_cnt;
    uint64_t best_qk;
};

EvalResult eval_a2(const Digraph& D, const vector<int>& w) {
    int n = D.n;
    uint64_t all = (1ULL << n) - 1;
    long long W = 0;
    for (int x : w) W += x;
    if (W == 0) return {false, false, false, 1.0, 1.0, -1.0, 0, 0};

    auto wmask = [&](uint64_t mask) {
        long long s = 0;
        for (uint64_t m = mask; m; m &= m - 1) s += w[__builtin_ctzll(m)];
        return s;
    };

    bool his_ok = true;
    double min_his = 1e9;
    for (int i = 0; i < n; i++) {
        long long wn = wmask(D.out[i]);
        double margin = double(wn - w[i]) / W;
        min_his = min(min_his, margin);
        if (wn <= w[i]) his_ok = false;
        uint64_t mi = all & ~(1ULL << i) & ~D.out[i] & ~D.in[i];
        for (uint64_t m = mi; m; m &= m - 1) {
            int j = __builtin_ctzll(m);
            if (j <= i) continue;
            long long wn2 = wmask(D.out[i] | D.out[j]);
            double m2 = double(wn2 - w[i] - w[j]) / W;
            min_his = min(min_his, m2);
            if (wn2 <= w[i] + w[j]) his_ok = false;
        }
    }

    bool phi_ok = true;
    bool locked_ok = true;
    double max_phi = 0.0;
    int sok_cnt = 0;
    long long best_qk_w = -1;
    uint64_t best_qk = 0;

    for (int v = 0; v < n; v++) {
        uint64_t r2 = D.reach2(1ULL << v);
        uint64_t np = D.nplus_closed(1ULL << v);
        if (r2 == all) {
            sok_cnt++;
            uint64_t mv = all & ~np & ~D.in[v];
            long long phi2 = 2 * wmask(np) + wmask(mv);
            double r = double(phi2) / (2.0 * W);
            max_phi = max(max_phi, r);
            if (phi2 >= W) phi_ok = false;
            long long cov = wmask(np);
            if (cov > best_qk_w) { best_qk_w = cov; best_qk = 1ULL << v; }
        } else {
            uint64_t Bv = all & ~r2;
            if ((Bv & D.in[v]) == 0) {
                uint64_t n2only = r2 & ~np;
                if (wmask(n2only) <= wmask(np)) locked_ok = false;
            }
        }
        uint64_t mv = all & ~np & ~D.in[v];
        for (uint64_t m = mv; m; m &= m - 1) {
            int u = __builtin_ctzll(m);
            if (u <= v) continue;
            uint64_t S = (1ULL << v) | (1ULL << u);
            if (D.reach2(S) == all) {
                long long cov = wmask(D.nplus_closed(S));
                if (cov > best_qk_w) { best_qk_w = cov; best_qk = S; }
            }
        }
    }

    return {his_ok, phi_ok, locked_ok, double(best_qk_w) / W, max_phi, min_his, sok_cnt, best_qk};
}

int main() {
    mt19937_64 rng(20261204ULL);
    for (int n : {6, 7, 8, 9, 10, 12}) {
        int found_his_phi = 0;
        int found_his_phi_locked = 0;
        double best_max_qk_under_his_phi = 1.0;
        double best_joint_obj = 1e9;
        Digraph bestD(n);
        vector<int> bestW(n, 1);

        int trials = (n <= 9) ? 400 : 250;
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
            int drops = rng() % (n * 2);
            for (int d = 0; d < drops; d++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                D2.out[u] &= ~(1ULL << v); D2.in[v] &= ~(1ULL << u);
                D2.out[v] &= ~(1ULL << u); D2.in[u] &= ~(1ULL << v);
                if (D2.is_alpha_le_2()) D = D2;
            }
            vector<int> w(n);
            for (int i = 0; i < n; i++) w[i] = 1 + (rng() % 20);

            auto score = [&](const Digraph& G, const vector<int>& wt) {
                auto e = eval_a2(G, wt);
                double pen = 0.0;
                if (e.min_his_margin <= 0) pen += 5.0 * (0.01 - e.min_his_margin);
                if (e.max_phi_sok >= 0.5) pen += 5.0 * (e.max_phi_sok - 0.49);
                if (!e.locked_ok) pen += 0.2;
                return pen + e.max_qk_ratio;
            };

            double cur = score(D, w);
            for (int step = 0; step < 600; step++) {
                Digraph D2 = D;
                vector<int> w2 = w;
                if (rng() % 2 == 0) {
                    int i = rng() % n;
                    int delta = (int)(rng() % 11) - 5;
                    w2[i] = max(0, min(100, w2[i] + delta));
                    if (accumulate(w2.begin(), w2.end(), 0) == 0) w2[i] = 1;
                } else {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int mode = rng() % 4;
                    D2.out[u] &= ~(1ULL << v); D2.in[v] &= ~(1ULL << u);
                    D2.out[v] &= ~(1ULL << u); D2.in[u] &= ~(1ULL << v);
                    if (mode == 0) D2.add_arc(u, v);
                    else if (mode == 1) D2.add_arc(v, u);
                    else if (mode == 2) { D2.add_arc(u, v); D2.add_arc(v, u); }
                    if (!D2.is_alpha_le_2()) continue;
                }
                double nxt = score(D2, w2);
                double T = 0.05 * pow(0.01, double(step) / 600.0);
                if (nxt <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / T)) {
                    D = D2; w = w2; cur = nxt;
                }
            }
            auto e = eval_a2(D, w);
            if (e.heavy_is_ok && e.phi_sok_ok && D.is_sc()) {
                found_his_phi++;
                if (e.locked_ok) found_his_phi_locked++;
                if (e.max_qk_ratio < best_max_qk_under_his_phi) {
                    best_max_qk_under_his_phi = e.max_qk_ratio;
                    bestD = D; bestW = w;
                }
            }
            if (cur < best_joint_obj) best_joint_obj = cur;
        }
        cout << "n=" << n << " found(HIS+Phi<1/2+SC)=" << found_his_phi
             << " (+locked)=" << found_his_phi_locked
             << " min_maxQK_under_HIS+Phi=" << fixed << setprecision(5) << best_max_qk_under_his_phi
             << " best_obj=" << best_joint_obj << "\n";
        if (found_his_phi > 0 && (n == 6 || n == 8)) {
            auto e = eval_a2(bestD, bestW);
            cout << "  Sample n=" << n << " witness: sok_cnt=" << e.sok_cnt
                 << " max_phi=" << e.max_phi_sok << " min_his=" << e.min_his_margin
                 << " max_qk=" << e.max_qk_ratio << " w=[";
            for (int i = 0; i < n; i++) cout << bestW[i] << (i+1<n?",":"");
            cout << "]\n";
        }
    }
    return 0;
}
