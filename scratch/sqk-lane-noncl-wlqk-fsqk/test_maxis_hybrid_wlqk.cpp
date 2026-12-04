#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t adj[16];
    uint32_t in_adj[16];
};
inline uint32_t n1_mask(const Digraph& D, uint32_t S) {
    uint32_t out = S, m = S;
    while (m) { int u = __builtin_ctz(m); out |= D.adj[u]; m &= m - 1; }
    return out;
}
inline uint32_t n2_mask(const Digraph& D, uint32_t S) { return n1_mask(D, n1_mask(D, S)); }
inline uint32_t n1_sub(const Digraph& D, uint32_t S, uint32_t sub) {
    uint32_t out = S, m = S;
    while (m) { int u = __builtin_ctz(m); out |= (D.adj[u] & sub); m &= m - 1; }
    return out;
}
inline uint32_t n2_sub(const Digraph& D, uint32_t S, uint32_t sub) { return n1_sub(D, n1_sub(D, S, sub), sub); }
inline bool is_indep(const Digraph& D, uint32_t S) {
    uint32_t m = S;
    while (m) { int u = __builtin_ctz(m); if (D.adj[u] & S) return false; m &= m - 1; }
    return true;
}
void enum_is(const Digraph& D, uint32_t sub, uint32_t avail, uint32_t cur, vector<uint32_t>& out) {
    if (avail == 0) { if (cur) out.push_back(cur); return; }
    int u = __builtin_ctz(avail); uint32_t bit = 1u << u;
    enum_is(D, sub, avail ^ bit, cur, out);
    enum_is(D, sub, avail & ~(D.adj[u] | D.in_adj[u] | bit), cur | bit, out);
}
void enum_qks_sub(const Digraph& D, uint32_t sub, uint32_t avail, uint32_t cur, vector<uint32_t>& out) {
    if (avail == 0) { if (n2_sub(D, cur, sub) == sub) out.push_back(cur); return; }
    int u = __builtin_ctz(avail); uint32_t bit = 1u << u;
    enum_qks_sub(D, sub, avail ^ bit, cur, out);
    enum_qks_sub(D, sub, avail & ~(D.adj[u] | D.in_adj[u] | bit), cur | bit, out);
}
bool alpha_le_2(const Digraph& D) {
    uint32_t sym[16];
    for (int u = 0; u < D.n; u++) sym[u] = D.adj[u] | D.in_adj[u] | (1u << u);
    for (int a = 0; a < D.n; a++)
        for (int b = a + 1; b < D.n; b++) {
            if ((sym[a] >> b) & 1) continue;
            for (int c = b + 1; c < D.n; c++)
                if (!((sym[a] >> c) & 1) && !((sym[b] >> c) & 1)) return false;
        }
    return true;
}

// Evaluate MaxIS-2Step U CL1(MaxIS) for a given (D, w):
// Returns best ratio w(N^+[Q]) / sum(w) achieved over all S* in argmax_IS w(N^+[S]).
double eval_maxis_hybrid(const Digraph& D, const vector<int>& w, double& best_2step_only) {
    uint32_t full = (1u << D.n) - 1u;
    int tot_w = accumulate(w.begin(), w.end(), 0);
    vector<uint32_t> iss;
    enum_is(D, full, full, 0, iss);
    int best_is_w = -1;
    for (uint32_t S : iss) {
        uint32_t n1 = n1_mask(D, S);
        int ws = 0;
        for (int u = 0; u < D.n; u++) if ((n1 >> u) & 1) ws += w[u];
        best_is_w = max(best_is_w, ws);
    }
    int best_q_w = 0;
    best_2step_only = 0.0;
    for (uint32_t S : iss) {
        uint32_t n1 = n1_mask(D, S);
        int ws = 0;
        for (int u = 0; u < D.n; u++) if ((n1 >> u) & 1) ws += w[u];
        if (ws != best_is_w) continue;

        // 1. Unblocked 2-step completion of S
        uint32_t rem2 = full & ~n2_mask(D, S);
        if (rem2 == 0) {
            best_q_w = max(best_q_w, ws);
            best_2step_only = max(best_2step_only, (double)ws / tot_w);
        } else {
            vector<uint32_t> qks2;
            enum_qks_sub(D, rem2, rem2, 0, qks2);
            for (uint32_t qp : qks2) {
                if (is_indep(D, S | qp)) {
                    uint32_t fn1 = n1_mask(D, S | qp);
                    int fw = 0;
                    for (int u = 0; u < D.n; u++) if ((fn1 >> u) & 1) fw += w[u];
                    best_q_w = max(best_q_w, fw);
                    best_2step_only = max(best_2step_only, (double)fw / tot_w);
                }
            }
        }
        // 2. 1-step CL lift of S: L_S(Q') for Q' in Q(D - N^+[S])
        uint32_t rem1 = full & ~n1;
        if (rem1 == 0) {
            best_q_w = max(best_q_w, ws);
        } else {
            vector<uint32_t> qks1;
            enum_qks_sub(D, rem1, rem1, 0, qks1);
            for (uint32_t qp : qks1) {
                uint32_t L = qp;
                uint32_t ms = S;
                while (ms) {
                    int s = __builtin_ctz(ms);
                    if ((D.in_adj[s] & qp) == 0) L |= (1u << s);
                    ms &= ms - 1;
                }
                uint32_t fn1 = n1_mask(D, L);
                int fw = 0;
                for (int u = 0; u < D.n; u++) if ((fn1 >> u) & 1) fw += w[u];
                best_q_w = max(best_q_w, fw);
            }
        }
    }
    return (double)best_q_w / tot_w;
}

int main() {
    mt19937 rng(98765);
    int fails_all = 0, fails_a2 = 0, total = 0;
    double min_ratio = 1.0, min_ratio_a2 = 1.0;
    Digraph ce{};
    vector<int> ce_w;

    // 1. Random positive-weighted sweep (n=4..9, 45,000 trials)
    for (int n : {4, 5, 6, 7, 8, 9}) {
        int trials = (n <= 7) ? 10000 : 3000;
        for (int t = 0; t < trials; t++) {
            Digraph D{}; D.n = n;
            double p = (t % 3 == 0) ? 0.3 : ((t % 3 == 1) ? 0.5 : 0.75);
            bool ori = (t % 2 == 0);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    double r = (double)(rng() % 1000) / 1000.0;
                    if (ori) {
                        if (r < p * 0.5) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                        else if (r < p) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                    } else {
                        if ((double)(rng() % 1000) / 1000.0 < p) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                        if ((double)(rng() % 1000) / 1000.0 < p) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                    }
                }
            vector<int> w(n);
            for (int u = 0; u < n; u++) {
                if (t % 3 == 0) w[u] = 1 + (rng() % 20);
                else if (t % 3 == 1) w[u] = 1 << (rng() % 10);
                else w[u] = (rng() % 4 == 0) ? 1 : (50 + rng() % 100);
            }
            double r2 = 0.0;
            double rat = eval_maxis_hybrid(D, w, r2);
            total++;
            if (rat < min_ratio - 1e-9) { min_ratio = rat; ce = D; ce_w = w; }
            if (rat < 0.5 - 1e-9) fails_all++;
            if (alpha_le_2(D)) {
                if (rat < min_ratio_a2 - 1e-9) min_ratio_a2 = rat;
                if (rat < 0.5 - 1e-9) fails_a2++;
            }
        }
    }
    cout << "Random positive-weight MaxIS-2Step U CL1(MaxIS) (" << total << " trials, n=4..9):\n";
    cout << "  min_ratio = " << min_ratio << " (fails=" << fails_all << "), "
         << "min_ratio_alpha<=2 = " << min_ratio_a2 << " (fails=" << fails_a2 << ")\n";
    if (fails_all > 0) {
        cout << "  CE (n=" << ce.n << ", alpha<=2=" << alpha_le_2(ce) << ") adj=[";
        for (int u = 0; u < ce.n; u++) cout << ce.adj[u] << (u + 1 < ce.n ? "," : "");
        cout << "] w=[";
        for (int u = 0; u < ce.n; u++) cout << ce_w[u] << (u + 1 < ce.n ? "," : "");
        cout << "]\n";
    }

    // 2. Adversarial SA on (D, w) directly minimizing MaxIS-2Step U CL1(MaxIS) (n=5..9)!
    double sa_min = 1.0;
    Digraph sa_ce{};
    vector<int> sa_w;
    int sa_evals = 0;
    for (int n : {5, 6, 7, 8, 9}) {
        for (int r = 0; r < 40; r++) {
            Digraph D{}; D.n = n;
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    int c = rng() % 3;
                    if (c == 1) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                    else if (c == 2) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                }
            vector<int> w(n);
            for (int u = 0; u < n; u++) w[u] = 1 + (rng() % 50);
            double r2 = 0.0;
            double cur = eval_maxis_hybrid(D, w, r2);
            sa_evals++;
            if (cur < sa_min - 1e-9) { sa_min = cur; sa_ce = D; sa_w = w; }
            for (int step = 0; step < 120; step++) {
                Digraph D2 = D;
                vector<int> w2 = w;
                if (rng() % 2 == 0) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    D2.adj[u] ^= (1u << v); D2.in_adj[v] ^= (1u << u);
                } else {
                    int u = rng() % n;
                    w2[u] = 1 + (rng() % 200);
                }
                double val = eval_maxis_hybrid(D2, w2, r2);
                sa_evals++;
                double temp = 0.04 * (1.0 - (double)step / 120.0) + 0.002;
                if (val <= cur || exp((cur - val) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = D2; w = w2; cur = val;
                }
                if (val < sa_min - 1e-9) { sa_min = val; sa_ce = D2; sa_w = w2; }
            }
        }
    }
    cout << "Adversarial SA MaxIS-2Step U CL1(MaxIS) (n=5..9, evals=" << sa_evals
         << "): min_ratio = " << sa_min << "\n";
    if (sa_min < 0.5 - 1e-6) {
        cout << "  SA CE (n=" << sa_ce.n << ", alpha<=2=" << alpha_le_2(sa_ce) << ") adj=[";
        for (int u = 0; u < sa_ce.n; u++) cout << sa_ce.adj[u] << (u + 1 < sa_ce.n ? "," : "");
        cout << "] w=[";
        for (int u = 0; u < sa_ce.n; u++) cout << sa_w[u] << (u + 1 < sa_ce.n ? "," : "");
        cout << "]\n";
    }
    return 0;
}
