#include "lp_common.hpp"
#include <iostream>
#include <iomanip>
#include <random>

using namespace std;

// Check if pivot v works for Existential-over-Q' on (D, w)
static bool pivot_works(int n, const vector<uint32_t>& out, const vector<double>& w, int v, bool& univ_works) {
    double Wtot = 0.0;
    for (double x : w) Wtot += x;
    uint32_t full = (1u << n) - 1u;
    uint32_t rem = full & ~((1u << v) | out[v]);
    vector<int> verts;
    for (int i = 0; i < n; ++i) if ((rem >> i) & 1u) verts.push_back(i);
    int k = (int)verts.size();
    if (k == 0) { univ_works = true; return true; }
    double Wh = 0.0;
    for (int u : verts) Wh += w[u];
    vector<uint32_t> hout(k, 0);
    for (int a = 0; a < k; ++a)
        for (int b = 0; b < k; ++b)
            if ((out[verts[a]] >> verts[b]) & 1u) hout[a] |= (1u << b);
    auto hqks = all_qks(k, hout);
    bool any_ok = false;
    bool all_ok = true;
    int valid_hq = 0;
    for (uint32_t hq : hqks) {
        uint32_t hcov = hq, qq = hq;
        while (qq) { int a = __builtin_ctz(qq); qq &= qq - 1; hcov |= hout[a]; }
        double wh = 0.0;
        for (int a = 0; a < k; ++a) if ((hcov >> a) & 1u) wh += w[verts[a]];
        if (wh + 1e-11 < 0.5 * Wh) continue;
        valid_hq++;
        uint32_t qD = 0; bool hit_v = false;
        qq = hq;
        while (qq) {
            int a = __builtin_ctz(qq); qq &= qq - 1;
            int u = verts[a]; qD |= (1u << u);
            if ((out[u] >> v) & 1u) hit_v = true;
        }
        if (!hit_v) qD |= (1u << v);
        uint32_t dcov = qD; qq = qD;
        while (qq) { int u = __builtin_ctz(qq); qq &= qq - 1; dcov |= out[u]; }
        double wd = 0.0;
        for (int i = 0; i < n; ++i) if ((dcov >> i) & 1u) wd += w[i];
        if (wd + 1e-11 >= 0.5 * Wtot) any_ok = true;
        else all_ok = false;
    }
    univ_works = (valid_hq > 0 && all_ok);
    return any_ok;
}

int main() {
    mt19937 rng(4242);
    // Test 6 rules on (a) semicomplete digraphs (tournaments + digons) and (b) general digraphs!
    // Rule 0: min w(N^+[v])
    // Rule 1: min w(N^+(v)) - w(v)
    // Rule 2: min w(N^+(v))
    // Rule 3: max w(N^-[v])
    // Rule 4: min_{v in supp(w)} w(N^+[v])
    // Rule 5: max w(v) - w(N^+(v)) (same as Rule 1) -> instead: min w(N^+[v]) among non-max? No: max w(N^-(v))
    for (int cls = 0; cls < 2; ++cls) {
        int fails_exist[6] = {0}, fails_univ[6] = {0};
        int any_v_fails = 0, total = 0;
        for (int n : {6, 7, 8, 9}) {
            int trials = (n <= 8) ? 500 : 200;
            for (int tr = 0; tr < trials; ++tr) {
                vector<uint32_t> out(n, 0);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        if (cls == 0) {
                            // semicomplete (70% tournament, 30% digons)
                            int r = rng() % 10;
                            if (r < 4) out[i] |= (1u << j);
                            else if (r < 8) out[j] |= (1u << i);
                            else { out[i] |= (1u << j); out[j] |= (1u << i); }
                        } else {
                            int r = rng() % 10;
                            if (r < 3) out[i] |= (1u << j);
                            else if (r < 6) out[j] |= (1u << i);
                            else if (r == 6) { out[i] |= (1u << j); out[j] |= (1u << i); }
                        }
                    }
                vector<double> w(n);
                for (int i = 0; i < n; ++i) w[i] = (rng() % 4 == 0) ? 0.0 : (double)(rng() % 100 + 1);
                if (*max_element(w.begin(), w.end()) == 0.0) w[0] = 1.0;
                total++;

                // Compute scores for each rule
                auto w_mask = [&](uint32_t m) {
                    double s = 0;
                    for (int i = 0; i < n; ++i) if ((m >> i) & 1u) s += w[i];
                    return s;
                };
                vector<uint32_t> inm(n, 0);
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j) if ((out[j] >> i) & 1u) inm[i] |= (1u << j);

                int pick[6];
                double best[6] = {1e18, 1e18, 1e18, -1e18, 1e18, -1e18};
                for (int v = 0; v < n; ++v) {
                    double wnplus = w_mask((1u << v) | out[v]);
                    double wout = w_mask(out[v]);
                    double win = w_mask(inm[v]);
                    double winplus = w_mask((1u << v) | inm[v]);
                    if (wnplus < best[0]) { best[0] = wnplus; pick[0] = v; }
                    if (wout - w[v] < best[1]) { best[1] = wout - w[v]; pick[1] = v; }
                    if (wout < best[2]) { best[2] = wout; pick[2] = v; }
                    if (winplus > best[3]) { best[3] = winplus; pick[3] = v; }
                    if (w[v] > 0 && wnplus < best[4]) { best[4] = wnplus; pick[4] = v; }
                    if (win > best[5]) { best[5] = win; pick[5] = v; }
                }
                for (int r = 0; r < 6; ++r) {
                    bool uw = false;
                    if (!pivot_works(n, out, w, pick[r], uw)) fails_exist[r]++;
                    if (!uw) fails_univ[r]++;
                }
                bool any_ok = false;
                for (int v = 0; v < n; ++v) { bool uw = false; if (pivot_works(n, out, w, v, uw)) { any_ok = true; break; } }
                if (!any_ok) any_v_fails++;
            }
        }
        cout << (cls == 0 ? "=== SEMICOMPLETE ===" : "=== GENERAL ===") << " (total=" << total << ", any_v_fails=" << any_v_fails << ")" << endl;
        const char* names[6] = {"min w(N^+[v])", "min w(N^+(v))-w(v)", "min w(N^+(v))", "max w(N^-[v])", "min_{supp} w(N^+[v])", "max w(N^-(v))"};
        for (int r = 0; r < 6; ++r)
            cout << "  " << setw(22) << names[r] << ": exist_fails=" << fails_exist[r] << " univ_fails=" << fails_univ[r] << endl;
    }
    return 0;
}
