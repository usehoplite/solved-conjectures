#include "lp_common.hpp"
#include <iostream>
#include <iomanip>

using namespace std;

static bool is_valid_d3_alpha2(int n, const vector<uint32_t>& out) {
    uint32_t full = (1u << n) - 1u;
    vector<uint32_t> M(n, 0);
    for (int i = 0; i < n; ++i) {
        uint32_t adj = (1u << i) | out[i];
        for (int j = 0; j < n; ++j) if ((out[j] >> i) & 1u) adj |= (1u << j);
        M[i] = full ^ adj;
        if (__builtin_popcount(M[i]) > 3) return false;
    }
    for (int i = 0; i < n; ++i) {
        uint32_t mi = M[i];
        while (mi) {
            int j = __builtin_ctz(mi); mi &= mi - 1;
            if (j <= i) continue;
            if (M[i] & M[j]) return false;
        }
    }
    return true;
}

// Build n = 4*t cyclic construction: T = {0..t-1} regular tournament T_t,
// C_r = {t + 3r, t + 3r + 1, t + 3r + 2} (C3) = M(r).
// For each r, B(r) = C_{(r+1) % t} (so b in C_{r+1} beats r and N^+(r)\{r+1}, non-adj r+1, loses to N^-(r)).
static void test_cyclic(int t) {
    int n = 4 * t;
    vector<uint32_t> out(n, 0);
    auto set_arc = [&](int u, int v) { out[u] |= (1u << v); };
    // Regular tournament on T = 0..t-1: r -> r+1 .. r+(t-1)/2 mod t
    int half = (t - 1) / 2;
    for (int r = 0; r < t; ++r)
        for (int d = 1; d <= half; ++d)
            set_arc(r, (r + d) % t);
    // C3 on each C_r
    for (int r = 0; r < t; ++r) {
        int c = t + 3 * r;
        set_arc(c, c+1); set_arc(c+1, c+2); set_arc(c+2, c);
    }
    // Between C_r and T:
    // C_r is M(r) (non-adj to r) AND B(r-1) (beats r-1 and N^+(r-1)\{r}, loses to N^-(r-1))!
    // Wait: for b in C_r:
    //   r is in M(b)
    //   r-1: b -> r-1
    //   other u in T: if (r-1) -> u (i.e. u = r+1 .. r-1+half), then b -> u!
    //   else (u -> r-1): u -> b!
    for (int r = 0; r < t; ++r) {
        int prev = (r + t - 1) % t;
        for (int i = 0; i < 3; ++i) {
            int b = t + 3 * r + i;
            for (int u = 0; u < t; ++u) {
                if (u == r) continue; // non-edge
                if (u == prev || ((out[prev] >> u) & 1u)) set_arc(b, u);
                else set_arc(u, b);
            }
        }
    }
    // Between C_{r-1} (= M(r-1)) and C_r (= B(r-1)):
    // m_{i-1} -> b_i, b_i -> m_{i+1}, m_i non-adj b_i!
    vector<uint32_t> ne(n, 0);
    for (int r = 0; r < t; ++r) {
        int prev = (r + t - 1) % t;
        for (int i = 0; i < 3; ++i) {
            int bi = t + 3 * r + i;
            int m_prev = t + 3 * prev + (i + 2) % 3;
            int m_cur  = t + 3 * prev + i;
            int m_nxt  = t + 3 * prev + (i + 1) % 3;
            set_arc(m_prev, bi);
            set_arc(bi, m_nxt);
            ne[m_cur] |= (1u << bi);
            ne[bi] |= (1u << m_cur);
        }
    }
    // Remaining pairs between C_r and C_s (|r-s| >= 2): orient C_r -> C_s if r -> s in T!
    for (int r = 0; r < t; ++r)
        for (int s = r + 1; s < t; ++s) {
            int diff = (s - r) % t;
            if (diff == 1 || diff == t - 1) continue;
            bool r_to_s = ((out[r] >> s) & 1u);
            for (int i = 0; i < 3; ++i)
                for (int j = 0; j < 3; ++j) {
                    int a = t + 3*r + i, b = t + 3*s + j;
                    if (r_to_s) set_arc(a, b);
                    else set_arc(b, a);
                }
        }

    auto info = analyze_alpha2(n, out);
    auto lp = solve_vsok_lp(n, out, info);
    cout << "Cyclic B(r)=M(r+1) t=" << t << " (n=" << n << "): valid_d3=" << is_valid_d3_alpha2(n, out)
         << " bcov=" << info.num_bcov << " |T|=" << info.num_T
         << " vsok_lp=" << fixed << setprecision(8) << lp.val << endl;
    // Also check uniform weight on T = {0..t-1}:
    double max_f = 0.0;
    for (int v = 0; v < n; ++v) if (info.is_sok[v]) {
        double fv = 0.0;
        for (int u = 0; u < t; ++u) {
            if (v == u || ((out[v] >> u) & 1u)) fv += 1.0 / t;
            else if ((info.M[v] >> u) & 1u) fv += 0.5 / t;
        }
        max_f = max(max_f, fv);
    }
    cout << "  uniform-on-T max_{v in S} f_w(v) = " << max_f << endl;
}

int main() {
    for (int t : {3, 5}) test_cyclic(t);
    return 0;
}
